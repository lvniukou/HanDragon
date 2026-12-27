"""Offline, clean build using installed Lean and a matching Mathlib package cache."""
from pathlib import Path
from hashlib import sha256
import argparse, os, re, subprocess, tempfile, sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

root = Path(__file__).resolve().parent
os.chdir(root)
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--packages", type=Path, default=Path(".lake/packages"),
               help="directory containing mathlib and its sibling package directories")
p.add_argument("--jobs", type=int, default=1)
p.add_argument("--stage", type=Path, help="reuse a trusted temporary build from this run")
args = p.parse_args()
packages = args.packages.resolve(strict=True)
assert (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "No Mathlib olean cache"
deps = [d/".lake/build/lib/lean" for d in sorted(packages.iterdir()) if d.is_dir()]
env = os.environ.copy()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if args.jobs < 1:
    sys.exit("--jobs must be positive")
if "version 4.33.1," not in version:
    sys.exit("Use the version specified by lean-toolchain.")
(root / ".lake").mkdir(exist_ok=True)
out = args.stage.resolve() if args.stage else Path(tempfile.mkdtemp(dir=root/".lake"))
out.mkdir(exist_ok=True, parents=True)
env["LEAN_PATH"] = os.pathsep.join(map(str, [out]+[d for d in deps if d.exists()]))
sources = [Path("Han.lean"), *Path("Han").glob("*.lean"), *Path("WithMathlib").glob("*.lean")]
sources += [Path("WithMathlib.lean"), Path("Audit.lean")]
mods = {".".join(f.with_suffix("").parts):f for f in sorted(sources)}
texts = {name:f.read_text(encoding="utf-8-sig") for name,f in mods.items()}
requires = {m:set(re.findall(r"^import\s+([\w.]+)", src, re.M)) & mods.keys()
            for m,src in texts.items()}
danger = re.compile(r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|run_tac)\b|^\s*(?:private\s+)?axiom\b", re.M)
for m,src in texts.items():
    if danger.search(src):
        sys.exit(f"Review placeholder or unchecked code in {m}")
done = {}
audit_text = {}
def build(m):
    f = mods[m]
    obj = out/f.with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    fingerprint = sha256((version+texts[m]+"".join(done[x] for x in sorted(requires[m]))).encode()).hexdigest()
    marker = obj.with_suffix(".stamp")
    if args.stage and m != "Audit" and obj.exists() and marker.exists() and marker.read_text() == fingerprint:
        return fingerprint
    cmd = ["lean", "-DwarningAsError=true", "-o", str(obj), f.as_posix()]
    for attempt in range(3):
        r = subprocess.run(cmd, env=env, capture_output=True, encoding="utf-8", errors="replace")
        log = r.stdout + r.stderr
        if not r.returncode or "failed to read file" not in log:
            break
    if r.returncode or "warning:" in log or "error:" in log:
        raise RuntimeError(m+"\n"+log)
    if m == "Audit":
        allowed = {"propext","Classical.choice","Quot.sound"}
        outputs = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
        if len(outputs)+log.count("does not depend on any axioms") != texts[m].count("#print axioms"):
            raise RuntimeError("Unexpected audit output\n"+log)
        for group in outputs:
            if set(map(str.strip,group.split(","))) - allowed:
                raise RuntimeError("Review axiom list\n"+log)
        audit_text[m] = log.strip()
    marker.write_text(fingerprint)
    return fingerprint

pending, running = set(mods), {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        ready = sorted(m for m in pending if requires[m] <= done.keys())
        for m in ready[:args.jobs-len(running)]:
            pending.remove(m)
            running[pool.submit(build,m)] = m
        if not running:
            raise RuntimeError("Cyclic imports")
        for fut in wait(running,return_when=FIRST_COMPLETED).done:
            m = running.pop(fut)
            done[m] = fut.result()
            print("PASS",m,flush=True)

report = [version, "All local modules checked with lean -DwarningAsError=true.",
          "Dependency target: mathlib v4.33.1 (see lakefile-mathlib.toml).",
          "No placeholder declarations found in local Lean sources.",
          f"{len(done)} modules. SHA-256 of source bytes:", ""]
report += [f"{sha256(f.read_bytes()).hexdigest()}  {f.as_posix()}" for f in sorted(sources)]
report += ["", "Lean #print axioms output", audit_text["Audit"], ""]
Path("verification.txt").write_text("\n".join(report), encoding="utf-8")
print("PASS: verification.txt")
