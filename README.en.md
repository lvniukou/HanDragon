# HanDragon

[简体中文](README.md) · **English** · [Main theorem](WithMathlib/Realisation.lean#L81) · [Verification report](verification.txt)

Han’s conjecture asks whether a finite-dimensional algebra over a field must have finite global dimension if its Hochschild homology vanishes in all sufficiently high degrees. [Kong, Liu and Shen](https://arxiv.org/abs/2608.00177) gave a counterexample over the complex numbers. HanDragon explores a construction using a split square-zero extension. We make no claim of originality for this construction.

> **Partial Lean 4 formalization.** The main theorem is conditional. We have yet to construct an instance satisfying all its hypotheses.

## What Lean proves

Let $B$ be a finite-dimensional algebra over a field $k$ and let $Q$ be a finite complex of finite-dimensional $B$-bimodules. The [line algebra](WithMathlib/Line.lean) $S$ has a copy of $B$ at each vertex, and every product of two arrows is zero. The [bimodule](WithMathlib/Encoding.lean) $M$ encodes the differential of $Q$ in its right action. Set $A=S\ltimes M$ and $J=\ker(A\to S)$, so $J^2=0$.

Under the hypotheses of [`Han.canonical_counterexample_if`](WithMathlib/Realisation.lean#L81), Lean proves

$$
\dim_k A < \infty,\qquad \mathrm{pd}_A(A/J)=\infty,\qquad
\mathrm{l.gldim}(A)=\infty,\qquad HH_n(A)=0\quad(n>0).
$$

Here [Hochschild homology](WithMathlib/Hochschild.lean#L71) is defined over $k$ via the left derived functors of bimodule coinvariants. The conclusion gives vanishing in **every positive degree**.

## How the argument works

Restrict the right action along the section $S\to A$, then apply the proposed derived base change on the left. Write $X$, $Y$ and $Z$ for the resulting images of $A$, $A/J$ and $J$, respectively. Invertibility of the canonical comparison gives a splitting $Y\simeq X\oplus Z[1]$. The assumed identification $Z\simeq T(Y)$ for a tensor endofunctor $T$ gives

$$
Y \simeq X \oplus T(Y)[1].
$$

The key property of the projection model is that every positive iterate $T^n(X)$ is nonzero but has zero trace. This gives two consequences.

- **Projective dimension.** Iterating the splitting and using connectivity gives nonzero cohomology of $Y$ in arbitrarily negative degrees. The Tor comparison then forces $A/J$ to have infinite projective dimension as a left module over $A$.
- **Hochschild homology.** Applying the trace functor to the splitting and using the vanishing of positive Hochschild homology for $S$ gives vanishing in positive degrees for both coefficients $J$ and $A/J$. [Exactness at the middle term](WithMathlib/Bridge.lean#L65) gives the same conclusion for $A$.

| Part of the argument | Where to check it |
| --- | --- |
| Dimension formula, radical bound and a lower bound of $r+1$ on the length of oriented cycles, assuming $r>0$, $Q_i=0$ for $i<r$ and the stated idempotent, rank and corner hypotheses | [`Han.finite_structure`](WithMathlib/Assembly.lean#L25) |
| Compatible projective resolutions and exactness at the middle term after taking left derived functors | [Horseshoe lemma](WithMathlib/Horseshoe.lean#L101) · [Derived exactness](WithMathlib/DerivedExact.lean#L33) |
| Vanishing of positive Hochschild homology for directed algebras with scalar diagonal corners, including the line algebra under the four-level rank bound | [`directed_HH` and `line_HH`](WithMathlib/DirectedHH.lean#L14) |
| Unbounded homology and trace vanishing under the projection and connectivity hypotheses | [Derived tower](WithMathlib/DerivedTower.lean#L58) · [Criterion](WithMathlib/DerivedCriterion.lean#L58) |

## What remains to be constructed

1. **Geometric input.** Construct $B$ and $Q$ from the geometry, with a complete family of orthogonal idempotents in $B$, scalar diagonal corners and a rank function taking values in $\{0,1,2,3\}$ that strictly increases along nonzero off-diagonal corners. Realize the [projection witness](Han/Projection.lean#L39) associated with Krah’s phantom category, including the kernel identity and trace vanishing.
2. **Derived functors.** Construct the base-change adjunction, prove that [`baseArrow`](WithMathlib/Realisation.lean#L30) is invertible, and supply the tensor and trace functors with the required connectivity and [model compatibility](WithMathlib/DerivedTower.lean#L30).
3. **Comparison maps.** Establish the [change-of-rings comparisons](WithMathlib/DerivedCriterion.lean#L39). The Tor comparison requires a zero-preserving bijection. The Hochschild comparisons require separate isomorphisms of $k$-modules for the base algebra and the two coefficient modules.

The [detailed proof notes](PROOFS.md) are in Chinese. The Lean declarations linked above give the precise hypotheses.

## Reproducing the checks

Use [Lean 4.33.1](lean-toolchain), Python 3 and the [pinned Mathlib revision](lakefile-mathlib.toml). **Run in a fresh copy** to preserve the original [verification report](verification.txt). The [verification script](verify.py) overwrites that file. If your system calls Python 3 `python3`, use that command in place of `python` below.

From the repository root, run

```sh
lake -f lakefile-mathlib.toml update
lake -f lakefile-mathlib.toml exe cache get
lake -f lakefile-mathlib.toml build
python verify.py
```

If you already have a matching package cache, replace the example path below with the directory containing Mathlib and its sibling packages. For a Git checkout, check the Mathlib commit before running the script.

```sh
git -C /path/to/.lake/packages/mathlib rev-parse HEAD
python verify.py --packages /path/to/.lake/packages
```

The expected commit is `0df444a360eaa60ab8c11dca51a86af692955474`. The script checks the Lean version but leaves the Mathlib revision and report comparison to the reader. Running `lake build` alone checks only the Mathlib-free core.

The [recorded run](verification.txt) lists SHA-256 hashes for **54 Lean modules** and [axiom dependencies for **92 declarations**](Audit.lean). These checks establish which axioms the declarations use. The explicit hypotheses of the main theorem still need witnesses.

## References

- Yang Han, [Hochschild (co)homology dimension](https://arxiv.org/abs/math/0408402)
- Johannes Krah, [A Phantom on a Rational Surface](https://arxiv.org/abs/2304.01269)
- Bochao Kong, Yeqin Liu and Yu Shen, [A counterexample to Han’s conjecture](https://arxiv.org/abs/2608.00177)

## Project and review

The repository maintainer initiated this project and used OpenAI’s ChatGPT, Codex and multiple AI subagents to help develop the argument, write Lean code and review proofs. Independent review is welcome. When opening an [issue](https://github.com/lvniukou/HanDragon/issues), please include the declaration name, the hypothesis in question or a minimal example that reproduces the problem.
