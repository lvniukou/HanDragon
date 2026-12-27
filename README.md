# HanDragon

**Han 猜想候选构造的 Lean 4 部分形式化** · [证明说明](PROOFS.md) · [主定理](WithMathlib/Realisation.lean) · [复验记录](verification.txt)

> This is a partial formalization of a proposed square-zero extension construction related to Han’s conjecture. The main theorem is conditional. The geometric input and the derived comparison maps still need to be constructed.

设 $A$ 是域 $k$ 上的有限维代数。如果它的高次 Hochschild 同调消失，整体维数是否一定有限？Kong、Liu 和 Shen 已经给出了反例。HanDragon 探索一条以平方零扩张 $A=S\ltimes M$ 为核心的构造路线。项目不主张首次解决猜想，也没有确认该路线的原创性。

## Lean 已经证明到哪一步？

[主定理 `Han.canonical_counterexample_if`](WithMathlib/Realisation.lean) 证明了一个蕴含式。**如果列出的输入都能构造出来**，就能同时得到

$$
\dim_k A < \infty, \qquad \operatorname{l.gldim}(A) = \infty, \qquad HH_n(A)=0 \quad (n>0).
$$

目前尚未给出满足所有前提的实例。下面几项可以分开复核。

| 主题 | 代码入口 | 已核验的内容 |
| --- | --- | --- |
| 平方零扩张 | [Assembly](WithMathlib/Assembly.lean) | 在基代数的秩、点角和支撑条件下，得到维数公式、根基幂界与箭图围长下界 |
| 投射分解 | [Horseshoe](WithMathlib/Horseshoe.lean) · [DerivedExact](WithMathlib/DerivedExact.lean) | 马蹄引理和系数同调序列所需的中间正合性 |
| 有向代数 | [DirectedHH](WithMathlib/DirectedHH.lean) | 在顶点有序且点角由标量张成等条件下，证明正次 Hochschild 同调消失 |
| 导出范畴 | [DerivedTower](WithMathlib/DerivedTower.lean) | 从一次分裂和投影模型推出无界的非零同调次数与相应的迹消失 |

**优先审查的问题**是如何构造 [几何投影核](Han/Projection.lean)，如何证明 [换基映射](WithMathlib/Realisation.lean) 可逆，以及如何建立 [Tor 与 HH 的比较同构](WithMathlib/DerivedCriterion.lean)。[证明说明](PROOFS.md) 逐项列出了仍需证明的条件。

## 在本地复验

使用 [Lean 4.33.1](lean-toolchain) 和 [固定提交的 Mathlib](lakefile-mathlib.toml)。在仓库根目录运行。

```sh
lake -f lakefile-mathlib.toml update
lake -f lakefile-mathlib.toml exe cache get
lake -f lakefile-mathlib.toml build
python verify.py
```

已有匹配的 Mathlib 缓存时，可直接运行 `python verify.py --packages /path/to/.lake/packages`。单独的 `lake build` 只编译不依赖 Mathlib 的核心部分。

第二版记录包含 **54 个 Lean 模块**和 [92 个关键声明的公理检查](Audit.lean)。[复验脚本](verify.py) 会重新编译并生成本地记录。公理检查不能代替证明主定理的显式前提。

## 研究背景

- Yang Han, [Hochschild (co)homology dimension](https://arxiv.org/abs/math/0408402)
- Johannes Krah, [A Phantom on a Rational Surface](https://arxiv.org/abs/2304.01269)
- Bochao Kong, Yeqin Liu, Yu Shen, [A counterexample to Han’s conjecture](https://arxiv.org/abs/2608.00177)

## 项目说明

项目由仓库维护者发起，使用 OpenAI 的 ChatGPT、Codex 和多个 AI 子代理辅助推导、编写 Lean 代码及检查证明。欢迎复核。若发现问题，请注明定理名、未满足的假设或最小复现步骤。
