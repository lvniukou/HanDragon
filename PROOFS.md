# Han 猜想候选构造的 Lean 核验 · 第二版

**结论仍然有条件。** 本次完成了两块原来作为假设使用的证明，也把同调递推接到了 Mathlib 的导出范畴。工程没有构造出满足全部前提的实例，不能据此宣称 Han 猜想的这个反例已经通过端到端机器证明。

本次在 Lean 4.33.1 下检查了 54 个模块、5,477 行 Lean 源码。92 个关键声明的公理输出保存在 `verification.txt`。仓库保留第一版抽象归约供对照。

## 先看主定理

建议从 `WithMathlib/Realisation.lean` 的 `Han.canonical_counterexample_if` 开始读。它对实际的平方零扩张 $A=S\ltimes M$ 给出如下蕴含式。设 $J=\ker(A\to S)$，下文用 $\mathrm{rad}$ 表示 Jacobson 根。若该定理列出的基代数、投影核、函子和比较条件成立，则

$$
\dim_k A<\infty,\qquad \mathrm{pd}_A(A/J)=\infty,\qquad
\mathrm{l.gldim}(A)=\infty,\qquad HH_n(A)=0\quad(n>0).
$$

核心区别在于，代码现在能证明下表的结论，但还没有给出主定理所需的全部对象。

| 这次证明的命题 | 主声明 | 前提或范围 |
| --- | --- | --- |
| 同一短正合列的三项有相容的投射分解，逐次分裂 | `Han.horseshoe` | 有投射分解的阿贝尔范畴 |
| 加性函子的第 $n$ 个左导出函子作用于短正合列，得到的三项序列在中间正合 | `Han.horseshoe_exact` | 所有 $n\ge0$。给定短正合列即可用上一条提供所需的分解 |
| 对系数列 $0\to J\to A\to A/J\to0$ 的每一个次数，像等于核 | `Han.Bridge.homological`、`Han.Bridge.vanish_of_outer` | 已从旧版 `Bridge.Comparison` 中删除 `longExact` 字段。这里只用到了长正合列的中间三项 |
| 有向代数的正次 Hochschild 同调消失 | `Han.Triangular.directed_HH` | 有限完备正交顶点族，非零异点角沿秩上升，点角由标量张成 |
| 本构造的直线代数 $S$ 的正次 Hochschild 同调消失 | `Han.Triangular.line_HH` | 对 $B$ 使用上行条件和四层秩界。此处明确要求 $e_i b e_i=t e_i$，只给抽象环同构 $e_iBe_i\simeq k$ 不会自动提供这个标量相容性 |
| 非零连通对象有非零同调，移位、二元直和与迭代分解相容 | `Han.exists_nonzero_homology`、`Han.Tower.graded` | 使用 Mathlib 的 `DerivedCategory` 及其同调函子 |
| 由伴随单位给出分裂，商双模与 $S$ 的同构和代数投影相容 | `Han.Coefficients.splitIsoOfUnit`、`Han.Restrictions.derivedMixedQuotientIso_projection` | 商双模的同构已构造。主定理还要求指定伴随及 `baseArrow` 的可逆性 |

## 新版证明怎样衔接

### 1. 有向性为什么使正次 HH 消失

在 $S$ 的顶点 $(b,i)$ 上取秩 $4(d-i)+\mathrm{rank}(b)$。同层非零异点角严格升秩，沿箭降低一层也严格升秩。对上三角支撑的双模 $V$，余不变量有自然同构

$$
V/[S,V]\simeq \bigoplus_a e_aVe_a .
$$

`TriangularBlocks.lean` 给出这个线性同构和自然性。`TriangularProjective.lean` 构造投射模到给定上三角双模的满射，核仍有上三角支撑。`Resolving.lean` 递归地把它们组装成 Mathlib 的投射分解。余不变量保持所需的正合性，因此可对实际左导出函子证明消失。不需要假设这些满射是极小投射覆盖。

### 2. 一次分裂怎样产生无界次数

记 $G$ 为沿截面 $S\to A$ 限制右作用的函子，记 $R$ 为沿投影 $A\to S$ 限制左作用的函子。`Restrictions.lean` 已定义这两个非交换限制函子并证明其正合性。把它们逐次提升到导出范畴后，设 $L\dashv R$，令 $F=L\circ G$，并写

$$
X=F(A),\qquad Y=F(A/J),\qquad Z=F(J).
$$

这里模均视作零次单项复形。已证明 $G(A/J)\simeq R(S)$。将商映射 $G(A)\to R(S)$ 沿伴随转置，得到指定的映射 $\beta:X\to S$，即 `Han.Realisation.baseArrow`。若 $\beta$ 可逆，则由伴随三角恒等式产生左逆。将它用于系数短正合列诱导的区别三角，Lean 导出 $Y\simeq X\oplus Z[1]$。再使用输入同构 $Z\simeq T(Y)$，得到

$$
T^nY\simeq T^nX\oplus(T^{n+1}Y)[1].
$$

`Tower.lean` 和 `DerivedTower.lean` 中的 $T$ 是作用在实际双模导出范畴上的加性自函子，要求与移位交换。若 $H^{-j}(T^nX)\ne0$，则 $H^{-(j+n)}(Y)\ne0$。这里用上同调编号 $H^{-j}=H_j$，也覆盖 $j=0$。对迹函子作同样的计算，配合连通性与正幂的迹消失，得到系数为 $J$ 和 $A/J$ 的两项 Hochschild 同调在正次数消失。最后分别用投射维数判据和马蹄引理完成两条结论。

### 3. 哪些输入仍未证明

这些输入可以直接在 `Realisation.lean`、`DerivedCriterion.lean`、`DerivedTower.lean` 和 `Han/Projection.lean` 的声明中查到。它们可能包含整个研究项目的主要难点。

| 形式参数 | 尚缺的数学内容 |
| --- | --- |
| $B,Q,c,e$ 及相应条件 | 给出特定几何基代数和有限双模复形，核验秩、标量角、有限维性等条件。还没有构造 Krah 幻影范畴的 Lean 实例 |
| `Projection.Calculus` 与 `Projection.Witness` | 构造增强、包含和伴随，证明复合回到幻影范畴的恒等、该恒等非零且迹消失、投影核的移位实现和迹循环性。已有逐项张量计算还未提升为该演算中的 `realise` |
| $L,T,\mathrm{tr}$、`adj` 和 `hi` | 给出实际的导出换基左伴随、张量自函子和迹函子，构造所需的移位相容和三角函子实例。`hi` 要求 $\beta$ 为同构。代码定义了 $\beta$，没有证明它在预期模型中可逆 |
| `ct`、`cr`、`Tower.Model` | 证明张量与迹保持连通性，并把实际导出对象编码到投影演算，验证单位、张量、零对象和迹的相容性。非零连通对象的同调检测已单独证明 |
| `Realisation.Comparisons` | `identify` 把 $Z$ 识别为 $T(Y)$。`tor` 比较 $H^{-d}(Y)$ 与商函子的左导出群，保留带零点的双射。`regular`、`ideal`、`quotient` 分别要求基底和两个系数上的 $k$ 模同构。还没有建立这些换环定理 |

### 4. 两代入口的区别

`Han.conditional_counterexample` 仍可用作早期抽象演算的独立核验。它保留 `directed`、`cyclic` 和 `split` 等条件。新版 `Han.canonical_counterexample_if` 通过 `Han.derived_counterexample_if` 和 `Realisation.Input.conclusion` 使用具体导出范畴的证明，未把上代 `Bridge.Comparison` 当作参数。新版仍使用投影核演算的循环性。两个版本都没有断言所有输入的实例存在。

## 有限代数部分的文件索引

给定域 $k$、含幺结合 $k$ 代数 $B$，以及集中于 $0,\ldots,d$ 的有限复形 $Q$。每一项是左右作用相容的 $B$ 双模。微分为 $\delta_i:Q_{i+1}\to Q_i$。在代码里 `i.succ` 与 `i.castSucc` 分别表示相邻两个顶点。以下文件均位于 [WithMathlib](WithMathlib/) 目录。

### 1. 直线代数

`Line.lean` 用两组坐标定义 $S$。对角项有 $d+1$ 个，箭头项有 $d$ 个。乘法满足

$$
(xy)_{ii}=x_{ii}y_{ii},\qquad
(xy)_{i+1,i}=x_{i+1,i+1}y_{i+1,i}+x_{i+1,i}y_{ii}.
$$

代码用 Mathlib 的 `TrivSqZeroExt`，并验证了顶点幂等元、箭的两端与任意两箭乘积为零。

### 2. 复形编码

`Encoding.lean` 定义 $M=\prod_i Q_i$。左作用经第零点，右作用在第 $i$ 项满足

$$
(m t)_i=m_i t_{ii}+\delta_i(m_{i+1})t_{i+1,i}.
$$

顶层只有第一项。结合律的验证使用了 $\delta^2=0$。再取 $A=S\ltimes M$。`Concrete.lean` 证明 $J^2=0$ 且 $A/J\cong S$。

### 3. 实际投射分解

`Projective.lean` 验证左理想 $Se_i$ 有限生成且投射，右乘箭定义线性微分。证明首项单射、所有中间项正合、增广到第零点的 $B$ 为满射，另处理 $d=0$。

### 4. 逐项张量

`Balance.lean` 和 `TensorResolution.lean` 对任意阿贝尔群证明平衡双加性映射的唯一分解，因而 $Q_i$ 实现 $U\otimes_S Se_i$ 的泛性质。还验证双侧 $B$ 作用和边界相容性。`induced_iff` 证明诱导映射恰为 $\delta_i$。这是对分解上每一项与微分的计算。把这条分解解释为指定 dg 范畴中的导出张量仍需比较定理。

### 5. 有限维性与根基

`Finiteness.lean` 证明

$$
\dim_k A=(2d+1)\dim_k B+\sum_{i=0}^d\dim_k Q_i.
$$

`Directed.lean` 使用以下假设。基代数 $B$ 有一族有限、完备、两两正交的幂等元 $e_i$，各点角 $e_i B e_i$ 作为环同构于 $k$。顶点的秩取值于 $0,1,2,3$，当 $i\ne j$ 且 $e_i B e_j\ne 0$ 时，顶点 $i$ 的秩严格小于顶点 $j$ 的秩。在这些条件下可得 $\mathrm{rad}(B)^4=0$。`Jacobson.lean`、`LineRadical.lean` 用非交换环的实际 Jacobson 根推出 $\mathrm{rad}(S)^5=0$ 及 $\mathrm{rad}(A)^9=0$。

### 6. 箭图

沿用第 5 节的幂等元族、点角和秩条件。取正整数 $r>0$，假定所有满足 $i<r$ 的层都有 $Q_i=0$。[Quiver.lean](WithMathlib/Quiver.lean) 的 `liftPointEquiv` 用到这个正性条件，证明提升后的点角与对应的基点角同构。[Corner.lean](WithMathlib/Corner.lean) 和 [Frame.lean](WithMathlib/Frame.lean) 给出本原性、两两不等价性和正交完备性。

对 $\mathrm{rad}(A)/\mathrm{rad}(A)^2$ 定义的箭支撑，任意非空有向闭路至少有 $r+1$ 条箭。这是下界，未断言必有闭路。参见 [`Han.finite_structure`](WithMathlib/Assembly.lean)。

## 复验

使用 `lean-toolchain` 指定的 Lean 4.33.1。完整版本的 Mathlib 目标为 `v4.33.1`，提交号 `0df444a360eaa60ab8c11dca51a86af692955474`。先进入仓库根目录。

**保留原报告。** `verify.py` 会重写当前项目的 `verification.txt`，请在项目副本中运行。它检查 Lean 版本，但不核对实际使用的 Mathlib 提交号。若缓存来自 Git 检出，可用以下命令查看提交号，并与上方的值比对。将示例路径换成实际路径。

```sh
git -C /path/to/.lake/packages/mathlib rev-parse HEAD
```

复验完成后，先逐项比对两份报告中 54 个源文件的 SHA-256，再对照 92 个声明的名称和公理列表。不同平台的版本字符串或换行方式可能不同。

**只检查不依赖 Mathlib 的核心**，运行下面一条命令。它只编译根模块 `Han.lean` 和 `Han/`，不含具体代数的主定理。

```sh
lake build
```

**已安装匹配的 Mathlib 缓存**，把下方示例路径替换为同时含 `mathlib`、`batteries`、`aesop` 等依赖包目录的路径。要求 `lean` 在 PATH 中，且各包已有 `.lake/build/lib/lean` 缓存。脚本只用 Python 标准库。下面的命令会重新编译全部本地模块，只复用外部依赖的缓存。

```sh
python verify.py --packages /path/to/.lake/packages
```

**需要从头获取依赖**，可用额外配置文件初始化 Mathlib。以下命令需要网络和足够的磁盘空间。交付包不包含工具链或第三方缓存。

```sh
lake -f lakefile-mathlib.toml update
lake -f lakefile-mathlib.toml exe cache get
lake -f lakefile-mathlib.toml build
python verify.py
```

`verify.py` 默认创建新的临时构建目录，以 `-DwarningAsError=true` 按模块依赖编译并重写 `verification.txt`。可用 `--jobs 2` 开两个编译进程。可选参数 `--stage` 仅适用于同一环境中由自己创建并信任的临时目录，供分阶段增量构建使用，独立复验时省略。

`Audit.lean` 对关键声明执行 `#print axioms`。脚本检查输出是否限于 `propext`、`Classical.choice`、`Quot.sound`，并记录每份 Lean 源文件的 SHA-256。公理列表检查不判断显式假设是否成立。要核查条件，请先查看 `WithMathlib/Realisation.lean`、`WithMathlib/DerivedCriterion.lean`、`WithMathlib/DerivedTower.lean` 和 `Han/Projection.lean`。
