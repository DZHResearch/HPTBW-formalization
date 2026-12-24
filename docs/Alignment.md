# 论文原文与 Lean 逐项核查

[中文首页](../README.zh-CN.md) · [主声明](../HPTBW/Physical.lean) · [Lean 展开输出](../verification/evidence/audit.txt) · [证明稿](Proof.md)

**第 4 节的存在性猜想已在原文采用的右行、两个积分常数为零的小振幅分支上证明。** Lean 主定理从周期微分方程出发，给出周期函数空间上的非零增长特征对及时间演化。

## 1. 原题要求

Creedon、Deconinck 与 Trichtchenko，[*High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach*](https://doi.org/10.3390/fluids6040136)，Fluids 6 (2021), 136。[出版版 PDF 第 10 页](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10) 式 (49) 后、图 3 前的猜想写道

> We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).

保留原文拼写。这里的任意波数指背景行波的正波数 $`\kappa`$。论文第 3 节采用存在性判据，只要某个 Floquet 参数产生正实部特征值，即有谱不稳定性。高频要求源自远离原点的非零碰撞，$`p`$ 是碰撞的整数模态指标之差。二阶取严格正的实部首项，比单独的渐近上界更明确。

[`Physical.any_wavenumber`](../HPTBW/Physical.lean#L46) 先量化 $`\kappa,h_0>0`$，设 $`\alpha=\kappa h_0`$，给出分支存在性，再选定 $`\mu_0,\nu,C,\lambda_0,\Lambda`$。对每条 `Physical.Stokes` 和一切充分小的正负非零实振幅，存在非零 $`H^1`$ 向量，满足式 (19)，同时

```math
\mu=\mu_0+\nu\varepsilon^2,\qquad
\Lambda\to\lambda_0\ne0,\qquad
|\Lambda|>|\lambda_0|/2,\qquad
\frac{\mathrm{Re}\,\Lambda}{\varepsilon^2}\longrightarrow C>0,\qquad
\mathrm{Re}\,\Lambda\ge \tfrac12 C\varepsilon^2>0.
```

同一组参数适用于所有分支。振幅阈值可依赖 $`\alpha`$ 和分支。这里没有在所有波数上取统一阈值，也没有要求每个 $`\mu`$ 都不稳定。

## 2. 模型与假设

本表编号均指论文。周期模型见 [EquationEight](../HPTBW/PhysicalSpace/EquationEight.lean)，系数模型见 [Model](../HPTBW/Foundations/Model.lean)，可与 [Lean 打印结果](../verification/evidence/audit.txt) 互查。

| 原文位置 | Lean 对象 | 核查结果 |
| --- | --- | --- |
| [第 4 页 (7)–(8)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=4) | `α`、`c₀`、`scale` | 从无量纲行波和线性化方程开始。$`\alpha=\kappa h_0`$ 覆盖全部正实数。`scale` 为 $`\alpha c_0`$，恢复的是 (8) 的时间尺度。有量纲方程的变量变换按原文使用。 |
| (9)–(10) | `symbol` | 非零模态取 $`\tanh(\alpha j)/(\alpha j)`$，零模态按极限取 1。 |
| (11) 与 Remark 1 | `Steady`、`conv` | $`c\eta=u+\eta u`$，$`cu=K_\alpha\eta+u^2/2`$。两常数为零，保留均值模态。 |
| (12) | `2 * S.η e 1 = e` | 复 Fourier 基底为 $`e^{ij\theta}`$。余弦基频系数为 $`\varepsilon`$，正负一阶 Fourier 系数各为 $`\varepsilon/2`$。 |
| (13) 与 [附录 B 第 21 页](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21) | `SmoothEven`、`small`、`Branch` | 光滑实偶、周期 $`2\pi`$、剖面在一致范数下趋零，Lean 由方程推出两列在 $`\ell^1`$ 趋零、速度连续趋向正平方根。式 (13c) 只写平方，附录 B 在 Lemma A3 前选右行波。未把谱展开当成输入。 |
| [第 5 页 (14)–(20)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=5) | `H1`、`linearized`、`Eigen` | 周期矩阵与系数两种形式已由 Lean 证明等价。两分量均保留，卷积先乘后求导。要求非零向量和每个模态的精确等式。通量方向导数和弱乘积法则见第 3 节。 |
| (18)–(20) 与第 3 节判据 | `Zone` | 原文用闭区间，Lean 用左闭右开区间。实际 $`\mu_0=-x`$ 严格在内部且漂移趋零，端点选择不影响见证。 |
| [第 6–7 页 (21)–(25)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=6) | `ω`、`Ω`、[`collision`](../HPTBW/Foundations/Collision.lean#L41) | $`\omega`$ 含波数符号，零处为零。$`n=-2,m=0`$，正、负色散分支在 $`\mu_0`$ 给出同一个非零 $`-i\Omega`$。[共振根的范围](../HPTBW/Foundations/Resonance.lean#L117) $`0\lt x\lt 1/2`$ 和[其余模态的间隙](../HPTBW/Reduction/Gap.lean#L63) 另有证明。 |

## 3. 周期函数与 Fourier 模型的双向证明

本节列出的结果都已由 Lean 检查。`HPTBW.Physical` 表示周期函数，`HPTBW.Paper` 表示全模态系数。两个入口使用同一个无量纲时间和振幅。

### 3.1 函数空间

取 $`\mathbb T=\mathbb R/(2\pi\mathbb Z)`$，Haar 测度归一为 1。`Fn` 是连续复值函数空间，`L` 是 $`L^2(\mathbb T)`$。实偶条件直接要求 $`f(-x)=f(x)`$ 且 $`\overline{f(x)}=f(x)`$。`Smooth` 要求存在任意阶连续导数，导数通过拉回实轴后的 `HasDerivAt` 定义。

| 已检验的对应 | 证明入口 |
| --- | --- |
| Fourier 系数由归一化积分定义。绝对可和级数在一致范数下收敛，合成后提取系数得到原序列。相同系数唯一确定连续函数。 | [CircleBase](../HPTBW/Fourier/CircleBase.lean) |
| 经典求导对应乘以 $`ij`$，包括零模态。实偶性与实偶系数等价，函数乘积的系数为收敛的卷积。 | [CircleDeriv](../HPTBW/Fourier/CircleDeriv.lean) 与 [CircleProduct](../HPTBW/Fourier/CircleProduct.lean) |
| 光滑性与所有非负整数阶多项式权重下的绝对可和性等价。加权平方和给出绝对和的上界。 | [smooth_iff、sob_bound](../HPTBW/Fourier/SmoothCircle.lean) |
| 用任意周期 $`C^1`$ 测试函数的分部积分定义弱导数。对任意 $`L^2`$ 元素，弱导数存在当且仅当 $`\sum_j(1+j^2)\lVert\hat f_j\rVert^2\lt \infty`$。弱导数唯一且满足精确的 Parseval 范数恒等式。 | [weak_iff、weak_parseval、sobolev_L_iff](../HPTBW/Fourier/Weak.lean) |
| 每个 $`H^1`$ 等价类有唯一连续代表。二分量加权系数向量能还原为周期函数对，保持非零性。 | [continuous_rep](../HPTBW/PhysicalSpace/Multiplier.lean) 与 [pair_H1、pair_surj、pair_ne](../HPTBW/PhysicalSpace/PhysicalEigen.lean) |

### 3.2 行波分支

[Equation8](../HPTBW/PhysicalSpace/EquationEight.lean) 直接写出式 (8) 的定常微分方程，两个通量的均值为零，固定积分常数。`K_deriv` 证明乘子与经典求导可交换。`equation8_iff` 在光滑剖面上双向推到式 (11)。[steady_iff](../HPTBW/PhysicalSpace/PhysicalSteady.lean) 进一步核对复 Fourier 振幅和所有整数模态方程。

物理分支的输入是 $`\eta,u`$ 均一致趋零，$`c\to c_0>0`$。在足够小的邻域有 $`c-\|u\|_\infty\ge c_0/2`$。由 $`(cu-u^2/2)'=(c-u)u'`$ 和乘子估计先控制 $`\|u'\|_2`$，再用 $`(c-u)\eta'=(1+\eta)u'`$ 控制 $`\|\eta'\|_2`$。[small_cf](../HPTBW/Fourier/SmallCircle.lean) 由此推出两列 Fourier 系数的绝对和都趋零。反向由级数绝对和控制一致范数。

[branch_equivalence](../HPTBW/Physical.lean#L23) 证明每条物理分支等价于存在一条在零附近逐模态匹配的系数分支。[roundtrip 和 roundtrip_coeff](../HPTBW/PhysicalSpace/BranchEquiv.lean) 证明两个方向局部往返一致。局部表述保留了原题对小振幅的限制。

### 3.3 谱算子与增长

[Shifted](../HPTBW/PhysicalSpace/Shifted.lean) 在每个空间点证明乘上 Bloch 因子后频率为 $`j+\mu`$，并核对非局部项对整条级数的作用。零频率取连续延拓值。取 $`q=j+\mu`$，$`h,r`$ 为扰动的周期部分。式 (20) 的系数为

```math
(Lv)_{j,1}=i\alpha q\,[ch_j-r_j-(u_S*h)_j-(\eta_S*r)_j],
```

```math
(Lv)_{j,2}=i\alpha q\,[cr_j-(u_S*r)_j]-i\tanh(\alpha q)h_j .
```

乘积求导使用输出频率。对任意 $`H^1`$ 输入，[弱乘积法则](../HPTBW/Fourier/ProductRule.lean) 和 [action_iff](../HPTBW/PhysicalSpace/Operator.lean) 证明上述两行与连续矩阵作用相等，输出属于 $`L^2\times L^2`$。`matrix_iff` 将其用于特征方程。

另一条证明从实际通量出发。[Tangent](../HPTBW/PhysicalSpace/PhysicalPDE.lean) 在每个空间点对 Bloch 方向求复参数一阶导数。`tangent_iff` 识别导数，`spectrum_iff` 证明其弱形式特征问题与 Fourier 特征问题双向等价。主定理同时给出这两种表述。

[collision_modes](../HPTBW/PhysicalSpace/PhysicalCollision.lean) 给出零振幅时相差两个指标的非零模态见证。[Eigen.evolves](../HPTBW/PhysicalSpace/Evolution.lean) 将增长特征对还原成同一 Bloch 参数下的线性时间演化，并证明两个周期包络的一致范数之和精确乘以 $`\exp(t\mathrm{Re}\,\Lambda)`$。

**范围。** 起点为论文无量纲式 (8)，采用式 (9)–(10) 的乘子和式 (18) 的 Bloch 表示。结论使用第 3 节的谱不稳定存在性判据。未声称形式化了有量纲到无量纲的变换、全实线谱分解、一般非线性演化的 Fréchet 可微性或非线性不稳定。

## 4. 二阶展开与证明链

| 原文位置 | 核查内容与边界 |
| --- | --- |
| (25b)–(29)、(33)–(40) | [共振投影](../HPTBW/Reduction/Projections.lean) 选用右向量和对偶行。特征向量的尺度不影响 (19)。[双谱支定理](../HPTBW/Instability/Quadratic/SpectralPair.lean#L36) 证明特征值在零点实解析并局部为偶函数。未输出满足 (27) 的解析特征向量族。 |
| [第 9 页 (41)–(45)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=9) | [直接项](../HPTBW/Instability/Quadratic/Direct.lean) 与[间接项](../HPTBW/Instability/Quadratic/Indirect.lean) 合入 [`realized_columns`](../HPTBW/Instability/Quadratic/Main.lean#L19)。非对角元包括通过模态 $`-1`$ 的贡献。二阶行波系数见 [Second](../HPTBW/Stokes/Second.lean)。未逐项验证附录 A 的四阶表。 |
| (46)–(47)、图 3 | [`physical_signs`](../HPTBW/Stokes/Harmonic.lean#L146) 得到 $`B_{nm}>0>B_{mn}`$，与实际约化块相连。[增长系数](../HPTBW/Instability/Quadratic/Growth.lean#L8) 为 $`\alpha c_0\sqrt{-B_{nm}B_{mn}}>0`$。按 (44) 的规范，两项为 $`2\alpha c_0 B_{nm}`$ 与 $`2\alpha c_0 B_{mn}`$，见[证明稿第 4 节](Proof.md)。这给出 (47) 所需的非零性。平方关系本身不固定有符号的 $`\mathcal S_2`$，未逐项比对[作者的 Mathematica 文件](https://doi.org/10.5281/zenodo.4637882)。 |
| [第 10 页 (48)–(49)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10) | [`drift_eq`](../HPTBW/Instability/Quadratic/Transfer.lean#L20) 选 $`\nu`$ 使两对角偏移相等。按 (45) 的记号对应 (49) 的中心漂移。一个这样的 $`\mu`$ 已满足第 3 节判据。 |
| 式 (49) 后的猜想 | [`p1`](../HPTBW/Instability/Quadratic/Main.lean#L61) 给出非空性与所有小分支的二阶失稳。[`explicit_growth`](../HPTBW/Instability/Quadratic/Growth.lean#L43) 给出精确极限与半系数下界。[`spectral_pair`](../HPTBW/Instability/Quadratic/SpectralPair.lean#L36) 给出同一 $`\mu`$ 的两支、负共轭关系和完整复误差的四阶界。 |
| 图 4 与 (50) 以后 | 没有证明整个不稳定区间的精确边界、闭合谱岛、全谱最大增长率或 $`p=3`$。这些是论文另行讨论的问题。 |

**排除空命题和隐藏前提。** [`Germ.branch` 与 `existence`](../HPTBW/Stokes/Existence.lean) 将解析固定点转成实际行波。[`local_unique`](../HPTBW/Stokes/Uniqueness.lean#L194) 在去心邻域把任意题设分支与该构造识别。`p1` 的证明项是 `of_germ_blocks germ_blocks`，[组装代码](../HPTBW/Instability/Quadratic/Extend.lean#L31) 已提供所需输入。旧的 `sufficient` 与 `of_realization` 单独使用仍有前提。

**排除有限截断。** [加权空间](../HPTBW/Fourier/Weight.lean) 在全部整数模态上用 $`2^{|j|}`$ 加权。[完整算子族](../HPTBW/Reduction/FullPencil.lean#L146) 与[残差恒等式](../HPTBW/Reduction/Residual.lean#L57) 处理非零振幅。[`chart`](../HPTBW/Reduction/Realize.lean) 保证向量属于 `H1`、可恢复共振坐标，并把约化方程送回原方程。[`transfer`](../HPTBW/Instability/Quadratic/Transfer.lean#L46) 据此得到非零向量。二维矩阵出现在精确消元之后。

**传播方向。** 左行波另有直接的纸笔推论。取 $`TS=(\eta,-u,-c)`$ 和 $`D=\mathrm{diag}(1,-1)`$，代入上面两行可得 $`L_{TS,\mu}D=-DL_{S,\mu}`$。右行衰减支的相反数给出左行增长支，色散标签互换。此推论未计入 Lean 验证范围。
