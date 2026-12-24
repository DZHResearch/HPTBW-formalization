# 反向审计报告　HPT–BW 的二阶高频失稳

[完整数学证明](Proof.md) · [冻结的主定理](../../../HPTBW/Physical.lean#L46) · [逐声明依赖索引](evidence/Index.md) · [构建结果](evidence/build.txt)

**审稿判定。** 按 Creedon、Deconinck、Trichtchenko 在第 2 节 Remark 1 选定的零积分常数分支、附录 B 采用的右行约定与第 3 节的存在性判据，`HPTBW.Physical.any_wavenumber` **严格蕴含**第 4 节式 (49) 后的 $`p=2`$ 二阶高频谱失稳猜想。未找到会推翻这一蕴含的实质性反例。建议公开陈述时带上这些限定。审计没有修改项目源码。

最值得保留的质疑有三点。第一，主声明只把实部的二阶极限写进结论，若要引用整个复特征值的二阶展开，应同时引用 `explicit_growth` 或 `Physical.spectral_pair`。第二，序列与周期算子的等价可机检，论文语言的解释仍需数学判断。第三，两个零积分常数与右行速度的选择确实限制了量词。若将“任意波数”另行解释为“任意积分常数下所有波族”，现有定理不足以支持这一说法。

## 1　先固定待证命题

依据[期刊论文](https://doi.org/10.3390/fluids6040136)的[原版第 10 页](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)，式 (49) 后、图 3 前的原句是

> We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).

保留原文拼写。检查这句话的上下文，而不把已有 README 当作定义。

| 位置 | 对判定的约束 |
| --- | --- |
| [第 4 页 (8)–(13)、Remark 1](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=4) | 先介绍含积分常数的族，再在本文计算中选 $`I_1=I_2=0`$。背景光滑、实偶、$`2\pi`$ 周期。$`\alpha=\kappa h_0>0`$，$`\varepsilon`$ 由界面第一系数固定。 |
| [第 5 页 (18)–(20) 及紧随其后的判据](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=5) | 周期部分在 $`H^1`$。对某个实 Floquet 指数有正实部特征值就足够。无要求对所有指数成立。 |
| [第 6 页 (21)–(24) 与第 4 节首段](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=6) | 来自非零碰撞，分支标签依次为 $`+1,-1`$，整数模式差 $`m-n=2`$。高频不要求空间波数趋向无穷。 |
| [第 9–10 页 (44)–(50)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=9) | 检查实部的首个非零项确在二阶。图 3 的有符号系数、预测的椭圆以及极值位置与增长存在性可分别讨论。 |
| [附录 B 第 21 页 Lemma A3 前](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21) | (13c) 只定 $`c_0^2`$。附录在讨论对应碰撞时选择 $`c_0>0`$。反向传播需交换色散标签。 |

本文采用比单纯 $`O(\varepsilon^2)`$ 上界更有辨别力的要求，即正实部除以 $`\varepsilon^2`$ 后趋于严格正的有限值。若只要求上界，四阶增长甚至零增长都可能满足量级记号。

## 2　从最终结论倒推量词

将 [Physical.lean 第 38–68 行](../../../HPTBW/Physical.lean#L46) 中的结合次序写开。对每个正 $`\kappa,h_0`$，置 $`\alpha=\kappa h_0`$。

1. 存在至少一个 $`S`$ 满足 $`\mathrm{Stokes}_\alpha(S)`$。这个存在量词独立于后面的全称命题。
2. 存在实数 $`\mu_0,\nu,C`$、复数 $`\lambda_0`$ 和函数 $`\Lambda:\mathbb R\to\mathbb C`$。它们可依赖前面的参数，在挑选任意行波族之前已经固定。
3. 有 $`\mu_0\in[-1/2,1/2)`$、$`\lambda_0\ne0`$，存在 $`m-n=2`$ 使 $`\lambda_0=-i\Omega_+(n+\mu_0)=-i\Omega_-(m+\mu_0)`$。另给出相差二的两个实际单模态解。$`C>0`$，在双侧去心邻域 $`\Lambda\to\lambda_0`$、$`\mathrm{Re}\,\Lambda/\varepsilon^2\to C`$。
4. 对**每个**合格 $`S`$，其零振幅值为 $`(0,0,c_0)`$，且存在 $`r_S>0`$，使每个 $`0\lt |\varepsilon|\lt r_S`$ 都满足下式。取 $`\mu=\mu_0+\nu\varepsilon^2`$，则

```math
 \mu\in[-1/2,1/2),\qquad
 |\Lambda(\varepsilon)|>|\lambda_0|/2,\qquad
 0\lt  C\varepsilon^2/2\le\mathrm{Re}\,\Lambda(\varepsilon).
```

同一组参数下同时有 `MatrixEigen`、`Eigen`、`Growing`。三者各有自己的存在见证，合取本身不要求向量逐字相同。`Eigen.evolves` 直接使用通量特征对构造时间解，矩阵与通量又经同一系数问题相接。猜想只需要一个非零特征对。

**严格蕴含只需要哪几步。** 固定论文允许的一条右行小波。第 3 节逐项说明它满足 `Stokes`。取上述 $`\mu`$ 和 `MatrixEigen` 中的向量，第 4 节将方程还原为论文 (19)–(20)。因为 $`\lambda_0`$ 是指定的非零碰撞且 $`\Lambda\to\lambda_0`$，所得增长远离原点。再由实部极限，缩小 $`r_S`$ 可同时取得上界 $`3C\varepsilon^2/2`$。于是对所有足够小的非零振幅均有二阶高频失稳。此推理不需预设谱支解析，不需证明全实线 Floquet 分解。

**不能从顶层两条极限单独读出什么。** 形式函数 $`\lambda_0+i|\varepsilon|+C\varepsilon^2`$ 满足这两条标量极限，却无有限的复二阶商。它只是对错误推理的反例，不是特征值反例。实际 [Growth.lean](../../../HPTBW/Instability/Quadratic/Growth.lean#L43) 还证明完整复二阶商收敛。[Conjecture.lean](../../../HPTBW/Instability/Quadratic/Conjecture.lean) 用它导出较简洁的极限。另一个[双谱支定理](../../../HPTBW/Physical.lean#L78) 给出实解析、局部偶及四阶误差，这些性质不应从主声明单独转述。

## 3　反查输入是否偷偷缩小波族

[EquationEight](../../../HPTBW/PhysicalSpace/EquationEight.lean) 的 `Stokes` 使用 [Family](../../../HPTBW/PhysicalSpace/PhysicalSteady.lean)，即两条振幅到周期连续复函数的映射及一条实波速函数。圆周为 $`\mathbb R/(2\pi\mathbb Z)`$。经典导数在拉回实轴之后逐点定义，`Smooth` 要求全部连续导数，`RealEven` 同时约束反射和复共轭。虽然底层用复数，背景仍为实值。$`S.c(0)=c_0`$ 且波速在零点连续，两个剖面在一致范数中趋零。定常条件和振幅条件仅在零点的某个邻域中要求。局部分支可在域外任意延拓成全函数。

- **积分常数。** `Equation8` 直接要求两条定常微分等式，并设两个通量的零阶系数为零。导数为零只说明常数，额外的平均值条件把它们定为零。`K_deriv` 和 `equation8_iff` 双向还原 $`c\eta=u+\eta u`$、$`cu=K_\alpha\eta+u^2/2`$。这不会强制 $`\widehat\eta_0`$ 或 $`\widehat u_0`$ 为零。
- **振幅。** `cf` 用归一化 Haar 积分，故 $`2\widehat\eta_1=\pi^{-1}\int_{-\pi}^{\pi}\eta e^{-i\theta}d\theta`$。实偶性给出 $`\widehat\eta_{\pm1}=\varepsilon/2`$。`Carrier.lean`中的 `phi` 在 $`\pm1`$ 存 1，解包须除以 $`2^{|j|}`$，不能把内部坐标当作物理系数。负振幅也被保留。
- **小性。** 一致小通常不推出 Fourier 绝对和小。这里由两通量求导及 $`|jk(j)|\le1/\alpha`$，先得 $`\|u'\|_2\le 2\|\eta\|_2/(\alpha c_0)`$，再得 $`\|\eta'\|_2\le4\|u'\|_2/c_0`$。[small_cf](../../../HPTBW/Fourier/SmallCircle.lean) 用加权 Cauchy–Schwarz 完成转换。反向由绝对和支配一致范数。没有预设统一的导数界。
- **实部截取和无穷和。** `encode` 取系数实部。`coeff_eq` 先用实偶性确认虚部为零，`Match` 又逐模态核对两个复系数及波速。光滑对应任意多项式权下的绝对可和，扰动有 $`H^1`$ 控制。只在这些收敛条件成立的邻域使用 `tsum`，排除了发散级数被默认赋值零的漏洞。
- **非空与唯一。** [固定点](../../../HPTBW/Analysis/Fixed.lean) 对 $`(e,y)\mapsto(e,y-eG(e,y))`$ 用局部逆，零点导数为可逆三角算子。`symmetric_germ`、`steady_germ`、`Germ.branch` 给出已归一化的实偶行波。`p1` 给存在性，`from_fourier` 和 `stokes_iff` 将它送回微分方程。对非零 $`e`$，基频条件排除平凡波。[local_unique](../../../HPTBW/Stokes/Uniqueness.lean#L194) 在无指数权的绝对和空间吸收差值估计，只在 $`e\ne0`$ 时消去非零量。故解析代表覆盖所有题设分支，而非仅举一条特殊波作例子。

[branch_equivalence](../../../HPTBW/Physical.lean#L23) 的结论是局部匹配某条 `Paper.Branch` 当且仅当 `Stokes` 成立。没有要求两条任意延拓的全函数在远离零处一致。

## 4　从输出恢复论文算子

设 $`\eta,u`$ 是背景，$`h,r`$ 是扰动包络，$`D_\mu=\partial_\theta+i\mu`$。从 `MatrixEigen` 的定义直接展开，[action](../../../HPTBW/PhysicalSpace/Operator.lean) 要求非零向量在 $`L^2\times L^2`$ 中满足

```math
 \begin{aligned}
 \Lambda h &= \alpha[(c-u)D_\mu h-u'h-(1+\eta)D_\mu r-\eta'r],\\
 \Lambda r &= \alpha[(c-u)D_\mu r-u'r]-i\tanh(\alpha(\mu-i\partial_\theta))h .
 \end{aligned}
```

[WeakD](../../../HPTBW/Fourier/Weak.lean) 先用所有周期 $`C^1`$ 测试函数定义分部积分，`weak_iff` 才推出乘子 $`ij`$。`sobolev_L_iff`、`pair_H1`、`pair_surj` 与 `pair_ne` 处理定义域、满射与非零性。弱导数存在等价于加权平方和有限，故包络在论文要求的 $`H^1`$。取连续代表在一维合法。

| 试图制造的算子差异 | 核对结果 |
| --- | --- |
| 将卷积的输入指标误作求导指标 | [product_rule](../../../HPTBW/Fourier/ProductRule.lean) 给出完整弱乘积法则。第 $`j`$ 行是 $`i\alpha(j+\mu)`$ 乘整段通量，背景导数没有丢失。 |
| 丢失 $`\alpha`$、移频方向或零频率 | [Shifted](../../../HPTBW/PhysicalSpace/Shifted.lean) 取 $`q=j+\mu`$，$`k(0)=1`$，$`\alpha qk(q)=\tanh(\alpha q)`$。故第二行非局部项正好是 $`-i\tanh(\alpha q)\widehat h_j`$。 |
| 在特征向量上反向定义算子 | `action_iff` 在任意允许的输入和任意 $`L^2`$ 输出上成立，`output_injective` 保证逐系数相同能还原输出相同。`matrix_iff` 才代入特征值方程。 |
| 变分只是假定公式 | [Tangent](../../../HPTBW/PhysicalSpace/PhysicalPDE.lean) 对扰动方向做逐点复参数求导，线性项按移频乘子作用。`spectrum_iff` 从通量问题连接到系数问题。它不宣称一般非线性演化在全实线上满足 Fréchet 可微性。 |
| 只有复数谱点，没有增长解 | [Growing](../../../HPTBW/PhysicalSpace/Evolution.lean) 要求非零包络，时间导数在 $`L^2`$，且两分量一致范数之和恰乘 $`e^{t\mathrm{Re}\,\Lambda}`$。乘回 Bloch 相位不改模长。实线光滑性和实值扰动见数学证明第 8 节的纸笔推论。 |

**边界。** `bloch_symbol`、`continuous_rep` 和两条 `roundtrip` 是另行证明的辅助结论，未出现在主证明项的传递闭包中。主声明本身直接指向论文 (19)–(20) 的周期问题。在实线上解释 (18) 还要用相位提升和符号约定。主声明没有声称复原全实线算子的全部连续谱。

## 5　反查碰撞、消元和符号

**标签与非零性。** [Model](../../../HPTBW/Foundations/Model.lean) 定义 $`\Omega_\sigma(k)=-\alpha c_0 k+\sigma\mathrm{sgn}(k)\sqrt{\alpha k\tanh(\alpha k)}`$。取 $`w(q)=\sqrt{q\tanh(\alpha q)/\tanh\alpha}`$，$`q\ge0`$。唯一正根 $`w(x)+w(x+2)=2`$ 满足 $`0\lt x\lt 1/2`$。$`\mu_0=-x`$、$`n=-2,m=0`$ 给出 $`\lambda_0=-i\alpha c_0(x+w(x))\ne0`$。`Collision` 和 `Mode` 在顶层分别存在量化，没有显式共享整数变量。前者已固定标签与差值，[collision_modes](../../../HPTBW/PhysicalSpace/PhysicalCollision.lean) 直接复用前者的两个整数来证明后者。`Mode` 的第一分量系数非零。其余模式由间隙估计排除。半开区间比论文少一个端点，漂移见证始终可取在内部。

**没有以目标作假设。** 反向调用链如下。每一行左端的输入均由右端提供。

| 被追问的结论 | 实际来源和消除的前提 |
| --- | --- |
| `Physical.any_wavenumber` | `Paper.any_wavenumber` 给出统一的谱点函数。物理分支和两套特征方程由第 3、4 节的双向结果转换。 |
| `Paper.any_wavenumber` | `p1` 提供分支非空，`explicit_growth` 给出复二阶极限、正增长系数、任意分支的特征对。模长下界来自非零极限。 |
| `p1`、`explicit_growth` | 前者由 `of_germ_blocks germ_blocks` 得出。后者另行组装 `symmetric_germ`、`germ_blocks`、`complex_split`、`local_unique`。原先带假设的 `sufficient` 不在此依赖闭包内。 |
| [germ_blocks](../../../HPTBW/Instability/Quadratic/Main.lean) | `realized_columns`、`analytic_pencil`、`FullPencil.chart` 与 `PencilData.regular` 实际构造块、列和算子正则性，未将它们作为外部公理。 |
| [补块逆](../../../HPTBW/Reduction/BaseInverse.lean) | `uniform_gap`、`blockInv_bound`、`stabil_bijective`、`stabil_summable` 和 `stabil_isUnit` 从逐模态逆到有界可逆。两个共振块取对偶投影的补方向，其余全部整数模态保留。 |
| [消元](../../../HPTBW/Reduction/Schur.lean) | `row_lift` 和 `local_lift` 以可逆补块的逆回代。`implicitRoot_slice` 从非零偏导得到真实根。`Chart.recover` 排除重建为零，`emit_H1` 保证定义域，[residual](../../../HPTBW/Reduction/Residual.lean) 乘回原方程。 |

**两次除法的风险。** [FullPencil](../../../HPTBW/Reduction/FullPencil.lean) 中 $`q=x-j-\nu\varepsilon^2`$ 的符号与上节相反。`pencil_near_zero` 同时保证所有整数行 $`q\ne0`$。除以 $`\varepsilon^2`$ 的问题则由 `Blocks.row` 的两行结构消除。对共振向量 $`v`$，取 $`w=-\varepsilon D^{-1}Cv`$，残差恰为 $`(\varepsilon^2(A-BD^{-1}C)v,0)`$。这里 $`A,B,C,D`$ 是局部块名。由约化核推出原核无需在零点除以振幅。只需这一方向，无需假设任一 $`H^1`$ 向量都具有指数权。

**独立符号核验。** [Direct](../../../HPTBW/Instability/Quadratic/Direct.lean)、[Via](../../../HPTBW/Instability/Quadratic/Via.lean)、[Indirect](../../../HPTBW/Instability/Quadratic/Indirect.lean) 分别涉及直接作用和补空间回代。隔二模态之间的两次相邻换模必须经过 $`-1`$。本次按算子矩阵重新求逆，不读取旧的验证脚本或其多项式输出，先求两投影，后从所得分子提取判别式。[八项精确恒等式](evidence/algebra.txt) 均通过。令 $`u=w(x)`$，则

```math
 B_{nm} B_{mn}=-\frac{x^2(x+2)^2 F^2}{4u(2-u)}\lt 0,\qquad
 C=\alpha c_0\sqrt{-B_{nm}B_{mn}} .
```

严格性依赖 $`u^2\lt x\lt 2-4u+u^2`$ 和[正性恒等式](../../../HPTBW/Instability/Quadratic/Sign.lean)，完整消元见证明第 6–7 节。两对角漂移可调平，因为 $`w'(x)+w'(x+2)>0`$。此时行列式为 $`(\delta-\zeta)^2-B_{nm}B_{mn}`$，两根简单且非实。恢复 $`\lambda=-i\alpha c_0(s+\varepsilon^2\zeta)`$，取正虚部根即得正实部。水深趋零或无穷时没有统一严格下界的承诺。


## 6　反例和强读法

| 反例尝试 | 审查判定 |
| --- | --- |
| 让所有 `Stokes` 都为空或只取零波 | 被存在合取项和 $`2\widehat\eta_1=\varepsilon`$ 排除。 |
| 只沿某一列振幅成立，或只取正振幅 | 去心邻域中的“最终”覆盖两侧全部充分小振幅。阈值在分支量词内，不给出对任意深度、任意人为延拓的统一半径。 |
| 用另一个解析小波替代目标波族 | 无权空间的 `local_unique` 以实际的基频和方程识别目标波族。任意一侧的小分支也可用已构造的另一侧补全。 |
| 让失稳来自原点、别的模式或趋零得更快 | 碰撞标签、差二、模长下界和正二阶极限同时排除。声明没有直接量化特征向量的极限，数学证明第 8 节的两个非零坐标提供额外纸笔核对。 |
| 让较大的积分常数或左行分支成为反例 | 任意非零积分常数超出 Remark 1 的限制。左行方向可用速度反号和第二分量反号从衰减支推出，见证明第 9 节。其结论不直接包含在主声明中。 |
| 要求整个不稳定区间、闭合谱岛、最大增长率或有符号 $`\mathcal S_2>0`$ | 单个增长见证不能证明这些加强命题。猜想原句与第 3 节判据不要求它们。作者 Mathematica 补充文件的有符号规范未作逐项认证。 |
| 把结论当作全实线 $`L^2`$ 点谱或非线性不稳定 | Bloch 波空间有界，通常不在全实线 $`L^2`$。原文的判据使用周期包络。两种加强解释均不能从此定理推出。 |

**一个可以真正推翻的加强命题。** 假定在当前 `Stokes` 定义下存在对所有全函数代表都通用的正半径 $`r`$。取任意已构造的分支，在单点 $`\varepsilon_*=r/2`$ 改为平坦态 $`(0,0,c_0)`$，其余不变。新函数在更小的零邻域与原函数完全相同，故仍满足 `Stokes`。但该单点上常系数块的谱均为纯虚数，不可能有正实部特征值。这否定了把半径量词移到所有分支之前的说法。这个例子利用了局部条件允许任意延拓，不是满足非零基频条件的真实波反例。原定理把半径留在分支之后，恰好避开这一错误。

## 7　核验记录与可重复性

冻结对象为 [HPTBW-Physical](../../../README.md)。其 `SHA256SUMS` 文件的 SHA-256 为 `3d6663a92daf8ea4d85855ff1b086bef3bc812061db57b4b27300cdd437822c9`。本次只在副本构建，原 90 个清单条目均通过校验。

- **编译和重放。** Windows 上 Lean 4.36.0，新建无项目对象文件的目录，沿用本机依赖缓存及 Lake 包路径覆盖。[74 个模块](evidence/build.txt) 重新构建成功，存在模块导入风格警告。[87 项公理审计](../../evidence/audit.txt) 的新输出与原记录逐字节相同。主定理仅用 `propext`、`Classical.choice`、`Quot.sound`。[LeanChecker](evidence/replay.txt) 对 `Physical` 在导入环境上重放成功。未用独立内核，也未从头重放 Mathlib。
- **直接追踪。** [Trace.lean](evidence/Trace.lean) 是项目外的只读查询，从主定理开始，对内核环境中每个本项目常量读取类型、可用的定义体或证明项和归纳类型构造器。[直接边清单](evidence/dependencies.tsv) 含 64 个可达模块、962 个常量、5,847 对不同有向边。新旧两次查询输出一致。类型和构造器双向关联产生 [7 条回边](evidence/cycles.txt)，全部为结构及其 `mk`。没有发现证明相互引用。外部依赖在 Mathlib 与 Lean 边界停止展开。
- **覆盖。** [源码索引](evidence/coverage.json) 枚举 74 个模块的导入、行数和主要命名声明位置。实际依赖图排除了 [10 个模块](evidence/summary.txt)，其中有解析双支、偶性和四阶估计。不能以导入成功推断主定理使用了这些结果。辅助常量计入追踪数量，不能解读成 962 条经人工独立重证的定理。
- **人工判断的限度。** 本报告由同模型族的审稿式复查和独立纸笔推导构成。算子部分获得了另一个新上下文的完整回执，模型与谱约化的两个辅助上下文因额度中断，只返回阶段性观察。主审据源码、证明项、论文和独立复算自行复核。没有外部同行或异模型的独立认可。本判定属于有证据支持的内部审稿意见。

复核时在冻结项目的干净副本中按其说明获取依赖，并运行以下命令。末行应在证据文件夹执行，两个参数为项目副本路径和查询输出路径。

```sh
lake build
lake env python verification/check_axioms.py
lake env leanchecker --verbose Physical
lake env lean /path/to/evidence/Trace.lean > trace.log
# In evidence/
python algebra.py
python inspect_source.py /path/to/project /path/to/project/trace.log
```

**建议对外表述。** 对 Creedon 等所选的零积分常数、右行小振幅 HPT–BW Stokes 波，在每个固定的正波数和正水深下，存在从非零 $`p=2`$ 碰撞产生的 Bloch 特征值，其实部为 $`C(\alpha)\varepsilon^2+o(\varepsilon^2)`$，且 $`C(\alpha)>0`$。
