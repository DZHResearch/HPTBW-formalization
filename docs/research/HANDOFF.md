# HPT–BW 研究交接

P5 见[检查点 10](checkpoints/10-p5.md)和 [P5.p5](../../HPTBW/P5.lean)。固定正水深，让整数模态差绝对值趋于无穷。原碰撞波数绝对值的三项展开已在 Lean 中核验。

P1–P4 见[检查点 09](checkpoints/09-unified.md)。P3 的符号和闭区间唯一性从 [P3Original](../../HPTBW/Certificates/Cubic/P3Original.lean) 进入。一般阶从 [HighOrder](../../HPTBW/HigherOrder/Growth/HighOrder.lean) 进入，模态差四的全窗六阶反例从 [QuarticLaw](../../HPTBW/HigherOrder/Growth/QuarticLaw.lean) 进入。保留两条谱论路线。SixMain 给出显式中心上的真特征值，AllOp 给出全部局部点谱的双向约化和最大值，两条路线的六阶系数相同。原文第 6 节的大 O 上界与该反例相容。

p = 3 固定临界水深下的正实部特征值见 [FiveMain.critical_instability](../../HPTBW/Instability/Quintic/FiveMain.lean) 和[检查点 07](checkpoints/07-fixed.md)。[推导](../P3.md)说明二、四阶中心及五阶增长率。显式系数的区间证书保留在 [P3](../../HPTBW/Certificates/Cubic/P3.lean)。

P2 独立入口为 [HPTBW/P2.lean](../../HPTBW/P2.lean)，见[定理与证明](../P2.md)及[核验记录](checkpoints/05-isola.md)。P1 仍从 Physical.lean 和 HPTBW/Instability/Quadratic/Main.lean 单独导入。下文为 P1 的历史交接。

> 本页记录 Fourier 阶段。当前周期函数定理与核验入口见[中文首页](../../README.zh-CN.md)。

唯一维护目录为 HPTBW-formalization。首读本页和最新检查点，然后按需查符号。不要修改父目录旧副本。原始目标为 HPTBW/Foundations/Model.lean 中的 Paper.P1，禁止以条件定理、有限截断或只对选定分支的定理替换。

当前主定理已证明。见 [02 主命题](checkpoints/02-p1.md) 和 [03 显式系数](checkpoints/03-growth.md)。[04 双谱支与四阶余项](checkpoints/04-pair.md) 已闭合。最新入口为 HPTBW.SpectralPair，早期条件性入口仅保留为证明步骤。

## 数学基线

- Creedon 等 (2021)，DOI [10.3390/fluids6040136](https://doi.org/10.3390/fluids6040136)，Zotero TQ5CUBBX。第 10 页式 (49) 后只有文字猜想。量词和极限依据用户最初题面 §6，公式对应原文 (8)–(13)、(19)–(20)、(25)、(29)、(35)、(44)–(51)。全文推导在 [证明稿](archive/proof/Proof.md)。
- 任意实 α>0，正向 c₀=√(tanh α/α)，I₁=I₂=0，实偶 2π 周期光滑行波，2η̂₁=ε。cη=u+ηu，cu=Kη+u²/2，Kⱼ=tanh(αj)/(αj)，K₀=1。Lean 还要求存在分支，且对每个满足 Branch 的小分支证明结论。Branch 仅要求速度在零连续、绝对 Fourier 和趋零和局部精确方程，因此需局部唯一性或等价的全分支论证。
- 对每个分支存在 μ₀,μ₂∈ℝ，λ₀,λ₂∈ℂ，μ(ε),Λ(ε)，ε₀>0。m−n=2，λ₀=−iΩ₊(n+μ₀)=−iΩ₋(m+μ₀)≠0。对所有 0<|ε|<ε₀，μ∈[−1/2,1/2)，有非零 v∈H¹_per，L v=Λ v，Re Λ>0。双侧穿孔极限 (μ−μ₀)/ε²→μ₂，(Λ−λ₀)/ε²→λ₂，Re Λ/ε²→Re λ₂>0。阈值依赖深度。L 的乘积导数使用输出 j+μ，H¹ 由 ∑(1+j²)(|v₁ⱼ|²+|v₂ⱼ|²)<∞ 定义。
- t=tanh α，g=αc₀，w(q)=√(q tanh(αq)/t)。x∈(0,1/2)，w(x)+w(x+2)=2，u=w(x)，s=x+u，u²<x<2−4u+u²。n=−2,m=0,μ₀=−x,λ₀=−igs。F=N/[8x(1−u)(x+u)(x+2)]>0，N 及配方见证明稿 (8)–(9)。SₙSₘ=−g²x²(x+2)²F²/[u(2−u)]，C=√(−SₙSₘ)/2。群速斜率 dₙ=−1+w′(x+2), dₘ=−1−w′(x)，ν=(Bₘₘ−Bₙₙ)/(dₙ−dₘ)。
- 分支构造用 W=ℓ¹，unpack f j=fⱼ/2^|j|，φ 表示 cos。y=e•G(y)，η=e(φ+y₂₁)，u_S=c₀e(φ+y₂₂)，c=c₀(1+e y₁)。谱复参数 p=(e,z)，μ=−x+νe²，ξ=s+e²z，Λ=−igξ。Q 补空间与投影为斜投影，两个共振模态各保留一条非共振线。

## 证据等级与维护

**文献猜想**为原文任意波数的 p=2 二阶不稳定性。**数值证据**为图 3、4 及 α=1 的 C≈0.0710313。**非形式化证明**为证明稿第 1–6 节，包括更强的四阶余项。**精确代数复算**为 verification/verify.py 的 12 个 SymPy 等式。**Lean 内核**只覆盖真实编译过的声明及其类型。只有无额外前提、无占位公理、审计通过的定理 : Paper.P1 才能宣布形式化完成。

每个重要引理写入 [进度表](Progress.md) 或该条指定的专题记录，包含依赖、核验方式、未闭合输入。证明路线失败时更新 [失败记录](Failures.md)。独立阶段用 research/checkpoints/NN-*.md 固化，附源码提交、审计入口和下一步。最新状态按编号读取，局部编译成功不替代整库复验。

## 恢复命令

Windows PowerShell 在本仓库运行。先查 git status --short 和最新检查点。用 rg -n 定位声明，只读附近行。使用本地锁定缓存时运行 lake --packages=.lake/local-overrides.json build，将完整输出重定向到 .lake，终端只看首个错误与退出码。审计同样使用 lake --packages=.lake/local-overrides.json env lean verification/P1Audit.lean，再对 verification/GrowthAudit.lean 与 verification/PairAudit.lean 重复。异机按 README 准备锁定依赖后去掉覆盖参数。旧日志目录 research/logs/original 只作历史资料。
