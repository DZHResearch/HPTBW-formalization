# 一般阶增长率与有限例外性的反向核对

本页从要解释的物理量回溯至模型与系数定义。检查范围为本仓库的右行、实偶、两积分常数为零的 Stokes 分支，在一个给定非零碰撞附近的周期 Bloch 点谱。公式编号沿用 [P4 推导](../docs/P4.md)。本页是源码核对，公理与重放以本次统一日志为准。

## 1　物理窗口里的最大值

[PhysicalPeak](../HPTBW/HigherOrder/Peak/PhysicalPeak.lean) 的 **localGrowth** 直接对 $|y|<\delta$、 $|z|<r$ 内所有实 $y$、复 $z$ 取满足 Physical.Eigen 的实部。Bloch 指数为 $-(x+y)$ 模整数移回第一布里渊区。对应频率与增长率为

$$
\lambda=-i a c(e)\big[x+w_a(x)+z\big],\qquad
\Re\lambda=a c(e)\Im z .
$$

速度由 Stokes 条件趋于正的 $c_0$，故充分小振幅保序。**physical_peak** 同时使用趋近原点的取等点和整个邻域的上界。由此即使两个窗口均开，也确实取得最大值。窗口可依赖固定的模态差、水深与分支，振幅阈值可再依赖窗口。**physical_rate** 把精确最大值转为双侧极限和大 O 估计。对首项为零的情形，这个估计本身不会给出首个非零阶数。

[AllOpPhysical](../HPTBW/HigherOrder/Operator/AllOpPhysical.lean) 的 **physical_reduction** 同时提供分支存在与对每个物理分支的谱等价。[AllOp](../HPTBW/HigherOrder/Operator/AllOp.lean) 的 **reduction** 用全空间补块可逆性处理两个方向。行列式为零可构造非零向量。反向使用满射性与原特征向量不相容的条件排除遗漏。[AllOpGap](../HPTBW/HigherOrder/Operator/AllOpGap.lean) 对所有整数指标隔离共振，零波数由未经波数除法的矩阵方程处理。归一化的 [Schur 条目](../HPTBW/HigherOrder/Operator/SchurSym.lean) 只在保留指标除以相应因子。

## 2　从全部根回到中心耦合

[CenterMaximum](../HPTBW/HigherOrder/Center/CenterMaximum.lean) 的 **Crossing.attained** 给出解析对角零点 $(z_c,y_c)$ 以及趋于 $1/\sqrt{-A_0A_p}$ 的因子 $G(e)$。在平移前的行列式零点上，最大虚部等于 $|\beta(e)|G(e)$，其中 $\beta$ 是平移后耦合在新原点的实部。**Attains** 的两项分别要求实际零点取等、所有附近零点都受控，后一项没有预先限制 $y=O(|\beta|)$。**Attains.unshift** 使用中心实性把局部结论送回原始坐标。

* [Center](../HPTBW/HigherOrder/Center/Center.lean) 先分别在固定 $(e,y)$ 上对频率解两条对角方程，再对两个解的差求解 $y$。速度之差非零给出第二次消元的可逆性。局部唯一性随两步消元给出。[CenterReflection](../HPTBW/HigherOrder/Center/CenterReflection.lean) 将三实变量上的实值性逐坐标延拓为复共轭对称。[CenterReal](../HPTBW/HigherOrder/Center/CenterReal.lean) 再用唯一性证明实振幅的中心为实。
* [CenterCrossing](../HPTBW/HigherOrder/Center/CenterCrossing.lean) 从 $F=AD-C^2$、零点和一阶导数算出 $F_{zz}=2A_0A_p<0$。[MorseGrowth](../HPTBW/HigherOrder/Morse/MorseGrowth.lean) 用解析逆坐标列出两根并证明穷尽性。实临界值为 $M$ 时，较大虚部等于 $\sqrt{-M W}$， $W(0)=1/(-A_0A_p)$。Lean 中 Real.sqrt 在非正数上取零，两个实频率的情形对应零增长。
* [DiscriminantBridge](../HPTBW/HigherOrder/Discriminant/DiscriminantBridge.lean) 把复 Morse 恒等式限制在实切片。由 $\partial_z F(e,y,0)=m(2K-K_z m)$，在非零分母处解出 $m=\beta f+y g$。其中 $f(0)=0$， $g(0)=(v+w)/2$。这里 $K$ 是 Morse 二次因子。[DiscriminantExpansion](../HPTBW/HigherOrder/Discriminant/DiscriminantExpansion.lean) 代回得到 $-M=\beta^2 U+\beta y V-y^2 H$，原点三个系数分别为 $1,0,-A_0A_p(v-w)^2/4$。全过程不除以 $\beta$。
* [Discriminant](../HPTBW/HigherOrder/Discriminant/Discriminant.lean) 将三系数乘以连续正因子 $W$。[Peak](../HPTBW/HigherOrder/Peak/Peak.lean) 在实参数闭区间取最大值，利用配方的上界与中心下界夹住系数，并证明取等参数趋零。当 $\beta=0$ 时选择中心系数的连续极限，乘回 $|\beta|$ 后最大值精确为零。

[SchurSlope](../HPTBW/HigherOrder/Operator/SchurSlope.lean) 的 **crossing** 用实际算子条目的偏导数构造斜率和符号条件。[LeadingExtract](../HPTBW/HigherOrder/Coupling/LeadingExtract.lean) 的 **coupling_jet** 将解析路径上全算子列的首项识别为 **force (physical p a) p**。更低阶项全为零。沿任意已认证的中心路径，该首项由式 (5)、(6) 决定。

## 3　有限例外集的两端

[GeneralCoupling](../HPTBW/HigherOrder/Coupling/GeneralCoupling.lean) 的 **finite_exceptional_depths** 只有整数 $p\ge4$ 这个前提。**physical** 中乘子、两支端点斜率使用的 $L_i$ 和中间间隙由实际共振根给出。[GeneralRecurrence](../HPTBW/HigherOrder/Coupling/GeneralRecurrence.lean) 中 **force** 在终点只读取更低指标的列，故不除以终点的零间隙。**J** 和 **V2** 的 $j=0$ 项由零阶行波为零消去。

1. [GeneralRegular](../HPTBW/HigherOrder/Coupling/GeneralRegular.lean) 给表达式清分母。分子和分母在 $(E,Z,X)$ 上全局解析，分母在物理曲线和深水基点均非零。[GeneralAdmissible](../HPTBW/HigherOrder/Coupling/GeneralAdmissible.lean) 对所有实际输入验证这些条件。只对分子证明零点有限即可。
2. 浅水端按 [ResonanceBranch](../HPTBW/HigherOrder/Resonance/ResonanceBranch.lean) 延拓碰撞根，清分母后的分子在零点解析。正半轴内部根也是解析的。[GeneralFinite](../HPTBW/HigherOrder/Resonance/GeneralFinite.lean) 使用解析唯一性与紧致性，避免把内部离散性误当作全轴有限性。
3. [GeneralLine](../HPTBW/HigherOrder/Coupling/GeneralLine.lean) 在 $Z=0$ 和有符号有理切片上计算 $K,L,D$ 的归一化极限。[SliceLimit](../HPTBW/HigherOrder/Coupling/SliceLimit.lean) 与 [SlicePositive](../HPTBW/HigherOrder/Coupling/SlicePositive.lean) 证明末项极限严格正。[SliceGerm](../HPTBW/HigherOrder/Coupling/SliceGerm.lean) 只延拓清分母后的分子与分母，允许辅助切片中间的分母为零。
4. [GeneralCorrection](../HPTBW/HigherOrder/Coupling/GeneralCorrection.lean) 直接将两条色散关系平方相减，得到真实碰撞根 $x=x_\infty-(p^2-1)E/2+o(E)$。[ResonanceDeep](../HPTBW/HigherOrder/Resonance/ResonanceDeep.lean) 给出独立变量的解析表达式与真实根及切片的两重对应。
5. 真实曲线上非零性的 Lean 证明使用 [GeneralDeep](../HPTBW/HigherOrder/Resonance/GeneralDeep.lean) 的等价换元。取 $E=\exp(-2a)$， $Z=\exp(-2ax)$， $v=\exp(-a/2)$， $m=(p-1)^2$， $Z=v^m(1+aE c(a))$， $c(a)\to p^2-1$。令 $r=va c(a)$， $w=1/(a c(a))$，则 $v=rw$ 且 $Z=v^m(1+r v^3)$。[GeneralSubstitution](../HPTBW/HigherOrder/Resonance/GeneralSubstitution.lean) 证明这个代换保留非零解析芽。[GeneralFlat](../HPTBW/HigherOrder/Resonance/GeneralFlat.lean) 把代换后的函数先提出所有公共 $r$ 次幂，再提出剩余函数在 $r=0$ 上的 $w$ 首项。因 $r/w^k\to0$ 对每个固定整数 $k$ 成立，该首项支配余项。这给出充分深水下的非零性，无需给出统一深度阈值。

最后，**all_gaps** 给出所有整数模态差共用的至多可数例外集。上述结论始终是固定水深、固定模态差下的局部谱结论。不同碰撞的窗口、振幅阈值及常数未要求统一。
