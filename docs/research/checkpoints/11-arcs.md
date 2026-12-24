# 11 · 从原算子到一般阶局部谱岛

本次结论针对 $p=m-n\ge4$。振幅为首个余弦系数 $e=2\widehat\eta_1$，水深参数为 $a=\kappa h_0>0$。沿用[原文第 6 节](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)的碰撞问题和[项目的物理分支条件](../../../HPTBW/PhysicalSpace/EquationEight.lean)。行波光滑、实偶，两个积分常数为零，趋于右行平态。每个正水深均存在相应分支。

## 三个入口

| Lean 定理 | 内容 |
| --- | --- |
| [HPTBW.General.operator_test](../../../HPTBW/HigherOrder/Isola/ArcSolvability.lean#L81) | 从与原本征问题双向等价的约化中选取同一列。逐阶求解通往另一共振模态的最高谐波，证明低于 $p$ 阶的目标残差全为零，第 $p$ 阶投影等于实际耦合系数。 |
| [HPTBW.AllOp.general_isola](../../../HPTBW/ArcMain.lean#L52) | 每个固定 $p\ge4$ 有有限例外集 $E_p$。所有正水深均有局部谱支描述和整窗最大增长率 $G_p=C_p(a)|e|^p+o(|e|^p)$。$C_p(a)>0$ 当且仅当 $a\notin E_p$，此时闭合谱弧和正宽度同时成立。 |
| [HPTBW.AllOp.sixth_isola](../../../HPTBW/ArcMain.lean#L66) | 同一个精确水深 $0.77617355837558051<a_*<0.77617355837558052$ 满足 $a_*\in E_4$，$b_4=0$ 且 $0.48620062<b_6<0.48620067$。存在正实部本征值，闭合谱弧的参数宽度和整窗最大增长率均为六阶，排除正四阶增长律。 |

这里 $b_6$ 是归一化耦合系数。物理增长率的首项系数是 [sixthRate](../../../HPTBW/HigherOrder/Growth/QuarticLaw.lean)，其严格正性和与特征值路径系数的一致性均已证明。水深存在性不要求该区间内零点唯一。原文 $O(e^p)$ 的上界成立。若要求每个水深的第一个**非零**实部项恰在 $p$ 阶，第三条给出反例。

## 原方程和可解性条件

[Physical.Eigen](../../../HPTBW/PhysicalSpace/PhysicalPDE.lean) 使用非零周期扰动、线性化通量和弱 Bloch 导数，[Physical.MatrixEigen](../../../HPTBW/PhysicalSpace/Operator.lean) 使用展开后的算子。由 [physical_reduction](../../../HPTBW/HigherOrder/Operator/AllOpPhysical.lean#L78) 和 [scalar_iff](../../../HPTBW/HigherOrder/Growth/IslandLaw.lean) 双向转到二阶行列式。零波数和第一布里渊区的重标号都在原证明中处理。碰撞模式的编号和原色散关系见 [physical_collision](../../../HPTBW/HigherOrder/Growth/HighOrder.lean)。

对单个入射列，从已知低阶系数形成 $N_i,R_i$，记 $L_i=1-(x+w_a(x))/(x+i)$，$D_i=K_i-L_i^2$，$K_i=\tanh(a(x+i))/((x+i)\tanh a)$。在未加谱分裂项的目标方程中，两行是
$$
-L_i h_i+r_i+N_i=0,\qquad K_i h_i-L_i r_i+R_i=0.
$$
第二行加第一行的 $L_i$ 倍得到 $D_i h_i+L_iN_i+R_i=0$。对 $0<i<p$，$D_i>0$ 给出唯一解。终点 $D_p=0$，故两行相容当且仅当 $L_pN_p+R_p=0$。由 [coupling_jet](../../../HPTBW/HigherOrder/Coupling/LeadingExtract.lean#L101)，这恰是原算子经规范化的目标残差第 $p$ 阶系数为零的条件，适用于定义中的任意 [解析参数路径](../../../HPTBW/HigherOrder/Coupling/LeadingJets.lean)。相容性判别针对这条入射列的最高谐波，不能据此断言完整本征问题无解。审计对象是从原方程推得的可解性条件，未假定作者另有一套已公开的一般阶程序。

## 怎样获得闭合谱弧

在共同解析中心附近，以 $t$ 表示展开波数的偏移，$z$ 表示归一化频率的偏移。若中心漂移为 $D(e),A(e)$，则
$$
\mu=\operatorname{zoneMu}(-(x+D(e)+t)),\qquad
\lambda=-ia c(e)[x+w_a(x)+A(e)+z].
$$
[ArcAxis](../../../HPTBW/HigherOrder/Isola/ArcAxis.lean) 和 [ArcBand](../../../HPTBW/HigherOrder/Isola/ArcBand.lean) 将判别式的符号条件化为 $|F(e,t)|<|b(e)|$，其中 $\partial_t F(0,0)>0$。两个等号解给出端点 $\ell(e),h(e)$。[Isola](../../../HPTBW/HigherOrder/Isola/ArcBridge.lean#L20) 证明 $\ell/|e|^n\to-W$、$h/|e|^n\to W$。当首项非零时 $W>0$，因此宽度为 $2W|e|^n+o(|e|^n)$。对其他例外水深，仅由一般阶结论可知 $W=C_p=0$，允许更高阶开口或退化。

[Window](../../../HPTBW/HigherOrder/Isola/ArcWindow.lean#L22) 在移动中心的固定大小窗口中穷尽两根，含不稳定区外的中性延伸。依次选足够小的频率半径、波数半径和振幅。[Loop](../../../HPTBW/HigherOrder/Isola/ArcLoop.lean#L11) 则描述原时间单位下的谱弧。两支连续、各自单射，关于虚轴对称，仅在对应端点相交。正实部恰好对应开区间。

不自交的证明利用 [ArcUnique](../../../HPTBW/HigherOrder/Isola/ArcUnique.lean) 和 [ArcPair](../../../HPTBW/HigherOrder/Isola/ArcPair.lean)。行列式 $f$ 的频率差商解析延拓到重根处，取值为 $\partial_z f$。共轭根对确定差商中的两个频率。在原点，差商对偏移 $t$ 的导数为 $-a_0d_0(v+w)\ne0$，其中 $a_0,d_0$ 是两条对角元对频率的导数，$v,w$ 是两支的斜率。严格可微性保证同一根对局部只可能对应一个 $t$。

[GrowthLaw](../../../HPTBW/HigherOrder/Growth/HighOrder.lean#L19) 使用固定在原碰撞处的联合窗口，先取波数半径，再取频率半径。它断言最大值实际取到且控制全部局部点谱。窗口和小振幅阈值可依赖 $p,a$ 及所选分支。结论不涉及其他碰撞、全局谱分离或连续谱。

## 复核

Lean 4.36.0 本次重编 10 个新增模块，复用 206 个已与统一构建清单比对源码哈希的模块。内核重放覆盖这 216 个项目模块的 16,609 个常量，零跳过。58 条声明全部仅使用 `propext`、`Classical.choice`、`Quot.sound`。可解性与谱几何均进入本次审计。这里记录机器核验，独立同行评议另计。

见 [构建清单](../../../verification/evidence/arc-build.txt)、[定义、定理类型和公理](../../../verification/evidence/arc-audit.txt)、[内核重放](../../../verification/evidence/arc-replay.txt) 和 [机器摘要](../../../verification/evidence/arc-summary.json)。项目根目录下可用以下命令检查归档或从头构建。

~~~powershell
python verification/arc_verify.py
lake env python verification/run_arcs.py
~~~

后者使用锁定的 Lean 和 Mathlib，默认重编全部项目依赖。已有[第 09 阶段](09-unified.md)的统一构建时可加 `--cached-base` 复用已核对源码的既有模块。两种方式都在 `.lake/arc-results` 下生成新记录，均对完整项目依赖执行内核重放。外部库使用编译缓存。
