# 07 · 固定临界水深下的五阶失稳

[主定理与精确量词](../../../HPTBW/Instability/Quintic/FiveMain.lean) · [推导](../../P3.md) · [构建记录](../../../verification/evidence/five-build.txt) · [独立导入和公理审计](../../../verification/evidence/five-audit.txt) · [内核重放](../../../verification/evidence/five-replay.txt)

## 结论与范围

以 [Creedon 等 (2021)](https://doi.org/10.3390/fluids6040136) 式 (8) 的双零积分常数、正波速实偶小振幅分支及第一余弦系数振幅为准。固定一个精确三阶零点和四个实数修正后，存在一条各合格行波族共用的特征值曲线。对每个这样的族，在其充分小的双侧非零振幅下，该曲线给出式 (19)–(20) 的正实部特征值。增长首项是严格正的常数乘以 |ε|⁵。允许小振幅阈值依赖行波族。

该结论处理第 5 节所讨论的高阶失稳问题。三阶消失按原算子的有效耦合定义。与作者独立生成的 Mathematica 表达式的逐项相等、临界根的唯一性、p = 3 整个谱岛和全实线谱分解均未列入声明。

## 核验结果

Lean 4.36.0 重编 40 个新增模块，无错误或警告。独立导入核对了 280 项声明，传递公理限于 propext、Classical.choice、Quot.sound。内核重放覆盖本入口依赖的 123 个项目模块、9,426 个常量，跳过 0 项，重新查到 14 个目标声明。44 个外部直接导入使用预编译对象。重放范围按本入口的传递依赖计算。

## 从结论反查证明

| 核查问题 | 反查结果和源码 |
|---|---|
| 特征向量是否可能为零或只满足有限维方程 | [主定理](../../../HPTBW/Instability/Quintic/FiveMain.lean)同时要求 [MatrixEigen](../../../HPTBW/PhysicalSpace/Operator.lean) 与 [Eigen](../../../HPTBW/PhysicalSpace/PhysicalPDE.lean)。两者都要求至少一个分量非零，周期扰动具有平方可积的弱导数。前者直接给出两行算子等式，后者检验两条通量的一阶变分与 Bloch 导数。 |
| 是否假定了某条解析行波才得到物理结论 | [finish](../../../HPTBW/Instability/Quintic/FiveFinish.lean) 给出一个物理行波族的存在性，利用 [branch_equivalence](../../../HPTBW/Physical.lean) 和局部唯一性转移至全部合格行波族。主定理无输入假设。 |
| 正负振幅是否都覆盖 | [two_roots](../../../HPTBW/Instability/Quintic/FiveOpRoot.lean) 对两个符号分别应用隐函数定理。用相反的根处理负振幅，得到以绝对值五次幂度量的双侧极限。[remainder](../../../HPTBW/Instability/Quintic/FiveFinish.lean) 处理整个复特征值的余项。 |
| 约化行列式是否属于真实算子 | [reduction](../../../HPTBW/Instability/Quintic/FiveMain.lean) 给出行波芽与两列的存在性。以 [实际双分量方程](../../../HPTBW/Instability/Quintic/FiveBase.lean) 为准，在所有整数模态上保留第一行，仅在 −1、−4 处用表面振幅替换第二行。[谱隙](../../../HPTBW/Instability/Quintic/FiveOpGap.lean)、[有界逆](../../../HPTBW/Instability/Quintic/FiveOpInv.lean) 和[解析列](../../../HPTBW/Instability/Quintic/FiveOpBorder.lean)作用于指数加权空间。[提升](../../../HPTBW/Instability/Quintic/FiveOpLift.lean) 用两列的非平凡线性组合消去两个残差，证明零点足以给出原问题的特征值。 |
| 失谐是否小于五阶 | [jac_ne](../../../HPTBW/Instability/Quintic/FiveJac.lean) 由两条色散支的导数证明同一线性系统可逆。[second、fourth](../../../HPTBW/Instability/Quintic/FiveMatch.lean) 消去两条对角项的二阶和四阶。[Detuned.diagonal](../../../HPTBW/Instability/Quintic/FiveDetune.lean) 从六阶余项得到两条对角残差均为五阶小 o。 |
| 五阶公式是否真的来自原算子 | [行波系数](../../../HPTBW/Instability/Quintic/FiveWave.lean) 与 [rows_of](../../../HPTBW/Instability/Quintic/FiveExtract.lean) 提取实际方程的 Taylor 系数。[vanish](../../../HPTBW/Instability/Quintic/FiveRows.lean) 证明所删贡献的消失。[offdiag](../../../HPTBW/Instability/Quintic/FiveMatch.lean) 核验三阶和五阶的带符号系数，另一个方向由[转置对称](../../../HPTBW/Instability/Quintic/FiveOpSym.lean)给出。五阶系数的严格界来自[检查点 06](06-third.md)。 |
| 是否把水深随振幅调走 | [starA](../../../HPTBW/Instability/Quintic/FiveFix.lean) 由存在定理选择，定义无振幅参数。只有 Bloch 指数和谱中心含二、四阶振幅修正。实际频率中的波速保留为该行波族的真实值。 |

另由同系列复核者阅读了原文第 4–6、12 页与上述源码，复查了新增的矩阵表述及量词。依据复核意见在推导中明确了速度扰动的两种归一化和四阶中心的范围。该复核属于同系列源码检查，未作跨模型独立评审。

## 复现

在仓库根目录，使用锁定的工具链与依赖。

```sh
lake build HPTBW.FiveMain
lake env lean -j2 -s65536 verification/FiveAudit.lean
lake env lean -j2 -s65536 --run verification/FiveReplay.lean
```

本次以已构建的旧项目及锁定库为基础，用 [five_build.py](../../../verification/five_build.py) 按依赖重编 40 个新增模块。构建日志给出逐文件 SHA-256，以 LF 换行计。审计逐条检查 280 项声明的传递公理。重放从 FiveMain 递归收集所有导入的项目模块，拒绝项目公理、unsafe 或 partial 声明。外部库沿用预编译对象。源码中的实数结论不依赖 Python 数值求根。

如需复查生成步骤，可在仓库副本的根目录依次运行 `python verification/five_raw.py` 和 `python verification/five_paths.py`。本次在临时目录重新生成的七个 Lean 文件逐字节相同。数值表另由 p3jet 的 critical、calc 与 p3direct 的 check 计算，用 76 位十进制精度。
