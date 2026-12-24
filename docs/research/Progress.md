# 进度与依赖

## 05 · 完整局部谱孤岛

[P2 依赖与核验](checkpoints/05-isola.md)覆盖双参数不变图、加权方程满射的反向排除、局部矩阵根、端点、全部最大增长点、闭合参数式和一致椭圆极限。

## 00 · 迁移基线 56e1f90

|路径与主声明|关键前件|状态|
|---|---|---|
|Model.Paper.P1（命名空间 HPTBW.Paper，文件 Model.lean）|题面与原文|定义，未证明|
|Resonance.resonance, modes, detuning_pos → Collision.collision|α>0，单调性、介值定理|编译通过|
|Sign.sign → Coupling.projection_signs → Harmonic.physical_signs|共振域、双曲加法、二阶谐波和中间模态逆|核验有限耦合，仍需与实际算子系数相等|
|Gap.uniform_gap, blockInv_bound + Fourier + Endpoints → Complement.complement_inverse, rescale_id|全部整数模态、非共振逆界、共振方向约束|编译通过，零振幅补空间 L²→H¹|
|Schur.kernel_iff, regular_det + Implicit.implicitRoot_slice → Split.complex_split → Transfer.transfer|Banach 分块正则、原算子因子分解与两列|有条件核验，未构造所需全部输入|
|Limits.finish → Assembly.sufficient|上述结果、Existence、Realization|条件定理，见 research/logs/axioms.log|
|Wiener + Weight + WeightedConv + Carrier + Waves + Fixed → RealGerm.symmetric_germ → Steady.steady_germ|解析局部固定点、反射与共轭、二次谐波|编译通过，需合成 Branch|
|BaseInverse.stabil_isUnit, SpectralFamily.spectral_family|带权 ℓ¹、除以 q 后的对角符号|已编译，需接入具体谱块|
|Raw.raw_eqs → Uniqueness.residual_diff|任意 Branch 的卷积与差估计|只有差估计，尚待局部唯一性|

表中点号前为模块简名。v0.1.0 构建与 8 项审计见 logs。后续专题记录包括 uniqueness.md、residual.md、projections.md，按实际生成的文件查阅。

## 01 · 行波存在性

- Germ.branch 依赖 steady_germ、unpack_small 和实轴限制的连续性。已通过直接编译。由对称解析固定点构造原速度、剖面，满足模型 Branch 的全部要求。
- existence 依赖 symmetric_germ 和 Germ.branch，对所有 α>0 提供行波见证。直接编译通过，不要求外部传入形式展开。
- of_realization 依赖 existence 和 sufficient，类型为 Realization → P1，仍有一个未消去的前提。完整 P1 尚未通过。

## 02 · 稳定化的谱块

- Factory.lean 的 PencilData.recover 与 factor 用 JV=I、TV=JT=JNV=0 和 SR=I，在全 Banach 空间中实现补空间投影。regular 依赖 T+VJ 可逆及 M 联合严格可微。base_column 给出实际需计算的两列。已直接编译，未据此宣称具体模型已接入。
- Residual.lean 的原始 Fourier 残差和速度尺度恢复已完成，依赖和审计见 residual.md。

- Uniqueness.local_unique 在无权 ℓ¹ 比较两条题设分支。Extend.extend 取唯一性和谱结论半径的较小者，of_germ_blocks 因而只需要构造解析分支的谱块。见 [局部唯一性](uniqueness.md)。
- [FullPencil](fullpencil.md) 由 spectral_family、解析行波和 residual 构造精确算子族。Realize.data 用 [共振投影](projections.md) 与 stabil_isUnit 实例化 Factory。chart 逐模态乘回随振幅移动的输出频率，correction 从稳定化逆恢复 T u = N V v。模型与原 P1 未改。
- Second 与 [Drift](drift.md) 给出直接项的常数、二次谐波和群速导数，Direct.direct 还原两行。Via.via_modes 从所有模态的逆方程提取 −3、−1、1。Indirect.indirect_rows 给出与 ν 和 z 无关的实对角修正。共同中间模态 −1 同时贡献两个非对角元。
- [Main.germ_blocks](../../HPTBW/Instability/Quadratic/Main.lean) 先确定实对角元再选 ν，coupling_sum 核对直接与间接项之和。代入 e₁、e₂ 得到精确的 physicalM 和 physicalN。由 physical_signs、transfer 和 of_germ_blocks 得到 **HPTBW.Paper.p1 : P1**。本表此前各节保留当时的条件和未决项。
- 45 个模块由空项目编译目录构建，独立导入 [P1Audit](../../verification/P1Audit.lean) 后检查展开类型及 12 条声明的传递公理，均通过。详见 [检查点 02](checkpoints/02-p1.md)。

## 03 · 显式增长系数

[Growth.lean](../../HPTBW/Instability/Quadratic/Growth.lean) 的 explicit_growth 给出原时间单位的二阶实部极限和半系数下界，所有题设分支共用同一谱曲线。见[审计与边界](checkpoints/03-growth.md)。

## 04 · 两条谱支与共同四阶余项

[HPTBW.Paper.spectral_pair](../../HPTBW/Instability/Quadratic/SpectralPair.lean) 已证明式 (2) 的两条实解析谱支和共同的四阶复模误差界。解析隐函数的唯一性、半周期平移和特征方程到行列式的逆向推导给出偶性。负共轭对称性在同一 Bloch 参数下产生第二条谱支。[推导与核验](checkpoints/04-pair.md) 取代检查点 03 中有关第二支和余项的未决状态。
