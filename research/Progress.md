# 进度与依赖

## 00 · 迁移基线 56e1f90

|路径与主声明|关键前件|状态|
|---|---|---|
|Model.Paper.P1（命名空间 HPTBW.Paper，文件 Model.lean）|题面与原文|定义，未证明|
|Resonance.resonance, modes, detuning_pos → Collision.collision|α>0，单调性、介值定理|编译通过|
|Sign.sign → Coupling.projection_signs → Harmonic.physical_signs|共振域、双曲加法、二阶谐波和中间模态逆|核验有限耦合，仍需与实际算子系数相等|
|Gap.uniform_gap, blockInv_bound + Fourier + Endpoints → Complement.complement_inverse, rescale_id|全部整数模态、非共振逆界、共振方向约束|编译通过，零振幅补空间 L²→H¹|
|Schur.kernel_iff, regular_det + Implicit.implicitRoot_slice → Split.complex_split → Transfer.transfer|Banach 分块正则、原算子因子分解与两列|有条件核验，未构造所需全部输入|
|Limits.finish → Assembly.sufficient|上述结果、Existence、Realization|条件定理，见 logs/axioms.log|
|Wiener + Weight + WeightedConv + Carrier + Waves + Fixed → RealGerm.symmetric_germ → Steady.steady_germ|解析局部固定点、反射与共轭、二次谐波|编译通过，需合成 Branch|
|BaseInverse.stabil_isUnit, SpectralFamily.spectral_family|带权 ℓ¹、除以 q 后的对角符号|已编译，需接入具体谱块|
|Raw.raw_eqs → Uniqueness.residual_diff|任意 Branch 的卷积与差估计|只有差估计，尚待局部唯一性|

表中点号前为模块简名。v0.1.0 构建与 8 项审计见 logs。后续专题记录包括 uniqueness.md、residual.md、projections.md，按实际生成的文件查阅。

## 01 · 行波存在性

- Germ.branch 依赖 steady_germ、unpack_small 和实轴限制的连续性。已通过直接编译。由对称解析固定点构造原速度、剖面，满足模型 Branch 的全部要求。
- existence 依赖 symmetric_germ 和 Germ.branch，对所有 α>0 提供行波见证。直接编译通过，不要求外部传入形式展开。
- of_realization 依赖 existence 和 sufficient，类型为 Realization → P1，仍有一个未消去的前提。完整 P1 尚未通过。
