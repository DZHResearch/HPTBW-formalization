# 完整加权空间的谱算子

`HPTBW/Reduction/FullPencil.lean` 依赖 `Residual`、`Existence`、`BaseInverse` 和 `SpectralFamily`。目标为在所有整数模态上构造 T + e(N + eM)，并将其和原算子的残差逐项对应。

## 接口

`FullPencil` 记录零阶算子、二阶系数的严格可微性和零振幅公式，以及在同一邻域对所有输入及模态成立的残差等式。固定的一阶项 `fullN` 为与基波的加权卷积。

## 已实现的算子族

full_pencil 对任意给定的实漂移 ν 和满足 Germ 的解析剖面 Y 构造 FullPencil。令 g(p) = G(Y(p₁))，固定点式 Y(e) = e g(e,z) 将两个卷积项和速度修正精确整理进二阶系数。spectral_family 同时处理倒数与色散符号。near_zero 选取同一邻域，使 x−νe² 位于 (0,1)，从而与每个整数 j 不同。expanded 和 residual 将这一族还原到原始线性算子。证明在零振幅也成立。

Realize.chart 的输出映射随实振幅改变，乘回 i g (x−j−νe²)，其中这里的 g 表示物理时间尺度 αc₀。对每个参数证明零向量仍映到零。恢复 H¹ 特征向量用 emit_H1 和 emit_inj。见 [主审计](logs/02-p1-audit.log)。
