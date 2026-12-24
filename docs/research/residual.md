# 原谱算子与约化方程的对应

工作文件为 `HPTBW/Reduction/Residual.lean`，依赖 `Steady`、`Transfer` 和 `Harmonic`。目标为逐模态恒等式，适用于正水深和非零输出波数，不假定输入是特征向量。

## 加权空间到物理变量

`emit` 对两个分量去权重，并对第二分量乘以正向波速。利用 `unpack_H1`、`unpack_injective` 和 `carrier_c₀_pos` 证明输出属于定义域且映射为单射。`scaledK_restore` 用 `carrier_c₀_sq` 还原色散因子。首次检查中，单射、零向量和色散还原通过。定义域证明需要在简化前显式展开 `emit`，已修正并通过编译。

## 卷积的尺度

`cross_emit` 和 `cross_vel` 依靠 `fixed_profiles` 与 `unpack_cross` 消去实部，并分别提取输入速度和背景速度的波速因子。两条均已通过编译。

## 逐模态残差

`residual` 以 q = x − j − νe² 记输出波数的相反数。原算子中的双曲正切利用奇性和 `scaledK_restore` 转换。速度使用 `speed_eq`，谱参数使用 `freq` 和 `shift`。两个分量已通过编译。证明只要求 q ≠ 0，振幅 e 可为零。

## 核验结果

在仓库根目录用已锁定的依赖路径运行 `lean -o .lake/build/lib/lean/HPTBW/Residual.olean HPTBW/Reduction/Residual.lean`，退出码为 0。另起 Lean 进程导入 `HPTBW.Residual`，核对导出类型并执行 `#print axioms`。`emit_H1`、`emit_inj`、`emit_zero` 和 `residual` 的传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。此处证明的是逐模态恒等式。将其与约化方程的核向量连接属于后续步骤。
