# 任意小振幅分支的局部唯一性

`HPTBW.Paper.local_unique` 假定参数 α > 0 且两条分支满足 `Paper.Branch`。对同一实振幅 e，在零点的某个去心邻域内，两条分支的波面、速度剖面和波速完全相同。邻域可以依赖参数和这两条分支。

## 证明依据

`HPTBW.Raw` 的 `raw_eqs`、`rawη_tendsto`、`rawU_tendsto`、`rawD_tendsto` 从题设条件给出无权 ℓ¹ 中的稳态方程与小量。卷积估计使用 `HPTBW.Wiener` 的 `norm_convL_le`。若直接套用加权空间的解析隐函数定理，需要另证任意分支具有指数衰减。因此在无权 ℓ¹ 中比较任意两条分支。

## 已验证的推导

- 以 D 表示归一化剖面差的 ℓ¹ 范数之和，M 表示第二组归一化剖面范数之和，z = |Δd| M，其中 d 是相对于线性波速的归一化速度修正。r 控制两组剖面和速度修正。`residual_diff` 分别给出 2(rD+z) 和 3(rD+z) 两个余项差界。
- 写 A = 2‖q‖、K = 6‖R‖+2，其中 q 是基频余弦的无权傅里叶系数，R 为补空间逆。`profile_diff` 对相同振幅给出 D ≤ K(rD+z)。`speed_diff` 用频率 1 的平衡式给出 |Δd| |η′₁+U′₁| ≤ 3rD，撇号指第二组剖面。
- `system_unique` 还比较第二条分支与零解。当 (K+2A)r < 1/2 时有 M ≤ 2A |η′₁+U′₁|，因而 z ≤ 6ArD。再令 (K+6KA)r < 1 即得 D = 0。振幅非零且 η′₁=e/2，故 M > 0，波速也相同。全过程无需除以趋零的振幅。
- `local_unique` 选取正半径，利用原分支的小量条件得到上述界，再用 `rawη_apply` 和 `rawU_apply` 恢复原变量。

## 核验状态

迁移后在 HPTBW-formalization 根目录设置项目和 Mathlib 缓存的 LEAN_PATH，执行 `lean -o .lake/build/lib/lean/HPTBW/Uniqueness.olean HPTBW/Stokes/Uniqueness.lean`，分步与终稿编译均返回 0。另以 `lean --stdin` 导入 `HPTBW.Uniqueness`，查看 `Branch` 定义、主定理类型与传递公理，返回 0。主定理只依赖 propext、Classical.choice、Quot.sound。该定理证明局部唯一性，分支的存在性与线性化谱分支仍需由各自定理给出。
