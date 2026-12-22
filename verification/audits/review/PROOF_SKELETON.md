# 审计提纲与证明义务

[报告](PROOF_AUDIT.md) · [数学证明](Proof.md) · [声明索引](evidence/Index.md) · [全部项目内直接依赖](evidence/dependencies.tsv)

`T` 表示主定理或其项目依赖中已证明的内容，`D` 表示定义和参数选取，`M` 表示审稿解释或另行给出的纸笔证明。层号按逆推次序排列。

| 层 | 证明义务 | 检查点 | 结果 |
| --- | --- | --- | --- |
| 0 | 第 4 节的量词和第 3 节判据 | 固定正波数、水深，取一个 Floquet 指数，增长率严格二阶 | M，报告 1–2 |
| 1 | 输出存在且可增长 | `any_wavenumber`，`Eigen.evolves`，`collision_modes` | T |
| 2 | 物理输入恢复方程 | `Stokes`，`Equation8`，`K_deriv`，`equation8_iff` | D、T |
| 3 | 光滑实偶背景与分支往返 | `smooth_iff`，`steady_iff`，`small_cf`，`branch_equivalence` | T |
| 4 | 扰动定义域和算子 | `weak_iff`，`sobolev_L_iff`，`product_rule`，`action_iff`，`spectrum_iff` | T |
| 5 | 排除空命题与选错分支 | `Germ.branch`，`local_unique`，`p1` | T |
| 6 | 真实特征对和一致参数 | `explicit_growth`，`complex_split`，`Chart.factor`，`Chart.recover` | T |
| 7 | 实现无穷块及补空间逆 | `germ_blocks`，`analytic_pencil`，`stabil_isUnit`，`uniform_gap` | T |
| 8 | 严格耦合与时间尺度 | `physical_signs`，`growth_eq`，`drift_eq`，`residual` | T，另见独立有理式复算 |
| 9 | 左行、实值扰动、内部漂移区间 | 证明 8–9 | M，主声明之外 |

假设仅在第 0、2 层由论文读法确定。$`S`$ 的光滑性是空间正则性。$`\varepsilon`$ 是第一谐波的实余弦振幅。$`\mu`$ 是实 Floquet 指数，$`\Lambda`$ 为无量纲复谱参数。所有 $`\varepsilon\to0`$ 先固定 $`\alpha=\kappa h_0`$。定常方程在含零邻域成立，失稳在去心邻域成立。参数对分支统一，阈值对分支局部。未交换水深极限与小振幅极限。
