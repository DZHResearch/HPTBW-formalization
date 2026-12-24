# 03 · 原时间单位下的显式二阶增长率

源码提交 `74c3da4`。[HPTBW.Paper.explicit_growth](../../../HPTBW/Instability/Quadratic/Growth.lean) 依赖已证明的 germ_blocks。设 $`x`$ 为 $`w(x)+w(x+2)=2`$ 的唯一正根，$`u=w(x)`$，$`g=\alpha c_0`$。对每个固定 $`\alpha>0`$，可选取共同的 $`x,\nu,\lambda_2,\Lambda`$，满足

```math
\mu=-x+\nu\varepsilon^2,\qquad
\lim_{\varepsilon\to0}\frac{\Lambda(\varepsilon)-\lambda_0}{\varepsilon^2}=\lambda_2,\qquad
\lim_{\varepsilon\to0}\frac{\mathrm{Re}\,\Lambda(\varepsilon)}{\varepsilon^2}
=\mathrm{Re}\,\lambda_2
=\frac{g x(x+2) F(x,u)}{2\sqrt{u(2-u)}}=C(\alpha)>0.
```

每条满足 Branch 的分支在各自充分小的双侧非零振幅下，均有区间内的 Bloch 参数和对应的非零 H¹ 特征向量，且 $`\mathrm{Re}\,\Lambda\ge C(\alpha)\varepsilon^2/2`$。

由 physical_projections、scaled_projection_product 和 numerator_pos 比较两个正量的平方，证明 $`g\sqrt{-B_{nm}B_{mn}}=C(\alpha)`$。再对实际矩阵取上半平面根，乘回 $`-ig`$，由系数连续性得到下界。同系列独立上下文核对了系数、正负号、分支量词及审计输出。证明稿中的第二条谱支和 $`O_\alpha(\varepsilon^4)`$ 余项超出已核验范围。

在[检查点 02](02-p1.md) 的重建目录中仅新增 Growth 模块和审计入口，并在原目录重复构建。两处 `lake build`、`lake env lean verification/GrowthAudit.lean` 均返回 0，审计输出逐字节一致。最终共 46 个项目模块。`leanchecker --verbose HPTBW.Growth` 在导入环境上重放新增模块，退出码 0。主模块另有包含依赖的完整内核重放。

[构建日志](../logs/03-growth-build.log) · [导出类型和公理](../logs/03-growth-audit.log) · [内核重放](../logs/03-growth-kernel.log)
