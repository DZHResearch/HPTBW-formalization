# A2 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.Physical.a2`](A2.lean#L34)

## Reading order / 建议阅读顺序

[A2Statement](Analyticity/Floquet/A2Statement.lean) → [A2Geometry](Analyticity/Floquet/A2Geometry.lean) → [A2Paths](Analyticity/Floquet/A2Paths.lean) → [A2](A2.lean)

The entry module and its recursive project imports cover 96 of 260 modules. / 以下列出本入口递归导入涉及的目录，含入口共 96 个模块。本分支保留的全部 260 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Analysis](Analysis/) | Analytic fixed points and implicit roots · 解析不动点与隐式根 | 3 |
| [Fourier](Fourier/) | Periodic calculus and sequence spaces · 周期函数与序列空间 | 11 |
| [PhysicalSpace](PhysicalSpace/) | Traveling waves and Bloch eigenpairs · 行波方程与 Bloch 特征对 | 11 |
| [Stokes](Stokes/) | Wave profiles and local branches · 波形与局部分支 | 12 |
| [Reduction](Reduction/) | Schur complement and reconstruction · Schur 补与特征向量重构 | 12 |
| [Instability/Quadratic](Instability/Quadratic/) | Second-order growth · 二阶增长 | 19 |
| [Instability/Isola](Instability/Isola/) | Local spectral curve and endpoints · 局部谱岛与端点 | 18 |
| [HigherOrder/Resonance](HigherOrder/Resonance/) | General collision equation · 一般模态差的碰撞方程 | 1 |
| [Analyticity/Floquet](Analyticity/Floquet/) | Analytic Floquet paths · 解析 Floquet 路径 | 3 |
| [A2](A2.lean), [P2](P2.lean), [Physical](Physical.lean) | Public results · 结果入口 | 3 |
