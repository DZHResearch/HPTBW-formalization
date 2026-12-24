# P3 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.CDT.critical_zero`](P3Correspondence.lean#L103)
- [`HPTBW.CDT.counterexample`](P3Correspondence.lean#L114)

## Reading order / 建议阅读顺序

[P3Formula](Certificates/Cubic/P3Formula.lean) → [P3](Certificates/Cubic/P3.lean) → [FiveMain](Instability/Quintic/FiveMain.lean) → [P3Correspondence](P3Correspondence.lean)

The entry module and its recursive project imports cover 124 of 145 modules. / 以下列出本入口递归导入涉及的目录，含入口共 124 个模块。本分支保留的全部 145 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Analysis](Analysis/) | Analytic fixed points and implicit roots · 解析不动点与隐式根 | 3 |
| [Fourier](Fourier/) | Periodic calculus and sequence spaces · 周期函数与序列空间 | 11 |
| [PhysicalSpace](PhysicalSpace/) | Traveling waves and Bloch eigenpairs · 行波方程与 Bloch 特征对 | 11 |
| [Stokes](Stokes/) | Wave profiles and local branches · 波形与局部分支 | 12 |
| [Reduction](Reduction/) | Schur complement and reconstruction · Schur 补与特征向量重构 | 12 |
| [Instability/Quadratic](Instability/Quadratic/) | Second-order growth · 二阶增长 | 19 |
| [Instability/Quintic](Instability/Quintic/) | Growth at the cubic zero · 三阶耦合零点处的五阶增长 | 40 |
| [Certificates/Cubic](Certificates/Cubic/) | Cubic zero and coefficient bounds · 三阶零点与系数界 | 11 |
| [P3Correspondence](P3Correspondence.lean), [Physical](Physical.lean) | Public results · 结果入口 | 2 |
