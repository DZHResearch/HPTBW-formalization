# P1 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.Physical.any_wavenumber`](Physical.lean#L46)
- [`HPTBW.Physical.spectral_pair`](Physical.lean#L78)

## Reading order / 建议阅读顺序

[EquationEight](PhysicalSpace/EquationEight.lean) → [Resonance](Foundations/Resonance.lean) → [Schur](Reduction/Schur.lean) → [Sign](Instability/Quadratic/Sign.lean) → [Conjecture](Instability/Quadratic/Conjecture.lean) → [Physical](Physical.lean)

The entry module and its recursive project imports cover 72 of 74 modules. / 以下列出本入口递归导入涉及的目录，含入口共 72 个模块。本分支保留的全部 74 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Analysis](Analysis/) | Analytic fixed points and implicit roots · 解析不动点与隐式根 | 3 |
| [Fourier](Fourier/) | Periodic calculus and sequence spaces · 周期函数与序列空间 | 11 |
| [PhysicalSpace](PhysicalSpace/) | Traveling waves and Bloch eigenpairs · 行波方程与 Bloch 特征对 | 11 |
| [Stokes](Stokes/) | Wave profiles and local branches · 波形与局部分支 | 12 |
| [Reduction](Reduction/) | Schur complement and reconstruction · Schur 补与特征向量重构 | 12 |
| [Instability/Quadratic](Instability/Quadratic/) | Second-order growth · 二阶增长 | 19 |
| [Physical](Physical.lean) | Public results · 结果入口 | 1 |
