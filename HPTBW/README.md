# A3 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.A3.a3`](A3.lean#L112)

## Reading order / 建议阅读顺序

[A3Scale](Analyticity/ThirdCollision/A3Scale.lean) → [A3Roots](Analyticity/ThirdCollision/A3Roots.lean) → [A3Branch](Analyticity/ThirdCollision/A3Branch.lean) → [A3](A3.lean)

The entry module and its recursive project imports cover 127 of 264 modules. / 以下列出本入口递归导入涉及的目录，含入口共 127 个模块。本分支保留的全部 264 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Analysis](Analysis/) | Analytic fixed points and implicit roots · 解析不动点与隐式根 | 3 |
| [Fourier](Fourier/) | Periodic calculus and sequence spaces · 周期函数与序列空间 | 11 |
| [PhysicalSpace](PhysicalSpace/) | Traveling waves and Bloch eigenpairs · 行波方程与 Bloch 特征对 | 11 |
| [Stokes](Stokes/) | Wave profiles and local branches · 波形与局部分支 | 12 |
| [Reduction](Reduction/) | Schur complement and reconstruction · Schur 补与特征向量重构 | 12 |
| [Instability/Quadratic](Instability/Quadratic/) | Second-order growth · 二阶增长 | 19 |
| [Instability/Isola](Instability/Isola/) | Local spectral curve and endpoints · 局部谱岛与端点 | 1 |
| [Instability/Quintic](Instability/Quintic/) | Growth at the cubic zero · 三阶耦合零点处的五阶增长 | 3 |
| [Instability/SixthOrder](Instability/SixthOrder/) | Growth at the quartic zero · 四阶耦合零点处的六阶增长 | 5 |
| [Certificates/Cubic](Certificates/Cubic/) | Cubic zero and coefficient bounds · 三阶零点与系数界 | 4 |
| [Certificates/Quartic](Certificates/Quartic/) | Quartic zero and coefficient bounds · 四阶零点与系数界 | 7 |
| [HigherOrder/Resonance](HigherOrder/Resonance/) | General collision equation · 一般模态差的碰撞方程 | 6 |
| [HigherOrder/Operator](HigherOrder/Operator/) | Full pencil and reduction · 算子束与约化 | 12 |
| [HigherOrder/Center](HigherOrder/Center/) | Detuning and center · 失谐与中心位置 | 4 |
| [HigherOrder/Morse](HigherOrder/Morse/) | Local normal coordinates · 局部标准形坐标 | 5 |
| [Analyticity/ThirdCollision](Analyticity/ThirdCollision/) | Third collision · 三阶碰撞的解析谱支 | 7 |
| [A3](A3.lean), [Physical](Physical.lean) | Public results · 结果入口 | 2 |
