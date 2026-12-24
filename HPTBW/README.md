# P5 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.P5.p5`](P5.lean#L58)

## Reading order / 建议阅读顺序

[P5Collision](Asymptotics/P5Collision.lean) → [P5Expansion](Asymptotics/P5Expansion.lean) → [P5](P5.lean)

The entry module and its recursive project imports cover 13 of 259 modules. / 以下列出本入口递归导入涉及的目录，含入口共 13 个模块。本分支保留的全部 259 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Certificates/Quartic](Certificates/Quartic/) | Quartic zero and coefficient bounds · 四阶零点与系数界 | 1 |
| [HigherOrder/Resonance](HigherOrder/Resonance/) | General collision equation · 一般模态差的碰撞方程 | 6 |
| [Asymptotics](Asymptotics/) | Signed collision wavenumbers · 带符号碰撞波数的渐近展开 | 2 |
| [P5](P5.lean) | Public results · 结果入口 | 1 |
