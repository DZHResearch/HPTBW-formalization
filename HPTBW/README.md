# P4 · Lean source guide / 源码导读

[English](../README.md) · [简体中文](../README.zh-CN.md) · [Audit](../verification/TheoremAudit.lean)

Use `import HPTBW` on this branch. Start with the theorem statements below. / 本分支统一使用 `import HPTBW`。可先读以下定理陈述。

- [`HPTBW.AllOp.general_isola`](ArcMain.lean#L52)
- [`HPTBW.AllOp.sixth_isola`](ArcMain.lean#L66)
- [`HPTBW.AllOp.fifth_isola`](QuinticLaw.lean#L96)
- [`HPTBW.AllOp.sixth_measured`](QuinticLaw.lean#L75)
- [`HPTBW.Depth.moving_zero`](MovingZero.lean#L23)
- [`HPTBW.Depth.moving_neutral`](MovingNeutral.lean#L13)
- [`HPTBW.AllOp.exceptional_isola`](ExceptionalIsland.lean#L19)

## Reading order / 建议阅读顺序

[HighOrder](HigherOrder/Growth/HighOrder.lean) → [ArcBridge](HigherOrder/Isola/ArcBridge.lean) → [SixMain](Instability/SixthOrder/SixMain.lean) → [ArcMain](ArcMain.lean)

[ArcMeasured](HigherOrder/Isola/ArcMeasured.lean) → [QuinticLaw](QuinticLaw.lean) → [MovingZero](MovingZero.lean) → [MovingNeutral](MovingNeutral.lean) · [ExceptionalIsland](ExceptionalIsland.lean)

[Comparator](../verification/prepare_challenge.py) checks seven theorems against pinned source revisions for ArcMain, the degeneracy results and the moving-depth neutrality theorem. Earlier dependencies are shared. / 七项定理的对照来自三个固定源码版本，分别对应原版 ArcMain、退化理论和移动水深中性。双方共用更早的依赖模块。

The entry module and its recursive project imports cover 282 of 302 modules. / 以下列出本入口递归导入涉及的目录，含入口共 282 个模块。本分支保留的全部 302 个模块均参与构建。这里按文件导入统计。

| Directory / 目录 | Subject / 数学主题 | Modules / 模块数 |
| --- | --- | ---: |
| [Foundations](Foundations/) | Dispersion and collisions · 色散与模态碰撞 | 3 |
| [Analysis](Analysis/) | Analytic fixed points and implicit roots · 解析不动点与隐式根 | 3 |
| [Fourier](Fourier/) | Periodic calculus and sequence spaces · 周期函数与序列空间 | 11 |
| [PhysicalSpace](PhysicalSpace/) | Traveling waves and Bloch eigenpairs · 行波方程与 Bloch 特征对 | 11 |
| [Stokes](Stokes/) | Wave profiles and local branches · 波形与局部分支 | 12 |
| [Reduction](Reduction/) | Schur complement and reconstruction · Schur 补与特征向量重构 | 12 |
| [Instability/Quadratic](Instability/Quadratic/) | Second-order growth · 二阶增长 | 19 |
| [Instability/Isola](Instability/Isola/) | Local spectral curve and endpoints · 局部谱岛与端点 | 3 |
| [Instability/Quintic](Instability/Quintic/) | Growth at the cubic zero · 三阶耦合零点处的五阶增长 | 44 |
| [Instability/SixthOrder](Instability/SixthOrder/) | Growth at the quartic zero · 四阶耦合零点处的六阶增长 | 33 |
| [Certificates/Cubic](Certificates/Cubic/) | Cubic zero and coefficient bounds · 三阶零点与系数界 | 16 |
| [Certificates/Quartic](Certificates/Quartic/) | Quartic zero and coefficient bounds · 四阶零点与系数界 | 7 |
| [HigherOrder/Resonance](HigherOrder/Resonance/) | General collision equation · 一般模态差的碰撞方程 | 9 |
| [HigherOrder/Coupling](HigherOrder/Coupling/) | Leading coupling and exceptional depths · 首项耦合与例外水深 | 18 |
| [HigherOrder/Operator](HigherOrder/Operator/) | Full pencil and reduction · 算子束与约化 | 14 |
| [HigherOrder/Center](HigherOrder/Center/) | Detuning and center · 失谐与中心位置 | 7 |
| [HigherOrder/Discriminant](HigherOrder/Discriminant/) | Discriminant expansion · 判别式展开 | 4 |
| [HigherOrder/Peak](HigherOrder/Peak/) | Maximum growth rate · 最大增长率 | 4 |
| [HigherOrder/Morse](HigherOrder/Morse/) | Local normal coordinates · 局部标准形坐标 | 8 |
| [HigherOrder/Growth](HigherOrder/Growth/) | Generic law and exception · 一般增长律与例外 | 5 |
| [HigherOrder/Isola](HigherOrder/Isola/) | Local arcs for general gaps · 一般模态差的局部谱弧 | 9 |
| [Depth](Depth/) | Joint analytic dependence and moving zero · 联合解析性与临界水深漂移及谱中性 | 22 |
| [ArcMain](ArcMain.lean), [ExceptionalIsland](ExceptionalIsland.lean), [MovingZero](MovingZero.lean), [MovingNeutral](MovingNeutral.lean), [P3Correspondence](P3Correspondence.lean), [Physical](Physical.lean), [QuinticLaw](QuinticLaw.lean) | Public results · 结果入口 | 7 |
