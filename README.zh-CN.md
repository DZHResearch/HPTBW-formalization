# P2 · 二阶碰撞附近的闭合谱岛

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/docs/P2.md)

改变 Floquet 指数 μ，增长支和衰减支在两个端点相接，围成一条闭曲线。按 ε² 缩放后，曲线趋于椭圆。

## 定理与适用条件

P1 给出一个有增长的 μ。这里把 μ 写成 μ₀ + ε²t，在碰撞附近的给定谱窗内，找出所有周期 Bloch 特征值，并确定失稳区间的两个端点和最大增长率。

相关结果  [P1 任意正水深下的二阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [A1 特征对何时随振幅解析变化？](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md) · [A2 沿解析路径追踪整个失稳区间](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[d3d1a7a8](https://github.com/DZHResearch/HPTBW-formalization/commit/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap2) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 10](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)。引用形式化结果时，请注明分支和实际使用的提交。
