# P2 · 二阶碰撞附近的闭合谱岛

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md)

## 论文原文

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 4.3 节，第 10 页，图 3 后首段，涉及式 (46) 和图 4**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

## 我们的结论

改变 Floquet 指数 μ，增长支和衰减支在两个端点相接，围成一条闭曲线。按 ε² 缩放后，曲线趋于椭圆。

P1 给出一个有增长的 μ。这里把 μ 写成 μ₀ + ε²t，在碰撞附近的给定谱窗内，找出所有周期 Bloch 特征值，并确定失稳区间的两个端点和最大增长率。

## Lean 4 形式化证明

[`p2_ellipse`](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/docs/P2.md)

相关命题　[P1 任意正波数下的二阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.zh-CN.md) · [A2 Floquet 指数](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)
