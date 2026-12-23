# P5 · 碰撞波数的三项渐近展开

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md)

## 论文原文

> “In fact, the sequence {k(p; α)} must grow at least linearly as |p| → ∞. Formal arguments suggest quadratic growth in this limit.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**附录 B，第 21 页，引理 A3 后的第 2 条推论**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)

## 我们的结论

固定 α > 0，碰撞波数的绝对值随模态差的绝对值二次增长，首项系数为 tanh(α)/4。

令 q 为整数模态差 p 的绝对值。当 q → ∞ 时，碰撞波数的绝对值满足以下展开。

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

## Lean 4 形式化证明

[`p5`](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/docs/P5.md)

相关命题　[P4 一般阶与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)
