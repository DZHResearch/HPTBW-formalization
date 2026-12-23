# A1 · 特征对何时随振幅解析变化？

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md)

## 论文原文

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 4.1 节，第 7 页，式 (26) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## 我们的结论

对 p = 2，固定 Floquet 指数或沿谱岛内部的解析路径，可以解析地选取归一化特征对。穿越端点时解析性可能失效。

考虑 μ = μ₀ + ε²t(ε)，其中 t 在零点实解析。判别式在零点附近恒非负或恒非正时，可以解析地选取归一化特征对。

## Lean 4 形式化证明

[`a1`](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/docs/A1.md)

相关命题　[A2 Floquet 指数](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)
