# A2 · 沿解析路径追踪整个失稳区间

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md)

## 论文原文

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 4.1 节，第 7 页，式 (30) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## 我们的结论

对 p = 2，一族解析的 Floquet 路径覆盖整个局部失稳区间，并追踪两个端点和唯一的最大增长点。

在 μ = μ₀ + ε²t 的尺度上，可以把左右端点和最大增长点写成振幅的解析函数。固定一个足够小的非零振幅后，改变路径参数就能遍历区间。

## Lean 4 形式化证明

[`a2`](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/docs/A2.md)

相关命题　[P2 局部谱岛的形状](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md) · [A1 归一化特征对](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md)
