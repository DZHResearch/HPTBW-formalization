# A2 · 沿解析路径追踪整个失稳区间

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/docs/A2.md)

对 p = 2，一族解析的 Floquet 路径覆盖整个局部失稳区间，并追踪两个端点和唯一的最大增长点。

## 定理与适用条件

在 μ = μ₀ + ε²t 的尺度上，可以把左右端点和最大增长点写成振幅的解析函数。固定一个足够小的非零振幅后，改变路径参数就能遍历区间。

这里的解析性针对 Floquet 指数。沿相同路径选取解析特征对需要研究判别式，详见 A1。

相关结果  [P2 二阶碰撞附近的闭合谱岛](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md) · [A1 特征对何时随振幅解析变化？](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[46acabc1](https://github.com/DZHResearch/HPTBW-formalization/commit/46acabc1d0e52ff228b9597140ce9cc7408bc430) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 7](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)。引用形式化结果时，请注明分支和实际使用的提交。
