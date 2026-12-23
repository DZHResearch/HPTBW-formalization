# A1 · 特征对何时随振幅解析变化？

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/docs/A1.md)

对 p = 2，固定 Floquet 指数或沿谱岛内部的解析路径，可以解析地选取归一化特征对。穿越端点时解析性可能失效。

## 定理与适用条件

考虑 μ = μ₀ + ε²t(ε)，其中 t 在零点实解析。判别式在零点附近恒非负或恒非正时，可以解析地选取归一化特征对。

沿一条解析路径穿过端点时，判别式可能变号。即使 μ 本身解析，也需要单独检查特征值和归一化特征函数。

相关结果  [P2 二阶碰撞附近的闭合谱岛](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md) · [A2 沿解析路径追踪整个失稳区间](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[b9116493](https://github.com/DZHResearch/HPTBW-formalization/commit/b91164930d7b0740e1737558311fcdc68c8efeb8) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 7](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)。引用形式化结果时，请注明分支和实际使用的提交。
