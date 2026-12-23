# P4 · 一般模态差的增长阶数与六阶例外

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P4.md)

固定整数 p ≥ 4，除有限个水深外，局部谱岛宽度与最大增长率均为 p 阶。在一个 p = 4 的例外水深，两者都是六阶。

## 定理与适用条件

所有正水深都满足 p 阶上界。例外集合随 p 而定。集合之外，首项系数非零，因而能确定首个非零项的阶数。

在指定的 p = 4 水深，四阶系数为零，六阶系数严格为正。这个例子排除了“所有水深的首个非零项都恰为 p 阶”的加强解释，与原文的大 O 上界相容。

[sixth_isola](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L58) · [ArcSolvability](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcSolvability.lean#L81)

相关结果  [P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) · [P5 碰撞波数的三项渐近展开](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[f6b9bb34](https://github.com/DZHResearch/HPTBW-formalization/commit/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 18](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)。引用形式化结果时，请注明分支和实际使用的提交。
