# 原论文与 Lean 定理逐项对照

[返回首页](../README.zh-CN.md) · [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136)

下列编号由项目添加。引文保留原文拼写，P1 的 wavenumer 即 wavenumber。

## P1 · 任意正水深下的二阶失稳

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">第 10 页，式 (49) 后</a>

> “We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”

对每个 α > 0，模态差 p = 2 的碰撞都会产生增长模态。增长率的首项为 C(α)ε²，其中 C(α) > 0。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/Physical.lean#L38) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/docs/Proof.md)

## P2 · 二阶碰撞附近的闭合谱岛

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">第 10 页，图 3 下方</a>

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

改变 Floquet 指数 μ，增长支和衰减支在两个端点相接，围成一条闭曲线。按 ε² 缩放后，曲线趋于椭圆。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/docs/P2.md)

## P3 · 临界水深下的五阶失稳

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">第 12 页，式 (53) 后</a>

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

在 p = 3 的三阶耦合恰好消失的水深，仍有五阶增长。这给出了原论文第 5 节无失稳猜想的反例。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/docs/P3Correspondence.md)

## P4 · 一般模态差的增长阶数与六阶例外

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">第 18 页，第 6 节第 2 段</a>

> “We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

固定整数 p ≥ 4，除有限个水深外，局部谱岛宽度与最大增长率均为 p 阶。在一个 p = 4 的例外水深，两者都是六阶。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P4.md)

## P5 · 碰撞波数的三项渐近展开

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21">第 21 页，引理 A3 后第 2 点</a>

> “Formal arguments suggest quadratic growth in this limit.”

固定 α > 0，碰撞波数的绝对值随模态差的绝对值二次增长，首项系数为 tanh(α)/4。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/docs/P5.md)

## A1 · 特征对何时随振幅解析变化？

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">第 7 页，式 (26) 前</a>

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

对 p = 2，固定 Floquet 指数或沿谱岛内部的解析路径，可以解析地选取归一化特征对。穿越端点时解析性可能失效。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/docs/A1.md)

## A2 · 沿解析路径追踪整个失稳区间

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">第 7 页，式 (30) 前</a>

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

对 p = 2，一族解析的 Floquet 路径覆盖整个局部失稳区间，并追踪两个端点和唯一的最大增长点。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/docs/A2.md)

## A3 · 三阶碰撞附近的解析谱支

<a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">第 12 页，第 5 节首段</a>

> “We assume these data and the Floquet exponent vary analytically with ε.”

对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。

[Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/HPTBW/A3.lean#L105) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/docs/A3.md)
