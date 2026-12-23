# 原论文逐项对照

[返回索引](../README.zh-CN.md) · [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

编号由项目添加。引文保留原文拼写。

## [P1 · 任意正波数下的二阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/main/docs/P1.zh-CN.md)

[**第 4.3 节，第 10 页，式 (49) 后、图 3 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

> “We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”

猜想成立。对每个正波数，p = 2 时均有二阶增长。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/68aa8284361d2cfbbe456004fbcbbb76548a99f8/Physical.lean#L38)

## [P2 · 局部谱岛的形状](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md)

[**第 4.3 节，第 10 页，图 3 后首段，涉及式 (46) 和图 4**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)

> “For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”

p = 2 的两条谱支闭合，缩放后趋于椭圆。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/6f987fe91bf463c9b458a787bea03087a34e3752/HPTBW/P2.lean#L63)

## [P3 · 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md)

[**第 5 节，第 12 页，式 (53) 后讨论图 6 的段落**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

猜想有反例。三阶耦合消失时，p = 3 仍有五阶增长。<br>
Lean 4 · [查看反例](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106)

## [P4 · 一般阶与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)

[**第 6 节，第 18 页，以 “We restrict” 开头的段落**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)

> “We restrict to p = 2 and p = 3 in this work, but our method can provide asymptotic expressions for p > 3 isolas. We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

固定 p ≥ 4，除有限个水深外，最大增长率均为 p 阶。p = 4 有六阶例外。<br>
Lean 4 · [一般阶](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [六阶](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58)

## [P5 · 碰撞波数的增长](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md)

[**附录 B，第 21 页，引理 A3 后的第 2 条推论**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)

> “In fact, the sequence {k(p; α)} must grow at least linearly as |p| → ∞. Formal arguments suggest quadratic growth in this limit.”

固定正水深，碰撞波数的绝对值随模态差二次增长。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50)

## [A1 · 归一化特征对](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md)

[**第 4.1 节，第 7 页，式 (26) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

p = 2 时，沿谱岛内部路径可解析选取特征对，穿越端点时可能失效。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110)

## [A2 · Floquet 指数](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)

[**第 4.1 节，第 7 页，式 (30) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

解析路径覆盖 p = 2 的局部失稳区间，并追踪两端点和最大增长点。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26)

## [A3 · 三阶碰撞的谱支](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md)

[**第 5 节，第 12 页，首段，涉及式 (25)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

> “Then, the spectral data (25) give rise to the p = 3 high-frequency instability. We assume these data and the Floquet exponent vary analytically with ε.”

每个正水深下，两支特征对沿构造的路径族解析延拓。<br>
Lean 4 · [查看证明](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105)

## 谱岛与增长阶数示意图

![示意图](isola.zh-CN.svg)

左图为 P2 的极限椭圆。右图用单位系数的幂函数示意 P1、P3 和 P4 例外情形的增长阶数。
