# P5 · 碰撞波数的三项渐近展开

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/docs/P5.md)

固定 α > 0，碰撞波数的绝对值随模态差的绝对值二次增长，首项系数为 tanh(α)/4。

## 定理与适用条件

令 q 为整数模态差 p 的绝对值。当 q → ∞ 时，碰撞波数的绝对值满足以下展开。

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

这里研究零振幅时碰撞发生的位置。固定水深是取极限的条件，余项 o(1) 在该条件下趋于零。P4 研究另一种极限，即固定模态差并让振幅趋于零。

相关结果  [P4 一般模态差的增长阶数与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)

[8c8b77bb](https://github.com/DZHResearch/HPTBW-formalization/commit/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 21](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)。引用形式化结果时，请注明分支和实际使用的提交。
