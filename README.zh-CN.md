# P4 · 一般模态差的增长阶数与六阶例外

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · <a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">第 18 页，第 6 节第 2 段</a>

**首个非零的增长项是否总在 p 阶出现？**

固定整数 p ≥ 4，除有限个水深外，局部谱岛宽度与最大增长率均为 p 阶。在一个 p = 4 的例外水深，两者都是六阶。

所有正水深都满足 p 阶上界。例外集合随 p 而定。集合之外，首项系数非零，因而能确定首个非零项的阶数。

六阶例外与 O(εᵖ) 上界相容。它排除了“所有水深的 p 阶系数都非零”这一更强的解释。

## Lean 4 形式化证明

[`general_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [`sixth_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P4.md)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) · [P5 碰撞波数的增长](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md)
