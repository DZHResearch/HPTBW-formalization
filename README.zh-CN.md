# A3 · 三阶碰撞附近的解析谱支

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · <a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">第 12 页，第 5 节首段</a>

**三阶耦合消失时，两支特征对还能否解析延拓？**

对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。

固定一个允许的内部参数，两条谱支都延伸到正负振幅。中心路径在所有正水深都存在，包括三阶耦合消失的临界水深。

## Lean 4 形式化证明

[`a3`](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/docs/A3.md)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md)
