# A3 · 三阶碰撞附近的解析谱支

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md)

## 论文原文

> “Then, the spectral data (25) give rise to the p = 3 high-frequency instability. We assume these data and the Floquet exponent vary analytically with ε.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 5 节，第 12 页，首段，涉及式 (25)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

## 我们的结论

对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。

固定一个允许的内部参数，两条谱支都延伸到正负振幅。中心路径在所有正水深都存在，包括三阶耦合消失的临界水深。

## Lean 4 形式化证明

[`a3`](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/docs/A3.md)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md)
