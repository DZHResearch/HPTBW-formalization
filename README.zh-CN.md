# A3 · 三阶碰撞附近的解析谱支

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/HPTBW/A3.lean#L105) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/docs/A3.md)

对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。

## 定理与适用条件

固定一个允许的内部参数，两条谱支都延伸到正负振幅。中心路径在所有正水深都存在，包括三阶耦合消失的临界水深。

定理同时控制傅里叶系数和周期特征函数的解析性。结论限于构造出的路径族。临界水深处增长项的阶数由 P3 给出。

相关结果  [P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) · [A1 特征对何时随振幅解析变化？](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[b4609d53](https://github.com/DZHResearch/HPTBW-formalization/commit/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 12](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)。引用形式化结果时，请注明分支和实际使用的提交。
