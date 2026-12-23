# P3 · 临界水深下的五阶失稳

[English](README.md) · [全部结果](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) · [证明说明](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/docs/P3Correspondence.md)

在 p = 3 的三阶耦合恰好消失的水深，仍有五阶增长。这给出了原论文第 5 节无失稳猜想的反例。

## 定理与适用条件

固定临界根 α∗ ∈ (1.1862011336998, 1.1862011337000)，再令振幅趋于零。沿适当的 Floquet 路径，增长率与 ∣ε∣⁵ 的比值趋于严格正的常数。

直接代入 1.1862 会留下非零的三阶项。Lean 证明精确根处的反例。将该根与原论文图 6 对应起来，还用到了证明说明中的外部区间计算。

[五阶系数推导](docs/P3.md) · [符号约定的进一步核对（p4）](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/docs/P3Signed.md)

相关结果  [A3 三阶碰撞附近的解析谱支](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md) · [P4 一般模态差的增长阶数与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[fe3dc292](https://github.com/DZHResearch/HPTBW-formalization/commit/fe3dc29270bea95fca55ab9b713453368b22a90a) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 12](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)。引用形式化结果时，请注明分支和实际使用的提交。
