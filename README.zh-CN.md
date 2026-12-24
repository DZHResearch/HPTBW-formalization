# P3 · 临界水深下的五阶失稳

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![P3 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap3)

## 论文原文

> “We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 5 节，第 12 页，式 (53) 后讨论图 6 的段落**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

## 主要结论

在 p = 3 的三阶耦合恰好消失的水深，仍有五阶增长。这给出了原论文第 5 节无失稳猜想的反例。

固定临界根 α∗ ∈ (1.1862011336998, 1.1862011337000)，再令振幅趋于零。沿适当的 Floquet 路径，增长率与 ∣ε∣⁵ 的比值趋于严格正的常数。

直接代入 1.1862 会留下非零的三阶项。Lean 证明精确根处的反例。将该根与原论文图 6 对应起来，还用到了证明说明中的外部区间计算。

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 临界参数证书 | [`P3Certificate.lean`](HPTBW/Certificates/Cubic/P3Certificate.lean) |
| 五阶失稳 | [`FiveMain.lean`](HPTBW/Instability/Quintic/FiveMain.lean) |
| 原论文系数与反例 | [`P3Correspondence.lean`](HPTBW/P3Correspondence.lean) |

## Lean 4 形式化证明

[`counterexample`](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/HPTBW/P3Correspondence.lean#L106) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/0656f903e8fa8d4c4fc4e40b146f3a748cf0ea9e/docs/P3Correspondence.md)

[原论文系数的符号核对](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P3Signed.md)

```lean
import HPTBW

#check HPTBW.CDT.critical_zero
#check HPTBW.CDT.counterexample
```

## 构建与核验

在 `p3` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/CorrespondenceReplay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[A3 三阶碰撞的谱支](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md) · [P4 一般阶与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)
