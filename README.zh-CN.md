# A1 · 特征对何时随振幅解析变化？

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![A1 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a1)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa1)

## 论文原文

> “As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 4.1 节，第 7 页，式 (26) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## 主要结论

对 p = 2，固定 Floquet 指数或沿谱岛内部的解析路径，可以解析地选取归一化特征对。穿越端点时解析性可能失效。

考虑 μ = μ₀ + ε²t(ε)，其中 t 在零点实解析。判别式在零点附近恒非负或恒非正时，可以解析地选取归一化特征对。

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 局部图表示 | [`A1Graph.lean`](HPTBW/Analyticity/Eigenpairs/A1Graph.lean) |
| 解析性判据 | [`A1Criterion.lean`](HPTBW/Analyticity/Eigenpairs/A1Criterion.lean) |
| 端点路径 | [`A1Paths.lean`](HPTBW/Analyticity/Eigenpairs/A1Paths.lean) |
| 特征对的选取 | [`A1.lean`](HPTBW/A1.lean) |

## Lean 4 形式化证明

[`a1`](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/HPTBW/A1.lean#L110) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/7baf22b59ba0b5ed845b7cee3c7b38695fc309ae/docs/A1.md)

```lean
import HPTBW

#check HPTBW.Physical.a1
```

## 构建与核验

在 `a1` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/A1Replay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[A2 Floquet 指数](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md)
