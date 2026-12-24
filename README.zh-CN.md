# A2 · 沿解析路径追踪整个失稳区间

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![A2 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a2)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa2)

## 论文原文

> “To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 4.1 节，第 7 页，式 (30) 前**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7)

## 主要结论

对 p = 2，一族解析的 Floquet 路径覆盖整个局部失稳区间，并追踪两个端点和唯一的最大增长点。

在 μ = μ₀ + ε²t 的尺度上，可以把左右端点和最大增长点写成振幅的解析函数。固定一个足够小的非零振幅后，改变路径参数就能遍历区间。

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 命题定义 | [`A2Statement.lean`](HPTBW/Analyticity/Floquet/A2Statement.lean) |
| 区间几何 | [`A2Geometry.lean`](HPTBW/Analyticity/Floquet/A2Geometry.lean) |
| 解析路径 | [`A2Paths.lean`](HPTBW/Analyticity/Floquet/A2Paths.lean) |
| 覆盖定理 | [`A2.lean`](HPTBW/A2.lean) |

## Lean 4 形式化证明

[`a2`](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/HPTBW/A2.lean#L26) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/dcee0818945c1d31e7d7fdf57b206b209c180ea9/docs/A2.md)

```lean
import HPTBW

#check HPTBW.Physical.a2
```

## 构建与核验

在 `a2` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/A2Replay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[P2 局部谱岛的形状](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md) · [A1 归一化特征对](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md)
