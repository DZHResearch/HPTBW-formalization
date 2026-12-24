# A3 · 三阶碰撞附近的解析谱支

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![A3 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3)

## 论文原文

> “Then, the spectral data (25) give rise to the p = 3 high-frequency instability. We assume these data and the Floquet exponent vary analytically with ε.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 5 节，第 12 页，首段，涉及式 (25)**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12)

## 主要结论

对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。

固定一个允许的内部参数，两条谱支都延伸到正负振幅。中心路径在所有正水深都存在，包括三阶耦合消失的临界水深。

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 尺度变换 | [`A3Scale.lean`](HPTBW/Analyticity/ThirdCollision/A3Scale.lean) |
| 解析根 | [`A3Roots.lean`](HPTBW/Analyticity/ThirdCollision/A3Roots.lean) |
| 谱支构造 | [`A3Branch.lean`](HPTBW/Analyticity/ThirdCollision/A3Branch.lean) |
| 路径族上的解析性 | [`A3.lean`](HPTBW/A3.lean) |

## Lean 4 形式化证明

[`a3`](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/HPTBW/A3.lean#L105) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/e73bf63f07249a202faa8e201c8c12ca0887346c/docs/A3.md)

```lean
import HPTBW

#check HPTBW.A3.a3
```

## 构建与核验

在 `a3` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/A3Replay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md)
