# P4 · 一般模态差的增长阶数与六阶例外

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![P4 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p4)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap4)

## 论文原文

> “We restrict to p = 2 and p = 3 in this work, but our method can provide asymptotic expressions for p > 3 isolas. We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**第 6 节，第 18 页，以 “We restrict” 开头的段落**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18)

## 主要结论

固定整数 p ≥ 4，除有限个水深外，局部谱岛宽度与最大增长率均为 p 阶。在一个 p = 4 的例外水深，两者都是六阶。

所有正水深都满足 p 阶上界。例外集合随 p 而定。集合之外，首项系数非零，因而能确定首个非零项的阶数。

六阶例外与 O(εᵖ) 上界相容。它排除了“所有水深的 p 阶系数都非零”这一更强的解释。

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 增长律与例外集 | [`HighOrder.lean`](HPTBW/HigherOrder/Growth/HighOrder.lean) |
| 局部谱岛 | [`ArcBridge.lean`](HPTBW/HigherOrder/Isola/ArcBridge.lean) |
| 六阶增长 | [`SixMain.lean`](HPTBW/Instability/SixthOrder/SixMain.lean) |
| 两项主定理 | [`ArcMain.lean`](HPTBW/ArcMain.lean) |

## Lean 4 形式化证明

[`general_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [`sixth_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/docs/P4.md)

```lean
import HPTBW

#check HPTBW.AllOp.general_isola
#check HPTBW.AllOp.sixth_isola
```

## 构建与核验

在 `p4` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/ArcReplay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) · [P5 碰撞波数的增长](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md)
