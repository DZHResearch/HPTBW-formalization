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

## 退化谱岛与临界水深

- [三阶临界点](HPTBW/QuinticLaw.lean) 上，整个局部谱岛的最大增长率和全宽恰为五阶。两条简单谱弧仅在端点相接。相同的公式给出四阶临界点的六阶全宽。
- [随振幅移动的零点](HPTBW/MovingZero.lean) 局部唯一。 $\alpha_{\rm zero}(e)=\alpha_3-b_5(\alpha_3)e^2/b_3'(\alpha_3)+O(e^4)$，且 $b_3'(\alpha_3)\ge0.03$。当 $e\ne0$ 足够小时，双核位于较浅一侧。
- [沿移动临界水深曲线](HPTBW/MovingNeutral.lean)，同一个局部谱窗内所有周期 Bloch 特征值的实部均为零。两条实解析频率分支穷尽局部谱点，恰在移动中心重合。
- [一般退化律](HPTBW/ExceptionalIsland.lean) 给出每个固定 $p\ge4$ 的所有例外水深上至少提高两阶。若下一项也消失，则至少再提高两阶。一般非零性仍待证明。

[证明、原文图 6 与 21 个区间的复算](docs/Degeneracy.md) · [核验记录](verification/audits/degeneracy/PROOF_AUDIT.md)

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 增长律与例外集 | [`HighOrder.lean`](HPTBW/HigherOrder/Growth/HighOrder.lean) |
| 局部谱岛 | [`ArcBridge.lean`](HPTBW/HigherOrder/Isola/ArcBridge.lean) |
| 六阶增长 | [`SixMain.lean`](HPTBW/Instability/SixthOrder/SixMain.lean) |
| 两项主定理 | [`ArcMain.lean`](HPTBW/ArcMain.lean) |

## Lean 4 形式化证明

[`general_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L44) · [`sixth_isola`](https://github.com/DZHResearch/HPTBW-formalization/blob/f07ae02443b2ad4ddb2c52bc6408532374db6a7f/HPTBW/ArcMain.lean#L58) · [数学说明](docs/P4.md)

```lean
import HPTBW

#check HPTBW.AllOp.general_isola
#check HPTBW.AllOp.sixth_isola
#check HPTBW.AllOp.fifth_isola
#check HPTBW.AllOp.sixth_measured
#check HPTBW.Depth.moving_zero
#check HPTBW.Depth.moving_neutral
#check HPTBW.AllOp.exceptional_isola
```

## 构建与核验

在 `p4` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/ArcReplay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[P3 临界水深下的五阶失稳](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) · [P5 碰撞波数的增长](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md)
