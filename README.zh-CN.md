# P5 · 碰撞波数的三项渐近展开

[全部命题](https://github.com/DZHResearch/HPTBW-formalization/blob/main/README.zh-CN.md) · [English](README.md) · [源码导读](HPTBW/README.md)

[![P5 Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=p5)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Ap5)

## 论文原文

> “In fact, the sequence {k(p; α)} must grow at least linearly as |p| → ∞. Formal arguments suggest quadratic growth in this limit.”

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [**附录 B，第 21 页，引理 A3 后的第 2 条推论**](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21)

## 主要结论

固定 α > 0，碰撞波数的绝对值随模态差的绝对值二次增长，首项系数为 tanh(α)/4。

令 q 为整数模态差 p 的绝对值。当 q → ∞ 时，碰撞波数的绝对值满足以下展开。

**∣k(p, α)∣ = (tanh α / 4) q² + q / 2 + 1 / (4 tanh α) + o(1).**

## 证明路线

| 数学步骤 | Lean 源码 |
| --- | --- |
| 带符号的碰撞方程 | [`P5Collision.lean`](HPTBW/Asymptotics/P5Collision.lean) |
| 余项估计 | [`P5Expansion.lean`](HPTBW/Asymptotics/P5Expansion.lean) |
| 双侧整数极限 | [`P5.lean`](HPTBW/P5.lean) |

## Lean 4 形式化证明

[`p5`](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/HPTBW/P5.lean#L50) · [数学说明](https://github.com/DZHResearch/HPTBW-formalization/blob/670a6dcb2c9906605c3c2bcd13bd38d490690f0e/docs/P5.md)

```lean
import HPTBW

#check HPTBW.P5.p5
```

## 构建与核验

在 `p5` 分支的仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
```

[定理级公理审计](verification/TheoremAudit.lean) · [内核重放](verification/P5Replay.lean) · [Comparator 配置](verification/comparator.json) · [核验工作流](.github/workflows/lean.yml)

相关命题　[P4 一般阶与六阶例外](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md)
