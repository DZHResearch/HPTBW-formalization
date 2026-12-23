# HPT–BW 斯托克斯波的高频失稳

[English](README.md) · [原论文对照](docs/PaperAlignment.zh-CN.md) · [中文标注版 PDF](docs/CDT-2021-annotated.zh-CN.pdf)

两个特征值在虚轴上相遇后，波幅从零略微增大，扰动就会增长吗？对模态差 **p = 2**，每个正水深的答案都是肯定的。对 **p = 3**，即使三阶耦合恰好消失，临界水深处仍有**五阶增长**。

本项目用 Lean 4 研究 [Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) 中的双向色散波模型。p 是傅里叶模态编号差，ε 是第一余弦系数，α 是无量纲水深。

![谱岛与幂函数示意图](docs/isola.zh-CN.svg)

*示意图。左图为 P2 的极限椭圆，右图用单位系数的幂函数比较 P1、P3 和 P4 例外情形的增长阶数。曲线不代表实测增长率。*

## 主要结果

P1 和 P2 研究同一次碰撞。P1 链接到主分支导读，其余编号链接到对应分支。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| [P1](docs/README.md) | 对每个 α > 0，模态差 p = 2 的碰撞都会产生增长模态。增长率的首项为 C(α)ε²，其中 C(α) > 0。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/Physical.lean#L38) |
| [P2](https://github.com/DZHResearch/HPTBW-formalization/blob/p2/README.zh-CN.md) | 改变 Floquet 指数 μ，增长支和衰减支在两个端点相接，围成一条闭曲线。按 ε² 缩放后，曲线趋于椭圆。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/d3d1a7a8d0475ba1ab8ce215e9f13eafabfbadea/HPTBW/P2.lean#L63) |
| [P3](https://github.com/DZHResearch/HPTBW-formalization/blob/p3/README.zh-CN.md) | 在 p = 3 的三阶耦合恰好消失的水深，仍有五阶增长。这给出了原论文第 5 节无失稳猜想的反例。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/fe3dc29270bea95fca55ab9b713453368b22a90a/HPTBW/P3Correspondence.lean#L106) |
| [P4](https://github.com/DZHResearch/HPTBW-formalization/blob/p4/README.zh-CN.md) | 固定整数 p ≥ 4，除有限个水深外，局部谱岛宽度与最大增长率均为 p 阶。在一个 p = 4 的例外水深，两者都是六阶。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/f6b9bb34eba3d6beb09db79ffe1a0164d2f5376c/HPTBW/ArcMain.lean#L44) |
| [P5](https://github.com/DZHResearch/HPTBW-formalization/blob/p5/README.zh-CN.md) | 固定 α > 0，碰撞波数的绝对值随模态差的绝对值二次增长，首项系数为 tanh(α)/4。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/8c8b77bb84e4d496db2e39db2b42057c4ba34c3b/HPTBW/P5.lean#L50) |

## 解析性假设

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| [A1](https://github.com/DZHResearch/HPTBW-formalization/blob/a1/README.zh-CN.md) | 对 p = 2，固定 Floquet 指数或沿谱岛内部的解析路径，可以解析地选取归一化特征对。穿越端点时解析性可能失效。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b91164930d7b0740e1737558311fcdc68c8efeb8/HPTBW/A1.lean#L110) |
| [A2](https://github.com/DZHResearch/HPTBW-formalization/blob/a2/README.zh-CN.md) | 对 p = 2，一族解析的 Floquet 路径覆盖整个局部失稳区间，并追踪两个端点和唯一的最大增长点。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/HPTBW/A2.lean#L26) |
| [A3](https://github.com/DZHResearch/HPTBW-formalization/blob/a3/README.zh-CN.md) | 对每个正水深，沿构造的 p = 3 Floquet 路径族，两支归一化特征对均可在零振幅处解析延拓。 | [Lean](https://github.com/DZHResearch/HPTBW-formalization/blob/b4609d53a4a18d1dd52b52b26102545d2ea5ce5b/HPTBW/A3.lean#L105) |

研究对象为方程 (8) 中两积分常数为零的右行、实偶小振幅斯托克斯波。这里的失稳指线性化 Bloch 谱出现正实部特征值。

[P1 核验记录](verification/README.md)

[ae1b7be0](https://github.com/DZHResearch/HPTBW-formalization/commit/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec) · [GitHub Actions](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Amain) · [Comparator](https://github.com/DZHResearch/HPTBW-formalization/blob/ae1b7be044185b403acd6c4724f3cbb2fe78c2ec/comparator.json)

## 原文与引用

[Creedon, Deconinck & Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) · [p. 10](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)。引用形式化结果时，请注明分支和实际使用的提交。

原文及项目标注、译文按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 提供。下载 PDF 后可点击首页编号跳转。
