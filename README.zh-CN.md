# HPT–BW 斯托克斯波的二阶高频失稳

[![Lean verification](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml/badge.svg?branch=a3)](https://github.com/DZHResearch/HPTBW-formalization/actions/workflows/lean.yml?query=branch%3Aa3)

**A3 · 三阶碰撞处的谱数据解析性。** 任意正水深下，沿一族通过碰撞点的解析 Floquet 路径，可以同时解析延拓两支特征值与归一化特征函数。[Lean 主定理](HPTBW/A3.lean#L105) · [证明及范围](docs/A3.md) · [核验记录](research/checkpoints/13-a3.md)

[English](README.md) · [主定理](Physical.lean#L38) · [数学证明](docs/Proof.md) · [本地复现](#本地复现) · [核验记录](verification/README.md)

对任意正波数和正水深，下述右行小振幅斯托克斯波都存在随时间指数增长的扰动。**增长率的首项与波振幅的平方成正比。** 本仓库用 Lean 4 证明了这一结论。

本分支还包含 [P3 临界根与五阶失稳](docs/P3Signed.md)、[一般阶谱岛增长与六阶例外](docs/P4.md)和[统一核验](research/checkpoints/09-unified.md)。

## 原论文提出了什么问题？

在零振幅处，两个编号相差 $`p=2`$ 的傅里叶模态对应同一个非零纯虚特征值。振幅离开零时，这次碰撞是否对每个正波数都会产生失稳？

Creedon、Deconinck 和 Trichtchenko 在[原论文第 4 节式（49）之后](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)给出了耦合系数符号的数值证据，并提出了这一猜想。

## 主定理

固定波数 $`\kappa>0`$ 和水深 $`h_0>0`$，令 $`\alpha=\kappa h_0`$。[周期函数空间主定理](Physical.lean#L38)证明，两个积分常数均为零的光滑、实值、偶对称右行波分支存在。对**每一条**满足这些条件的小振幅分支，只要振幅充分小且非零，无论正负，均发生失稳。振幅阈值可以依赖分支和 $`\alpha`$。

在同一布洛赫参数 $`\mu=\mu_0+\nu\varepsilon^2`$ 下，[两条解析谱支](Physical.lean#L70)满足

```math
\mathrm{Re}\,\lambda_\pm(\varepsilon)
= \pm C(\alpha)\varepsilon^2 + O_\alpha(\varepsilon^4),
\qquad C(\alpha)>0.
```

正号对应增长模态，负号对应衰减模态。振幅趋于零时，两条谱支趋于同一个非零纯虚特征值。这也解释了这里的“高频”与原点附近失稳的区别。

时间采用原论文式（8）的无量纲尺度。P1 讨论式（19）至（20）的线性布洛赫谱问题。实线上的全局谱分解和非线性失稳另属其他问题。

## P2 · 局部高频谱孤岛

[独立定理 P2](HPTBW/P2.lean) 让布洛赫参数在二阶尺度上变化，给出碰撞附近固定谱窗内全部周期特征值的二次方程。两条谱弧仅在两个端点相交。失稳区间宽度和岛上最大增长率均与振幅平方同阶。缩放后的曲线趋于一个非退化椭圆。见[参数定义、证明和适用范围](docs/P2.md)。P1 的原始证明保持不变。

## 证明思路

1. **转到傅里叶空间。** 将[行波方程](Physical.lean#L15)和[布洛赫特征值问题](HPTBW/PhysicalPDE.lean)写成等价的系数方程。
2. **分离两个共振模态。** 在补空间上求逆，[精确消去其他模态](HPTBW/Schur.lean)。所得二维系统保留了全部整数模态的贡献。
3. **确定增长率的符号。** 证明[两个耦合项始终异号](HPTBW/Harmonic.lean#L146)，得到严格为正的增长系数，再[重建周期特征函数和增长扰动](Physical.lean#L38)。

可依次阅读[数学证明](docs/Proof.md)、[论文与 Lean 逐项对照](docs/Alignment.md)和[证明结构索引](docs/README.md)。

## 机器核验

P2 的构建、公理和回放范围见[谱孤岛核验记录](research/checkpoints/05-isola.md)。下表保留 P1 发布版记录。

| 检查项 | 记录结果 |
| --- | --- |
| [项目构建](verification/evidence/build.txt) | Lean 与 Mathlib 均为 v4.36.0 |
| [公理审计](verification/evidence/audit.txt) | 87 项声明仅使用 `propext`、`Classical.choice` 和 `Quot.sound` |
| [项目内核回放](verification/audits/six-steps/evidence/replay.txt) | 74 个模块，1,427 个常量，跳过 0 个 |

回放使用预编译的 Mathlib 等外部依赖。详见[核验方法](verification/README.md)和[六步核验报告](verification/audits/six-steps/PROOF_AUDIT.md)。

## 本地复现

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
lake env lean verification/P2Audit.lean
```

只构建主定理及其依赖时，第二条命令可改为 `lake build Physical`。另见[傅里叶空间定理](Conjecture.lean)、[研究历史](research/README.md)和[冻结版本说明](FREEZE.md)。

## 引用

引用[本仓库](https://github.com/daizhouhao/HPTBW-formalization)时，请注明实际核验的提交或版本标签。原猜想出自以下论文。

Ryan Creedon, Bernard Deconinck and Olga Trichtchenko (2021). [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136). *Fluids* **6**(4), 136.
