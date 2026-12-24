# HPT–BW 任意波数猜想的六步核验

核验对象为本地 [HPTBW-Physical](../../../README.md) 发布版。按 [Creedon 等第 3 节的谱判据](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=5)，该版本的 [Physical.any_wavenumber](../../../HPTBW/Physical.lean#L46) 覆盖[第 4 节式 (49) 后的存在性猜想](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)。原文与定义的对应是阅读判断，Lean 验证从下列定义开始的数学推理。

## 命题与范围

任取正波数 $`\kappa`$ 与正水深 $`h_0`$，设 $`\alpha=\kappa h_0`$。行波采用[原文式 (8)–(13) 和 Remark 1](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=4) 的零积分常数、光滑实偶周期剖面与基频振幅归一化，取正相速度极限。剖面一致趋零。Lean 先证明分支存在，再给出对每条这样的分支都适用的谱曲线。对固定参数和分支，所有充分小的正负非零振幅都满足

```math
\mu=\mu_0+\nu\varepsilon^2,\qquad
\Lambda\to\lambda_0\ne0,\qquad
\frac{\mathrm{Re}\,\Lambda}{\varepsilon^2}\to C>0,\qquad
\mathrm{Re}\,\Lambda\geq \tfrac12 C\varepsilon^2.
```

允许小振幅阈值依赖参数和分支。碰撞的两整数模态之差等于 2。每个背景波数只需找到一个合适的 Floquet 参数，证明无需覆盖所有扰动波数。

## 从主定理反查

| 图中环节 | 核验结果与证据 |
|---|---|
| 原论文物理空间方程 | [Equation8 与 Stokes](../../../HPTBW/PhysicalSpace/EquationEight.lean#L30) 写出无量纲式 (8) 的定常微分方程、两通量均值和分支条件。[Tangent](../../../HPTBW/PhysicalSpace/PhysicalPDE.lean#L45) 对 Bloch 方向的通量求导。式 (1)、(7) 到 (8) 的换元未形式化。 |
| Fourier 等价 | [branch_equivalence](../../../HPTBW/Physical.lean#L23) 给出零附近的分支双向对应。[action_iff 和 matrix_iff](../../../HPTBW/PhysicalSpace/Operator.lean#L69) 先对整个弱导数定义域证明算子作用等价，再处理特征方程。[spectrum_iff](../../../HPTBW/PhysicalSpace/PhysicalPDE.lean#L106) 处理通量线性化。|
| 无限维 Fourier 算子 | [Model](../../../HPTBW/Foundations/Model.lean#L14) 的向量在全体整数上定义，卷积为无穷和，两分量满足完整 $`H^1`$ 加权平方可和条件。[向量重建](../../../HPTBW/PhysicalSpace/PhysicalEigen.lean#L50) 保留非零性。|
| 严格谱约化 | [补空间可逆性](../../../HPTBW/Reduction/BaseInverse.lean#L139)、[实际约化矩阵](../../../HPTBW/Instability/Quadratic/Main.lean#L19)、[残差与重建](../../../HPTBW/Reduction/Realize.lean#L52) 和 [回代](../../../HPTBW/Instability/Quadratic/Transfer.lean#L46) 保证约化所得解满足原无限维特征方程。这里只需构造增长特征对，无需证明约化覆盖全谱。|
| 全参数代数正性 | [resonance](../../../HPTBW/Foundations/Resonance.lean#L117) 确立参数范围，[numerator_pos](../../../HPTBW/Instability/Quadratic/Sign.lean#L42) 给出严格代数不等式。[physical_signs](../../../HPTBW/Stokes/Harmonic.lean#L146) 证明实际耦合项异号，[growth_eq](../../../HPTBW/Instability/Quadratic/Growth.lean#L12) 得到正增长系数。未逐式核对作者补充文件中带符号的 $`\mathcal S_2`$。|
| 二阶高频谱不稳定性 | [Fourier 推论](../../../HPTBW/Instability/Quadratic/Conjecture.lean#L12) 与[周期函数主定理](../../../HPTBW/Physical.lean#L46) 给出非零碰撞、远离原点的下界、二阶正极限和真实特征对。[Eigen.evolves](../../../HPTBW/PhysicalSpace/Evolution.lean#L60) 证明线性 Bloch 解的范数按指数增长。|

## 反例排查与边界

- 空分支、零向量和原点调制失稳分别被分支存在性、非零特征向量及 $`|\Lambda|>|\lambda_0|/2`$ 排除。振幅不为零时第一 Fourier 系数也不为零。
- [local_unique](../../../HPTBW/Stokes/Uniqueness.lean#L194) 与 [explicit_growth](../../../HPTBW/Instability/Quadratic/Growth.lean#L43) 将构造所得结果推广到所有题设分支。只用主定理即可得实部二阶正极限，复二阶商的极限另见 explicit_growth。
- 要主张有量纲实线算子上的完整谱分解，仍需形式化尺度变换和全实线 Floquet 理论。闭合谱岛、全谱最大增长率、任意积分常数和非线性失稳也超出本命题。
- 早期私有工作树 HPTBW-formalization 中缺少两个同名推论。周期函数发布版使用 `import Physical`，同时可见 `HPTBW.Paper.any_wavenumber` 和 `HPTBW.Physical.any_wavenumber`。

## 本次机器核验

1. 发布清单中的 90 个文件通过 SHA-256 校验，与 ZIP 内文件一致。两个本地构建目录中 80 个源码、配置与检查文件均与发布版相同。使用已有编译对象，本轮未清空缓存重编。
2. [公理审计](evidence/audit.txt) 复跑两次，87 项声明均通过，输出与发布记录逐字节相同。两个主声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。剔除注释后，项目 74 个模块的源码扫描未检出占位证明、自定义公理或原生判定捷径。
3. [依赖追踪](evidence/Index.md) 复跑两次。全项目 74 个模块，导入 Physical 时连同自身涉及 72 个模块，主定理类型和证明项实际可达 64 个模块、962 个常量。[7 条回边](evidence/cycles.txt) 都是结构与自身构造器的关联。另见[统计](evidence/summary.txt)和[直接依赖](evidence/dependencies.tsv)。
4. Windows 批量 leanchecker 调用未成功，其中一次返回 0xC0000005。替代检查使用 Lean 4.36.0 的 [Kernel.Environment.replay 脚本](evidence/Replay.lean)，读取全部 74 个项目模块的编译对象，仅预载项目外依赖，将 1,427 个不同常量提交给重放器，跳过 0 个。两条主声明均在重放后查到，[正常退出](evidence/replay.txt)。本次沿用 Lean 内核及已编译的外部库，未从空环境重放 Mathlib。另一次同系列模型的只读复核集中检查了原文语义、定义域和量词。

在已构建的仓库根目录中，可按下列方式复现。依赖缓存另有路径时，给 lake 添加相应的 --packages 参数。

```powershell
$env:LEAN_NUM_THREADS = '1'
lake env python verification/check_axioms.py
lake env lean verification/audits/six-steps/evidence/Trace.lean
lake env lean -s65536 --run verification/audits/six-steps/evidence/Replay.lean
```
