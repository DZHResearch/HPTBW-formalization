# HPT–BW 斯托克斯波的高频失稳与碰撞波数

[English](README.md) · [原论文](https://doi.org/10.3390/fluids6040136) · [中文全译标注版 PDF](docs/CDT-2021-annotated.zh-CN.pdf) · [P1 证明导读](docs/README.md) · [本地复现](#本地复现)

下载 PDF 后，点击首页的 A1–A3、P1–P5 跳到对应语句，点击页边编号返回索引。中文译本与英文原文逐页对应。编号和标注由项目添加，原文及译注采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。

下表对照 Creedon、Deconinck 与 Trichtchenko（2021）的原文和 Lean 4 定理。**P1 已证明，P3 已证伪，P4 已证明一般阶上界，并找到六阶例外。** P2、P5 分别是微扰结果和形式预期，A1–A3 是作者采用的解析性假设。

p 表示傅里叶模态编号差，ε 是第一余弦系数，α 是无量纲水深。点击原文出处查看论文页码，点击 Lean 状态查看对应的定理或已完成的步骤。P1 保留原文拼写 *wavenumer*。

<table>
<thead>
  <tr>
    <th valign="top">编号</th>
    <th valign="top">性质</th>
    <th valign="top" width="360">英文原文与出处</th>
    <th valign="top" width="230">简述</th>
    <th valign="top" width="132">Lean</th>
    <th valign="top">GitHub 上传</th>
  </tr>
</thead>
<tbody>
  <tr>
    <td valign="top"><strong>P1</strong></td>
    <td valign="top">猜想</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">第 10 页，式 (49) 后</a><br>“We conjecture that HPT–BW Stokes waves of any wavenumer experience a p = 2 high-frequency instability at O(ε²).”</td>
    <td valign="top">任意正波数下，p = 2 均有二阶高频失稳。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/Physical.lean#L38">已证明</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51379627833">核验通过</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">已上传</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P2</strong></td>
    <td valign="top">微扰结果</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10">第 10 页，图 3 下方</a><br>“For μ₂ ∈ (M<sub>2,−</sub>, M<sub>2,+</sub>), a quick calculation shows that (46) parameterizes an ellipse asymptotic to the numerically observed p = 2 high-frequency isola (Figure 4).”</td>
    <td valign="top">p = 2 的局部谱岛渐近于椭圆，已严格刻画端点和最大增长率。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/P2.lean#L63">已证明</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51377441908">核验通过</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">已上传</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p2">p2</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P3</strong></td>
    <td valign="top">猜想</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">第 12 页，式 (53) 后</a><br>“We conjecture that HPT–BW Stokes waves with α = 1.1862... do not have a p = 3 instability, even beyond O(ε³).”</td>
    <td valign="top">作者猜想临界水深下 p = 3 仍无失稳。已在该精确水深证明五阶失稳。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/P3Signed.lean#L121">已证伪</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180740">核验通过</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">已上传</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P4</strong></td>
    <td valign="top">猜想</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18">第 18 页，第 6 节第 2 段</a><br>“We conjecture that this method yields the first real-component correction of the isola at O(ε<sup>p</sup>), similar to the cases p = 2 and p = 3.”</td>
    <td valign="top">固定 p ≥ 4，除有限个水深外，谱岛宽度和最大增长率均为 p 阶。p = 4 有六阶例外。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcMain.lean#L44">已证上界与例外</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180564">核验状态</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/46165d8e564e2228c76db4ddffabf120197a6834">已上传并验签</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p4">p4</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>P5</strong></td>
    <td valign="top">形式预期</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=21">第 21 页，引理 A3 后第 2 点</a><br>“Formal arguments suggest quadratic growth in this limit.”</td>
    <td valign="top">固定正水深参数，碰撞波数的绝对值随模态差呈二次增长。已给出三项展开。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/HPTBW/P5.lean#L50">已证明</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376181770">核验通过</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/e58e418cdec483e4c283a7c42de47485666e890d">已上传并验签</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/p5">p5</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A1</strong></td>
    <td valign="top">解析性假设</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">第 7 页，式 (26) 前</a><br>“As &#124;ε&#124; increases, we assume the spectral data vary analytically [24] with ε:”</td>
    <td valign="top">p = 2 的归一化特征对满足解析性判据。固定 Floquet 指数或固定二阶系数时解析，穿越端点时可失效。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4/HPTBW/A1.lean#L110">已证明判据</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376180937">核验通过</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4">已上传并验签</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a1">a1</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A2</strong></td>
    <td valign="top">解析性假设</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=7">第 7 页，式 (30) 前</a><br>“To account for this dependence, we formally assume that the Floquet exponent depends analytically on ε as well:”</td>
    <td valign="top">p = 2 的解析 Floquet 路径覆盖整个局部不稳定区间、两端点和唯一最大增长点。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/d33e6a4bc82a0eeb18b834689628ccc367ae4352/HPTBW/A2.lean#L26">已证明</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376182992">核验状态</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/d33e6a4bc82a0eeb18b834689628ccc367ae4352">已上传并验签</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a2">a2</a></td>
  </tr>
  <tr>
    <td valign="top"><strong>A3</strong></td>
    <td valign="top">解析性假设</td>
    <td valign="top"><a href="https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12">第 12 页，第 5 节首段</a><br>“We assume these data and the Floquet exponent vary analytically with ε.”</td>
    <td valign="top">对每个正水深，p = 3 的两支归一化特征对沿构造的 Floquet 路径族在零振幅处解析。</td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/blob/9a2cc25c505276645d3af37c2709ccd2244f8f15/HPTBW/A3.lean#L105">已证明（路径族）</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/actions/runs/51376181024">核验状态</a></td>
    <td valign="top"><a href="https://github.com/DZHResearch/HPTBW-formalization/commit/9a2cc25c505276645d3af37c2709ccd2244f8f15">已上传并验签</a><br><a href="https://github.com/DZHResearch/HPTBW-formalization/tree/a3">a3</a></td>
  </tr>
</tbody>
</table>

## P4 与 P5 的证明范围

**P4**　[逐阶可解性](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcSolvability.lean#L81)把单个入射列的最高谐波投影与原算子的耦合系数对应起来。目标残差在 p 阶前为零。局部最大增长率对所有正水深均为 O(ε<sup>p</sup>)。在一个固定的例外水深，[四阶系数为零，谱岛宽度和最大增长率均为六阶](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/HPTBW/ArcMain.lean#L58)。该反例排除了所有水深的 p 阶系数都非零的加强解释。原文未给出完整的一般阶算法。

**P5**　固定 α > 0，当整数模态差的绝对值趋于无穷时，[碰撞波数](https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/docs/P5.md)满足下式。

```math
|k(p;\alpha)|=\frac{\tanh\alpha}{4}p^2+\frac{|p|}{2}+\frac{1}{4\tanh\alpha}+o(1).
```

## 分支与核验

- [main](https://github.com/DZHResearch/HPTBW-formalization/tree/main) 保存 P1 的发布版和本页索引。下方复现命令针对 P1。
- [p4](https://github.com/DZHResearch/HPTBW-formalization/tree/p4) 包含 [P1–P4 联合核验](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/research/checkpoints/09-unified.md)及[可解性与闭合谱弧](https://github.com/DZHResearch/HPTBW-formalization/blob/46165d8e564e2228c76db4ddffabf120197a6834/research/checkpoints/11-arcs.md)。后者核验 58 条声明，重放 216 个模块的 16,609 个常量，零跳过。
- [p5](https://github.com/DZHResearch/HPTBW-formalization/tree/p5) 从联合核验版本分出。[P5 核验](https://github.com/DZHResearch/HPTBW-formalization/blob/e58e418cdec483e4c283a7c42de47485666e890d/research/checkpoints/10-p5.md)覆盖 17 条声明，重放 13 个模块的 225 个常量，零跳过。

## A1–A3 核验

- **A1**　103 个项目模块，重放 1,899 个常量，零跳过。 [核验记录](https://github.com/DZHResearch/HPTBW-formalization/blob/b0883fbef2e31ce92cfcee8e6d06bce224a4fcf4/research/checkpoints/14-a1.md)
- **A2**　96 个项目模块，重放 1,721 个常量，零跳过。 [核验记录](https://github.com/DZHResearch/HPTBW-formalization/blob/d33e6a4bc82a0eeb18b834689628ccc367ae4352/research/checkpoints/12-a2.md)
- **A3**　127 个项目模块，重放 7,728 个常量，零跳过。 [核验记录](https://github.com/DZHResearch/HPTBW-formalization/blob/9a2cc25c505276645d3af37c2709ccd2244f8f15/research/checkpoints/13-a3.md)

## P1 的证明与复现

对任意正波数和正水深，下述右行小振幅斯托克斯波都存在随时间指数增长的扰动。**增长率的首项与波振幅的平方成正比。** 本仓库用 Lean 4 证明了这一结论。

### P1 的原始问题

在零振幅处，两个编号相差 $`p=2`$ 的傅里叶模态对应同一个非零纯虚特征值。振幅离开零时，这次碰撞是否对每个正波数都会产生失稳？

Creedon、Deconinck 和 Trichtchenko 在[原论文第 4 节式（49）之后](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10)给出了耦合系数符号的数值证据，并提出了这一猜想。

### P1 主定理

固定波数 $`\kappa>0`$ 和水深 $`h_0>0`$，令 $`\alpha=\kappa h_0`$。[周期函数空间主定理](Physical.lean#L38)证明，两个积分常数均为零的光滑、实值、偶对称右行波分支存在。对**每一条**满足这些条件的小振幅分支，只要振幅充分小且非零，无论正负，均发生失稳。振幅阈值可以依赖分支和 $`\alpha`$。

在同一布洛赫参数 $`\mu=\mu_0+\nu\varepsilon^2`$ 下，[两条解析谱支](Physical.lean#L70)满足

```math
\mathrm{Re}\,\lambda_\pm(\varepsilon)
= \pm C(\alpha)\varepsilon^2 + O_\alpha(\varepsilon^4),
\qquad C(\alpha)>0.
```

正号对应增长模态，负号对应衰减模态。振幅趋于零时，两条谱支趋于同一个非零纯虚特征值。这也解释了这里的“高频”与原点附近失稳的区别。

时间采用原论文式（8）的无量纲尺度。定理讨论式（19）至（20）的线性布洛赫谱问题，范围不含完整失稳曲线、实线上的全局谱分解或非线性失稳。

### 证明思路

1. **转到傅里叶空间。** 将[行波方程](Physical.lean#L15)和[布洛赫特征值问题](HPTBW/PhysicalPDE.lean)写成等价的系数方程。
2. **分离两个共振模态。** 在补空间上求逆，[精确消去其他模态](HPTBW/Schur.lean)。所得二维系统保留了全部整数模态的贡献。
3. **确定增长率的符号。** 证明[两个耦合项始终异号](HPTBW/Harmonic.lean#L146)，得到严格为正的增长系数，再[重建周期特征函数和增长扰动](Physical.lean#L38)。

可依次阅读[数学证明](docs/Proof.md)、[论文与 Lean 逐项对照](docs/Alignment.md)和[证明结构索引](docs/README.md)。

### P1 机器核验

| 检查项 | 记录结果 |
| --- | --- |
| [项目构建](verification/evidence/build.txt) | Lean 与 Mathlib 均为 v4.36.0 |
| [公理审计](verification/evidence/audit.txt) | 87 项声明仅使用 `propext`、`Classical.choice` 和 `Quot.sound` |
| [项目内核回放](verification/audits/six-steps/evidence/replay.txt) | 74 个模块，1,427 个常量，跳过 0 个 |

回放使用预编译的 Mathlib 等外部依赖。详见[核验方法](verification/README.md)和[六步核验报告](verification/audits/six-steps/PROOF_AUDIT.md)。

### 本地复现

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

只构建主定理及其依赖时，第二条命令可改为 `lake build Physical`。另见[傅里叶空间定理](Conjecture.lean)、[研究历史](research/README.md)和[冻结版本说明](FREEZE.md)。

## 引用

引用[本仓库](https://github.com/DZHResearch/HPTBW-formalization)时，请注明实际核验的提交或版本标签。原猜想出自以下论文。

Ryan Creedon, Bernard Deconinck and Olga Trichtchenko (2021). [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://doi.org/10.3390/fluids6040136). *Fluids* **6**(4), 136.
