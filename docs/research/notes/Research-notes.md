# HPT–BW 二阶共振研究记录

[在线阅读](https://dzhresearch.github.io/HPTBW-formalization/docs/research/archive/proof/Proof.html) · [证明源稿](../archive/proof/Proof.md) · [约化符号定理](../../../HPTBW/Instability/Quadratic/Sign.lean) · [Lean 输出](../logs/original/Lean.log) · [精确代数检查](../../../verification/verify.py)

## 研究范围与证据

本目录的 P1 指 HPT–BW 系统的二阶高频谱不稳定性。根目录下已有的 P1 文件夹研究静力 Euler 方程，与这里相互独立。

| 任务 | 根据与处理 | 核查范围 |
| --- | --- | --- |
| 固定振幅、单位与速度分支 | 主文献式 (8)–(13)、(19)–(20)，两积分常数为零。以第二个变量除以正向线性波速，时间增长率保留原单位。 | 证明稿第 1、2 节自行构造行波，复 Fourier 二次系数为余弦系数的一半。 |
| P1-A | 主文献式 (25)、(29)、(35)、(41)–(49)。从算子重新求两个非对角元，结合双曲正切加法式及多项式恒等式。 | 第 4、5 节为本次推导。符号运算核对投影，Lean 核查有序域符号定理。 |
| P1-B | 主文献式 (26) 给出展开假设。这里在固定定义域上构造补空间逆和精确二维方程。 | 第 1、3 节独立检查模态数、解析性、余项、单根与特征函数回代。 |
| P1-C | 选取主文献式 (49) 对应漂移。 | 第 6 节按每个固定正参数得到双侧小振幅结论，不主张全局最大增长率或不同水深一致的阈值。 |

**证据层次**　完整结论为可供同行复核的数学证明稿。Lean 定理 HPTBW.sign 量化任意线性有序域上的正 x、u、g 及不等式 u² < x < 2−4u+u²。它验证从显式有理式到乘积严格负的结论。双曲函数、行波存在、谱约化和原文定义对应关系在证明稿中论证。未进行全链条形式化或学术优先权认定。

## 文献与获取

检索采用网页和 arXiv 全文索引，关键词组合包括 HPT–BW、Boussinesq–Whitham、full-dispersion shallow water、high-frequency instability、isola、p=2 与 Stokes waves。沿原文参考文献核对模型来源和高频碰撞工作，并搜索后续谱岛研究。下列 10 项按本题相关性排列，均已确认在线全文可读（full_text_verified），提供全文地址和 DOI，未在目录复制论文。第 1 项重点核对原文公式，其余按相关内容查阅，未把其他模型的结果当作本题的证明。该检索不能确立首创性。

| 序 | 作者与全文 | DOI | 用途 |
| --- | --- | --- | --- |
| 1 | Creedon, Deconinck & Trichtchenko (2021) · [High-Frequency Instabilities of a Boussinesq–Whitham System: A Perturbative Approach](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf) | [10.3390/fluids6040136](https://doi.org/10.3390/fluids6040136) | 核心原文，第 4 节与附录 A、B |
| 2 | Hur & Pandey · [Modulational instability in a full-dispersion shallow water model](https://arxiv.org/pdf/1608.04685) | [10.1111/sapm.12231](https://doi.org/10.1111/sapm.12231) | 模型及小振幅行波 |
| 3 | Deconinck & Trichtchenko · [High-frequency instabilities of small-amplitude solutions of Hamiltonian PDEs](https://arxiv.org/pdf/1505.03688) | [10.3934/dcds.2017055](https://doi.org/10.3934/dcds.2017055) | 碰撞和必要条件 |
| 4 | Claassen & Johnson · [Numerical Bifurcation and Spectral Stability of Wavetrains in Bidirectional Whitham Models](https://arxiv.org/pdf/1710.09950) | [10.1111/sapm.12221](https://doi.org/10.1111/sapm.12221) | 双向模型数值对照 |
| 5 | Creedon, Deconinck & Trichtchenko · [High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach](https://arxiv.org/pdf/2101.06601) | [10.1137/21M1393376](https://doi.org/10.1137/21M1393376) | 另一模型的摄动展开 |
| 6 | Creedon, Deconinck & Trichtchenko · [High-Frequency Instabilities of Stokes Waves](https://arxiv.org/pdf/2107.11489) | [10.1017/jfm.2021.1119](https://doi.org/10.1017/jfm.2021.1119) | 完整水波方程的对照 |
| 7 | Hur & Yang · [Unstable Stokes waves](https://arxiv.org/pdf/2010.10766) | [10.1007/s00205-023-01889-2](https://doi.org/10.1007/s00205-023-01889-2) | 完整水波谱不稳定性 |
| 8 | Berti, Maspero & Ventura · [First isola of modulational instability of Stokes waves in deep water](https://arxiv.org/pdf/2401.14689) | [10.4171/EMSS/91](https://doi.org/10.4171/EMSS/91) | 无限深水波的首个不稳定谱岛 |
| 9 | Berti, Corsi, Maspero & Ventura · [Infinitely many isolas of modulational instability for Stokes waves](https://arxiv.org/pdf/2405.05854) | [10.48550/arXiv.2405.05854](https://doi.org/10.48550/arXiv.2405.05854) | 有限水深水波，列预印本 DOI |
| 10 | Hur & Tao · [Wave breaking in a shallow water model](https://arxiv.org/pdf/1608.04681) | [10.1137/15M1053281](https://doi.org/10.1137/15M1053281) | 相关模型的波破碎，与谱问题区分 |

作者配套 [Mathematica 代码存档](https://zenodo.org/records/4637882)（[10.5281/zenodo.4637882](https://doi.org/10.5281/zenodo.4637882)）仅查阅存档说明（metadata_only），未运行笔记本。与原文的对应直接通过投影方向与式 (44) 核定。

## 迁移前的复核记录

以下命令记录迁移前的本机环境。独立仓库的命令见[复现说明](https://github.com/DZHResearch/HPTBW-formalization/blob/46acabc1d0e52ff228b9597140ce9cc7408bc430/README.md#reproduction)。原工作区从根目录运行，Lean 与 Mathlib 均为 v4.36.0，工具链和依赖锁定文件沿用根目录。第一条命令使用本机缓存覆盖文件。标准 Lake 工作区装好锁定依赖后可直接运行 `lake env lean HPTBW/Instability/Quadratic/Sign.lean`。

```powershell
lake --packages=.lake/package-overrides.json env lean HPTBW/Instability/Quadratic/Sign.lean
$env:PYTHONPATH = 'tmp/hptsym'
python HPTBW/verify.py
```

独立环境可在 Python 环境安装 `sympy==1.14.0` 后直接运行脚本。脚本对双曲加法代换、谐波、逆矩阵、两方向投影和正性证书做 12 次精确有理式检查。每项以消去公分母后余项为零验收。各分母的非零条件见证明稿。Lean 直接编译退出码为 0，传递公理为 propext、Classical.choice、Quot.sound。离线阅读版使用 KaTeX 0.16.22 预渲染，公式与字体已嵌入。

三次同系列模型的分工复核分别检查了目标与投影规范、谱约化和最终文件。初次复核建议补足参数域、投影到有理式及真实谱分支的连接，见证明稿第 1、3、4 节。终稿复核核对式 (29)、(35)、(44)–(49)，重跑了代数脚本。上述检查属于内部复核，尚未接受跨模型家族审查或外部同行评审。
