# HPT–BW 行波的二阶高频不稳定性

本项目研究 HPT–BW 系统在固定正水深参数下的二阶高频谱不稳定性，对应 Creedon、Deconinck 与 Trichtchenko（2021）第 4 节。研究采用正波速分支、两个零积分常数和原方程的时间单位。[原论文](https://doi.org/10.3390/fluids6040136)

Lean 已证明原始 Fourier 模型的 [HPTBW.Paper.p1](HPTBW/Main.lean)。对每个正水深参数，行波分支存在，且所有满足 [Branch](HPTBW/Model.lean) 的分支在充分小的正负非零振幅下都有二阶不稳定特征值和非零 H¹ 特征向量。加强定理 [explicit_growth](HPTBW/Growth.lean) 给出原时间单位的显式增长率极限与半系数下界。阈值可依赖分支。[spectral_pair](HPTBW/SpectralPair.lean#L36) 进一步证明了式 (2) 的两条实解析谱支与共同的四阶余项界。两支共用同一 Bloch 参数，互为负共轭，余项控制完整复特征值。

| 路径 | 内容 |
| --- | --- |
| [HPTBW/](HPTBW/) | Lean 源码 |
| [proof/](proof/) | [数学证明稿](proof/Proof.md)和[离线 HTML](proof/Proof.html) |
| [verification/](verification/) | 精确符号检查与重点定理的公理审计 |
| [references/](references/) | 文献、全文链接、DOI 与前期研究记录 |
| [logs/](logs/) | 构建、审计和原有中间日志 |

## 可恢复研究

先读 [研究交接](research/HANDOFF.md)、[进度与依赖](research/Progress.md) 及 [最新检查点](research/checkpoints/)。[失败记录](research/Failures.md) 保留已排除的做法。[主定理核验](research/checkpoints/02-p1.md)、[显式增长率核验](research/checkpoints/03-growth.md) 和 [两条谱支与四阶余项](research/checkpoints/04-pair.md) 分别记录三个阶段的证据。

## 复现

| 检查 | 结果 |
| --- | --- |
| Lean 构建 | 54 个项目模块通过 |
| 公理审计 | 双谱支定理、主定理、增长率定理及所查中间结论仅依赖 `propext`、`Classical.choice` 和 `Quot.sound` |
| SymPy | 12 项精确有理式检查通过 |

Lean 与 Mathlib 使用 v4.36.0，工具链和依赖提交由仓库根目录的配置锁定。安装 Elan 和 Python 后，从仓库根目录运行以下命令。

```text
lake exe cache get
lake build
lake env lean verification/P1Audit.lean
lake env lean verification/GrowthAudit.lean
lake env lean verification/PairAudit.lean
lake env leanchecker --fresh --verbose HPTBW.SpectralPair
python -m pip install -r verification/requirements.txt
python verification/verify.py
```

以下旧日志对应最初 32 个模块的快照。迁移时使用锁定版本的本地 Mathlib 缓存完成构建。公理审计中附有条件组装定理的 `#check` 输出。[构建日志](logs/build.log) · [公理审计](logs/axioms.log) · [符号检查](logs/symbolic.log)

## 版本记录

根提交存档迁移时发现的 HPTBW 文件快照。整理目录、补充复现入口和重新核验均通过后续提交记录。迁移时未找到这些文件早于该快照的 Git 提交。


