# HPT–BW 行波的二阶高频不稳定性

本项目研究 HPT–BW 系统在固定正水深参数下的二阶高频谱不稳定性，对应 Creedon、Deconinck 与 Trichtchenko（2021）第 4 节。研究采用正波速分支、两个零积分常数和原方程的时间单位。[原论文](https://doi.org/10.3390/fluids6040136)

数学稿从行波方程推导两共振模态的耦合，通过有理式正性证书确定耦合乘积的符号，并用二维 Schur 约化论证小振幅谱分支。Lean 源码覆盖共振、耦合符号及多项行波和谱分析引理。`HPTBW.Paper.sufficient` 是条件组装定理，保留原来的两个输入。[行波存在性](HPTBW/Existence.lean) 已经核验，更新后的 `Paper.of_realization` 仍需证明具体谱块实现。完整分析论证见数学稿。

| 路径 | 内容 |
| --- | --- |
| [HPTBW/](HPTBW/) | Lean 源码 |
| [proof/](proof/) | [数学证明稿](proof/Proof.md)和[离线 HTML](proof/Proof.html) |
| [verification/](verification/) | 精确符号检查与重点定理的公理审计 |
| [references/](references/) | 文献、全文链接、DOI 与前期研究记录 |
| [logs/](logs/) | 构建、审计和原有中间日志 |

## 可恢复研究

先读 [研究交接](research/HANDOFF.md)、[进度与依赖](research/Progress.md) 及 [最新检查点](research/checkpoints/)。[失败记录](research/Failures.md) 保留已排除的做法。下列复现数字对应初始迁移快照。

## 复现

| 检查 | 结果 |
| --- | --- |
| Lean 构建 | 32 个项目模块通过 |
| 公理审计 | 8 条重点定理依赖 `propext`、`Classical.choice` 和 `Quot.sound` |
| SymPy | 12 项精确有理式检查通过 |

Lean 与 Mathlib 使用 v4.36.0，工具链和依赖提交由仓库根目录的配置锁定。安装 Elan 和 Python 后，从仓库根目录运行以下命令。

```text
lake exe cache get
lake build
lake env lean verification/Audit.lean
python -m pip install -r verification/requirements.txt
python verification/verify.py
```

迁移时使用锁定版本的本地 Mathlib 缓存完成构建。公理审计中附有条件组装定理的 `#check` 输出。[构建日志](logs/build.log) · [公理审计](logs/axioms.log) · [符号检查](logs/symbolic.log)

## 版本记录

根提交存档迁移时发现的 HPTBW 文件快照。整理目录、补充复现入口和重新核验均通过后续提交记录。迁移时未找到这些文件早于该快照的 Git 提交。


