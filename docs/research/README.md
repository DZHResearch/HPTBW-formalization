# 研究历史

[中文首页](../../README.zh-CN.md) · [正式证明](../Proof.md) · [机器核验](../../verification/README.md)

以下文件保留各阶段的假设、结论和当时的验证范围。当前周期函数版本以 [Physical.lean](../../HPTBW/Physical.lean) 和[论文对应表](../Alignment.md)为准。

| 阶段 | 当时解决的问题 |
| --- | --- |
| [原始快照](checkpoints/00-baseline.md) | 记录条件性结论与待证前提 |
| [行波存在性](checkpoints/01-existence.md) | 构造满足条件的小振幅行波 |
| [主命题](checkpoints/02-p1.md) | 证明傅里叶空间中的二阶失稳 |
| [显式增长率](checkpoints/03-growth.md) | 恢复原论文的时间尺度 |
| [双谱支](checkpoints/04-pair.md) | 给出两条解析谱支和四阶余项 |
| [周期函数版本](../../verification/FREEZE.md) | 将系数空间结论转回周期函数空间 |
| [P2 谱孤岛](checkpoints/05-isola.md) | 小振幅下的完整局部曲线、两端点、极大增长率与一致椭圆极限 |

## 原始材料

- [文献与计算笔记](notes/Research-notes.md) · [早期证明](archive/proof/Proof.md) · [在线阅读 HTML](https://dzhresearch.github.io/HPTBW-formalization/docs/research/archive/proof/Proof.html)
- [研究交接](HANDOFF.md) · [进度与依赖](Progress.md) · [失败与边界](Failures.md)
- [分支唯一性](uniqueness.md) · [完整算子](fullpencil.md) · [残差对应](residual.md) · [共振投影](projections.md) · [漂移导数](drift.md)
- [历史日志](logs/README.md) · [迁移前日志](logs/original/)
