# 退化谱岛与漂移的证明核验

[数学陈述与推导](../../../docs/Degeneracy.md) · [机器可读记录](PROOF_AUDIT.json) · [复编清单](../../evidence/degeneracy/arc-build.txt) · [声明类型](../../evidence/degeneracy/arc-audit.txt) · [内核重放](../../evidence/degeneracy/arc-replay.txt) · [传递公理](../../evidence/degeneracy/axioms.txt)

## 结果与边界

| 核验目标 | 结论 | 入口 |
| --- | --- | --- |
| 精确三阶零点 | 整个局部点谱最大增长率、全宽和两条仅在端点相交的谱弧，严格五阶 | [fifth_isola](../../../HPTBW/QuinticLaw.lean) |
| 指定四阶零点 | 使用相同横向尺度的六阶端点、全宽及最大值 | [sixth_measured](../../../HPTBW/QuinticLaw.lean) |
| 临界水深 | 联合解析波形及中心、实谱参数的二维核充要条件、局部唯一偶零点、二次漂移与四阶余项 | [moving_zero](../../../HPTBW/MovingZero.lean) |
| 所有固定 p ≥ 4 的例外水深 | 无条件提高至少两阶。若非恒零，首个非零阶为 p+2+2k。证明精确 p+2 阶仍须排除下一系数为零 | [exceptional_isola](../../../HPTBW/ExceptionalIsland.lean) |

本轮从已有的加权傅里叶模型出发。谱窗结论适用于模型中指定的零积分常数分支。三阶零点的原文对应仍使用 [CDT 符号核对](../../../docs/P3Signed.md) 中的笔记解析步骤。移动零点处核维数恰为二，沿该曲线排除整窗非实归一化频率的延拓论证见数学说明，尚未编入 Lean。外部系数计算和有限模态求解不属于 Lean 证明的前提。

## 复编与核验

源代码基于 p4 的 862c2bd。Lean 4.36.0，复用已锁定的外部库。此次用独立输出目录和已有依赖的 LEAN_PATH 分两组调度 248 个原有模块及 26 个新增模块，逐个调用 lean -j2 -s65536。两组使用同一干净输出目录，使用前确认直接依赖完成。复编清单和内核实际读取的 274 个项目模块逐一对应，所有文件的 SHA-256 已复核。总入口 HPTBW.lean 独立编译通过。旧模块有部分未用化简引理等提示。

Lean.Replay 以 50 个直接外部导入为基础，重放 20,074 个项目常量，跳过 0 项。专项名单核对 75 个声明，项目公理检查核对 104 个声明。两名单有重叠。传递公理均限于 propext、Classical.choice、Quot.sound。未重建整个数学库。本轮未重新运行 Comparator，原有 Comparator 配置只比较先前的两个 P4 定理。

以上数字和归档对应目录调整前的提交 `12325f3`。在该提交运行 `python verification/arc_verify.py` 可复核原始字节。当前分层目录使用以下命令重新构建并核对新记录。

~~~sh
lake env python verification/run_arcs.py
python verification/arc_verify.py
lake build
lake env python verification/check_axioms.py
~~~

[漂移复算](../../evidence/degeneracy/drift.txt) 与 [21 个区间](../../evidence/degeneracy/next-order.txt) 使用 Python、mpmath 1.3.0 和 SymPy 1.14.0。请保留 Python 断言。区间法逐框验证首项两端异号，下一项区间不含零。没有全正轴根计数。Galerkin 结果只是有限截断检验。

~~~sh
python verification/depth_drift.py --galerkin
python verification/next_order.py
~~~

## 独立上下文复核

三个检查点均按主机默认路由使用同系列新上下文，属于内部复核，未作跨模型家族或外部专家评审。

- A 对照初始定义和任务，发现旧版谱弧定理将横向尺度存在量化，且逐水深的邻域不足以沿移动水深取值。本轮增加显式宽度与两参数算子。
- B 独立检查系数消元、路径范围、符号和区间覆盖，复算五组有限模态数据。数值残差不能替代截断误差界。
- C 对照最终定义、定理及数学说明，复算外部区间结果。补充了移动水深时实偶性和加边逆共同邻域的说明，并把一般下一系数写为同一模态差下的 g(0)。
