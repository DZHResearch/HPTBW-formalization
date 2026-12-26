# 09 · 临界水深和高阶局部最大增长率

[反向审计](../../../verification/audits/unified/PROOF_AUDIT.md) · [一般阶推导](../../P4.md) · [笔记符号](../../P3Signed.md) · [逐项核对](../../../verification/general_reverse.md)

## 定理入口

以下定理均在 HPTBW 命名空间内。物理对象是右行实偶的光滑周期 Stokes 分支，满足两个积分常数均为零的行波方程。振幅取第一余弦系数。每项物理结论都包含分支存在性或可与同水深的存在性定理合用。

| 要核对的命题 | Lean 入口 | 结论 |
| --- | --- | --- |
| P3 临界根 | [P3Signed](../../../HPTBW/Certificates/Cubic/P3Signed.lean) 中的 CDT.unique_A29、unique_notebook、isolated_counterexample | 在 $[1.18615,1.18630]$ 内，第三阶系数的零点唯一，等于原五阶失稳定理所用的精确水深。 |
| P3 符号约定 | [P3Original](../../../HPTBW/Certificates/Cubic/P3Original.lean) 中的 CDT.original_eq、original_signed、original_sign | 原频率代入的分母非零， $\mathcal S_3=(a c_0)^2 x(x+3)b_3$。在给定区间内，左负右正。式 (A29) 只给出平方。 |
| P4 精确反例 | [SixMain](../../../HPTBW/Instability/SixthOrder/SixMain.lean) 和 [QuarticLaw](../../../HPTBW/HigherOrder/Growth/QuarticLaw.lean) | Six.critical_instability 构造真实特征值。AllOp.quartic_counterexample 对整个局部谱窗证明六阶正增长，且同一水深属于四阶例外集。sixthRate_eq 证明两条路线的系数相同。no_positive_quartic 明确排除正四阶首项。 |
| 任意整数 $p\ge4$ | [HighOrder](../../../HPTBW/HigherOrder/Growth/HighOrder.lean) 中的 AllOp.general_order、physical_collision、simultaneous | 每个固定阶数的例外集有限。去掉一个至多可数的集合后，所有这些碰撞均有正首项。physical_collision 给出原频散关系、第一布里渊区的整数编号和两个物理模态。 |

## 最大值的含义

在 [localGrowth](../../../HPTBW/HigherOrder/Peak/PhysicalPeak.lean) 中，取实 $|y|<\delta$ 和复 $|z|<r$，令 $\mu=-(x+y)\pmod{1}$ 归入 $[-1/2,1/2)$， $\lambda=-ia c(e)[x+w_a(x)+z]$。集合包含满足 Physical.Eigen 的全部 $\Re\lambda$。先固定水深、模态差和分支，再依次取充分小的正 $\delta$ 和 $r$。窗口一经选定即保持固定。

GrowthLaw 保证 $G=\sup\Re\lambda$ 是实际取得的最大值，且双侧穿孔极限满足
```math
\frac{G}{|e|^p}\longrightarrow C_p(a)
= a c_0(a)\,\frac{|b_p(a)|}{\sqrt{-A_0 A_p}} .
```
这里 $b_p$ 是一般递推的终端残差， $A_0,A_p$ 是两个保留对角元的频率斜率。若 $C_p=0$，可推出 $G=o(|e|^p)$。一般定理没有给出每个例外点的下一非零阶。在已认证的 $p=4$ 水深处另有 $G/|e|^6\to C_*>0$。

## 复现

使用仓库固定的 Lean 和 mathlib。准备好依赖后从仓库根目录运行以下命令。脚本将重新编译统一入口依赖的全部项目源码，调用 Lean 公理检查和内核重放，再核对清单。输出写在 .lake/unified-results，保留已归档证据。Python 部分仅用标准库。Windows 下使用支持 UTF-8 的终端。

~~~sh
lake env python verification/run_unified.py
~~~

仅核对现有证据与本地源码的一致性，可运行以下命令。这里检查原始字节哈希，换行格式转换也会被检测。

~~~sh
python verification/unified_verify.py
~~~

本机本轮通过已有 Lake 环境的 LEAN_PATH 运行相同的编译、审计和重放命令。依赖包采用既有编译缓存。具体命令见[脚本](../../../verification/run_unified.py)，可复查[编译清单](../../../verification/evidence/unified-build.txt)、[定理类型与公理](../../../verification/evidence/unified-audit.txt)、[内核重放](../../../verification/evidence/unified-replay.txt)及[哈希](../../../verification/audits/unified/PROOF_AUDIT.json)。

附加复算采用 Python、SymPy 1.14.0、mpmath 1.3.0。笔记按 [P3 说明](../../P3Signed.md) 固定版本。下列命令分别检查笔记表达式、临界根隔离及独立标量消元。

~~~sh
python verification/p3_cdt.py /path/to/hptbw_isolap3.nb
python verification/p3_isolate.py
python verification/p4scalar.py
~~~
