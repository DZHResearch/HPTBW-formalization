# P1–P4 联合反向审计

[检查点 09](../../../docs/research/checkpoints/09-unified.md) · [声明与公理](../../evidence/unified-audit.txt) · [重放日志](../../evidence/unified-replay.txt) · [清单与校验值](PROOF_AUDIT.json)

## 结论和证据

本次重点审计 P3 有符号三阶量与临界根、四阶例外和一般阶局部最大增长率。P1、P2 的物理入口一同重编并重放。纸面对应由同系列模型另开上下文反向审读，未作独立同行评议。机器核验结果如下。

| 检查 | 本轮结果 |
| --- | --- |
| 源码 | 按依赖顺序从源码重新编译统一入口的 254 个项目模块。以原始字节 SHA-256 比对编译前后文件，再与重放的项目模块集合逐项匹配。 |
| 公理 | 92 个声明的依赖集合均恰为 propext、Classical.choice、Quot.sound。统一脚本同时打印物理分支、特征值、窗口和系数定义。 |
| 内核 | 在只预载外部依赖的环境中，用 Lean.Replay 重放 19,824 个项目常量。跳过项为 0。重放后的环境含全部 92 个被审声明。 |
| 审查范围 | 检查项目依赖闭包，包括 Physical 与 Conjecture。外部库使用锁定版本的编译缓存。未重放 Lean 或 mathlib 自身。 |

本轮编译保留[9 条编译器提示](../../evidence/unified-warnings.txt)，涉及已弃用的名称、未使用的化简参数、策略和绑定。它们不改变公理依赖。复现时使用的版本为 Lean 4.36.0。

## 从物理结论回到依据

### P3 的同一个根

1. [CDT.isolated_counterexample](../../../HPTBW/Certificates/Cubic/P3Signed.lean) 对闭区间中的任意笔记零点调用已构造的五阶物理特征值。量词是先固定水深，再对所有满足 Stokes 条件的分支和充分小非零实振幅成立。此处是特征值存在性。
2. [original_sign](../../../HPTBW/Certificates/Cubic/P3Original.lean) 把原始频率逐项代入，并证明原分母非零。与 $b_3$ 相乘的因子 $(a c_0)^2 x(x+3)$ 严格为正，零点处也未除以 $b_3$。[论文附录 C 的 (A29)](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=24) 只确定平方。笔记采用的符号来自保存的输出。
3. [严格割线界](../../../HPTBW/Certificates/Cubic/P3Isolation.lean) 在闭窗 $[1.18615,1.18630]$ 给出斜率下界 $0.03$。已有精确根落在窗内，故唯一且左负右正。区间外根数未作断言。独立整数区间复算在十进制数 $1.1862$ 给出负值，直接以这个近似值代替精确零点会改变问题。

### P4 的固定水深与整个谱窗

1. [no_positive_quartic](../../../HPTBW/HigherOrder/Growth/QuarticLaw.lean) 由最大值归一化极限唯一性排除任何正的四阶首项。[quartic_counterexample](../../../HPTBW/HigherOrder/Growth/QuarticLaw.lean) 证明同一固定水深上的六阶最大增长系数为正。[Six.critical_instability](../../../HPTBW/Instability/SixthOrder/SixMain.lean) 另给一条特征值曲线及复余项。两者首项系数由 sixthRate_eq 直接等同。
2. [same_collision](../../../HPTBW/HigherOrder/Growth/QuarticLaw.lean) 用色散根唯一性识别两处位置。[six_entry](../../../HPTBW/HigherOrder/Operator/AllOpSix.lean) 比较整格点的预条件与重编号 $j\mapsto j-1$，把 $0,-4$ 对应到 $-1,-5$。[six_beta](../../../HPTBW/Instability/SixthOrder/SixBeta.lean) 和 [beta_transfer](../../../HPTBW/Instability/SixthOrder/SixTransfer.lean) 把含二、四、六阶漂移的多项式中心与精确对角零点联系起来。对同一个中心耦合， $\beta/e^6\to b_6$ 给出 $\beta/e^4\to0$，一般阶极限遂给出同一水深属于四阶例外集。
3. 从 [SixBase](../../../HPTBW/Instability/SixthOrder/SixBase.lean) 到 [SixOpBorder](../../../HPTBW/Instability/SixthOrder/SixOpBorder.lean) 沿用五阶证明的行波解析芽、带权卷积空间和有界算子逆。谱条件施加在完整整数格上。有限运算只提取目标阶能到达的傅里叶系数。[SixMatch](../../../HPTBW/Instability/SixthOrder/SixMatch.lean) 将其与显式表达式相等的证明接回完整列。
4. 精确水深由 [critical_sixth](../../../HPTBW/Certificates/Quartic/P4.lean) 一次选取，位于 $(0.77617355837558051,0.77617355837558052)$。Lean 界 $0.48620062<b_6<0.48620067$ 是中心耦合界。物理时间中的增长还需乘速度尺度并除以斜率因子。[独立标量区间计算](../../evidence/unified-scalar.txt) 给出 $0.5993828971<C_*<0.5993828976$。这条数值界单列为外部证据。

### 任意阶

[一般阶逐项核对](../../general_reverse.md) 给出从物理点谱、最大值、解析中心到递推非零性的细节。

- **排除漏根。** 单向的行列式到特征值构造足以证明存在。全窗上界另用 [obstruction](../../../HPTBW/HigherOrder/Operator/AllOpDual.lean)、[reduction](../../../HPTBW/HigherOrder/Operator/AllOp.lean) 和 [physical_reduction](../../../HPTBW/HigherOrder/Operator/AllOpPhysical.lean) 的反向推理。零波数不作除法，区界按整数重编号。Morse 逆坐标给出局部根的穷尽性。
- **检查最大值。** [physical_peak](../../../HPTBW/HigherOrder/Peak/PhysicalPeak.lean) 证明窗内全部点受控，并有窗内点取等。实部取原物理时间单位。没有预设失稳点随振幅的缩放，也没有将开窗上确界默认成最大值。
- **检查例外集。** [finite_exceptional_depths](../../../HPTBW/HigherOrder/Coupling/GeneralCoupling.lean) 同时处理浅水端、内部和深水端。清分母后只在物理曲线上要求相应分母非零。深水辅助切片的非零性经平坦换元转回真实曲线。[general_order](../../../HPTBW/HigherOrder/Growth/HighOrder.lean) 的前提仅为 $4\le p$。simultaneous 给出的可数集合不要求阈值对所有阶数一致。
- **区分上界与首项。** [论文第 6 节](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=18) 使用大 O。反例否定每个存在的谱岛在所有水深都有非零 $p$ 阶首项的加强解释。它与一般阶上界相容。对作者微扰程序本身、全实线谱或所有高阶谱岛的闭曲线几何不作推论。

## 信任边界和复算

先对原始笔记的 SHA-256 和指定 Output 做[符号检查](../../evidence/unified-notebook.txt)，随后在隔离目录重生成两份 Lean 文件并[逐字节比较](../../evidence/unified-regenerate.txt)。Mathematica 盒结构解析及物理记号转写由外部脚本与人工可读的源码承担。Lean 从转写后的有理表达式开始检查。另见[临界根区间复算及故意改变系数的对照](../../evidence/unified-isolation.txt)。

[重放程序](../../UnifiedReplay.lean) 拒绝项目新增公理、任何 unsafe 或 partial 跳过项，并检查重放后的声明存在性。初次重放标出的三个递归辅助常量已通过显式良基递归消除。脚本没有为其增加例外。[清单检查](../../unified_verify.py) 比对入口、公理、源码和日志。哈希用于确认本次文件身份，复核证明本身应按[复现步骤](../../../docs/research/checkpoints/09-unified.md)重新运行。

在单独的临时目录对检查器做了四次负对照，分别破坏编译清单、引入 sorryAx、把跳过数改为 1、替换重放目标。四项均被拒绝，归档证据未作改动。
