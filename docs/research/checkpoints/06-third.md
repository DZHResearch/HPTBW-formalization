# 06 · p = 3 临界耦合

[推导与论文对照](../../P3.md) · [Lean 入口](../../../HPTBW/Certificates/Cubic/P3.lean) · [核验脚本](../../../verification/P3Audit.lean)

## 研究问题

Creedon 等 (2021) 第 5 节猜想在三阶耦合消失的参数处，高阶也没有 p = 3 失稳。目标是推导三阶与五阶有效耦合并检验五阶是否非零。沿用双零积分常数、右行实偶行波、第一余弦系数振幅。此处 P3 是独立入口，模态差为 3。没有更改 P1 或 P2 的定义与证明。

| 对象 | 核验内容 | 连接范围 |
|---|---|---|
| P3Location、P3Modes | 共振解存在及连续性，原始色散关系和布洛赫区 | 用原有 wave、Paper.Ω 和 Paper.freq，指标 −4 和 −1 |
| P3Bounds、P3Exp | 整数端点区间及连续性，平方根和双曲正切 | 缩放为 10⁷⁰。指数函数按 2⁹⁶ 缩小，用一次余项界和 96 次平方包络。整数比较由 decide +kernel 检查 |
| P3Formula、P3Low、P3High、P3Certificate | 两个显式实函数、左端和右端三阶符号及整个区间五阶界 | 使用 Python 生成实表达式及整数见证。Lean 自行检查见证，不使用 Python 给出的根值作为假设 |
| P3Scale | 归一化后零点相同、式 (52) 中心根号内的代数换算 | 未在 Lean 导入作者独立的 Mathematica 表达式 |
| P3Split | 对满足指定零振幅切片的解析函数，正虚部单根持续存在 | 实际算子的解析缩放行列式仍需构造 |
| P3 | critical_fifth、critical_collision、critical_split | 显式系数的零点和五阶正性，条件式根延拓 |

## 核验结果

Lean 4.36.0 按依赖顺序直接编译了 11 个 P3 模块，使用既有锁定依赖。入口 [P3Audit](../../../verification/evidence/p3-audit.txt) 独立导入成功，九项传递公理检查均只有 propext、Classical.choice、Quot.sound。[内核重放](../../../verification/evidence/p3-replay.txt) 从 P3 递归读取 15 个项目模块共 5,631 个常量，跳过 0 项，重放后查到五个目标声明。外部库使用预编译对象。未重建整套 P1 和 P2。

单体五阶证书编译过慢，改为每个运算节点独立给出界，最终核对两项结果与 P3Formula 的定义等价性。修正同一变量作两个因子的名字替换后，四个生成模块分别在临时目录重生成，字节比对一致。该复现检查覆盖代码生成，不替代原算子与公式的数学对应。

## 复现

在锁定的 Lean 4.36.0 仓库中，使用现有依赖。此机通过 .lake/local-overrides.json 与已缓存的 LEAN_PATH 运行。已有生成的 Lean 文件可直接编译，Python 不是构建依赖。区间证书的三个模块计算量较大，内存紧张时可依次构建。

```sh
lake build HPTBW.P3Low
lake build HPTBW.P3High
lake build HPTBW.P3Certificate
lake build HPTBW.P3
lake env lean -s65536 verification/P3Audit.lean
lake env lean -s65536 --run verification/P3Replay.lean
```

复算及重生成使用 Python 和 mpmath 1.3.0。最后一条命令会重写四个生成模块，适合在独立工作树中检查差异。

```sh
python verification/p3jet.py
python verification/p3direct.py
python verification/p3gen.py
```

[高精度递推](../../../verification/evidence/p3-jet.txt)与[双场独立截断复算](../../../verification/evidence/p3-direct.txt)提供两条数值检查。独立截断解两个对角零点，避免只计入二阶中心漂移留下四阶失谐。根的高精度小数与导数仅为数值估计。

## 审查与下一步

按本机 ARIS 默认路由采用原生 Codex 同家族的三次只读审查，未作跨家族审查。第一次从 Model.lean 反译对称算子，确认反向编号、频率和路径范围。第二次核查递推与剪枝，报告独立双分量系数在四个参数点与公式数值吻合。第三次复查生成文件、证明接口和推导，复算并核对生成结果，指出条件根延拓不等于实际谱支。审查未替代编译。

后续最重要的接口为 (1) 在指数权空间上实现对称消元和解析补空间逆，(2) 对实际解析行波与 Schur 补证明五阶系数与 P3Formula 中两实函数一致，(3) 定义精确对角中心，给出缩放行列式的解析延拓及切片，将根提升到原周期 H¹ 特征向量。根唯一、根简单、失耦参数随振幅漂移均非现有定理。
