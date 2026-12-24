# 05 · 独立定理 P2

[主声明](../../../HPTBW/P2.lean) · [定义](../../../HPTBW/Instability/Isola/P2Statement.lean) · [证明导读](../../P2.md)

以 70e9b51 为基线，保留 P1 的所有 Lean 源码。此次新增的 19 个 P2 模块包含入口 HPTBW.P2，P1 无需导入这些模块。原入口 Physical.lean 仍可独立构建。

| 声明或模块 | 证明连接 |
| --- | --- |
| P2Fixed、P2Graph、P2Kernel | 两参数解析不变图、二阶缩放及辅助算子的局部可逆性 |
| P2Symbols、P2Columns、P2Residual | 接入真实色散乘子、零阶矩阵和每个 Fourier 模态的残差 |
| P2Roots、P2Dual、P2Spectrum、P2Reduction | 排除非矩阵根的任意周期 H¹ 特征函数，再由共轭对称得实系数二次方程 |
| P2Geometry、P2Edges、P2Limits、P2Shape、P2Assemble | 两端点、区间内外的符号、虚部单调性、最大增长率及所有最大点的位置极限 |
| HPTBW.Physical.p2 | 对任意正深度参数，给出分支存在性与全部合格分支的局部点谱等价式 |
| HPTBW.Physical.p2_oval | 两条连续单射谱弧恰在两个端点相交 |
| HPTBW.Physical.p2_ellipse | 将两个端点间的区间线性映到固定区间，给出两支的坐标一致极限 |

## 核验

- [Lake 构建节选](../../../verification/evidence/p2-build.txt)包含三个连续构建的新增模块行及结束状态。最终默认目标构建成功，沿用锁定外部依赖与已编译的 P1 模块。部分直接导入 Mathlib 的模块触发模块系统迁移提示。
- [独立导入报告](../../../verification/evidence/p2-audit.txt)打印定义、实际类型与八项传递公理。逐项核对均仅使用 propext、Classical.choice、Quot.sound。旧版 87 项公理检查另行通过。P2 源码扫描没有占位证明、新增公理或 native_decide。
- [内核回放](../../../verification/evidence/p2-replay.txt)使用 Lean 4.36.0 的 Kernel.Environment.replay。P2 入口递归导入 91 个项目模块，另加入 Complement 和 Fourier 两个历史模块。共重放 93 个模块、1,722 个常量，跳过 0 项。回放后重新查到 P1、两个 any_wavenumber 和三个 P2 声明。外部依赖使用预编译对象。
- 三次同模型系列源码审查分别核对命题、双向谱约化、顶层组装及显式椭圆推论。审查者未独立编译。审查意见促成了判别式符号、最大增长点措辞与适用窗口的澄清。跨模型系列复核尚未进行。

## 复现

在仓库根目录，先按首页获取锁定依赖。此机使用 .lake/local-overrides.json 指向同一版本的本地依赖缓存，普通安装下直接执行以下命令。

```sh
lake build
lake env python verification/check_axioms.py
lake env lean verification/P2Audit.lean
lake env lean -s65536 --run verification/P2Replay.lean
```

局部完备性指二阶 Floquet 窗口与固定谱盘内的周期点谱集合。结论没有计数代数重数，也未讨论其他 Floquet 参数处的全谱。
