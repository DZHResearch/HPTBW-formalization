# 01 · 行波存在性已核验

起点 90833cf。源码 HPTBW/Stokes/Existence.lean，依赖与论证见 ../Progress.md。保持 HPTBW/Foundations/Model.lean 未变。本阶段 Lake 目标构建成功，独立导入 3 条定理，均仅依赖 propext、Classical.choice、Quot.sound，类型见 ../logs/01-existence.txt。

重跑命令（仓库根目录 PowerShell）

```powershell
./verification/CheckStage.ps1 -Module Existence -Theorems HPTBW.Paper.Germ.branch,HPTBW.Paper.existence,HPTBW.Paper.of_realization
```

完整 P1 仍待证明。of_realization 的输入是 Realization，不能将其当作已完成。下一步证明任意给定行波分支与解析构造在零附近相同，再对解析构造完成实际谱算子的分块和两列计算。专题进展见 ../uniqueness.md、../residual.md、../projections.md，以实际存在的文件为准。每次修改后检查 .lake/stage-模块名.audit 中的完整类型。
