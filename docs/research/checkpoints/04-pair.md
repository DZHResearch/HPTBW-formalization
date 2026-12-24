# 04 · 两条实解析谱支与四阶余项

源码提交 `36a5396b9ebd0d60fe98db12138b27fefa15cc71`。证明入口 [HPTBW.Paper.spectral_pair](../../../HPTBW/Instability/Quadratic/SpectralPair.lean#L36) 对应[证明稿式 (2)](../archive/proof/Proof.md)。[原题](../../../HPTBW/Foundations/Model.lean) 的行波条件和线性算子保持不变。

## 结论

固定任意 $`\alpha>0`$。令 $`x\in(0,1/2)`$ 满足 $`w(x)+w(x+2)=2`$，记 $`u=w(x)`$，$`g=\alpha c_0`$，$`s=x+u`$。存在实数 $`\nu,\delta`$、常数 $`K>0`$ 和两条在零点实解析的复值曲线。对充分小的实振幅，两支满足

```math
\Lambda_\pm(\varepsilon)=-igs+
\varepsilon^2[-ig\delta\pm C(\alpha)]+R_\pm(\varepsilon),
\quad
C(\alpha)=\frac{g x(x+2)F(x,u)}{2\sqrt{u(2-u)}}>0,
\qquad |R_\pm(\varepsilon)|\le K|\varepsilon|^4.
```

两条曲线在零附近均为偶函数，并且 $`\Lambda_-=-\overline{\Lambda_+}`$。余项界控制整个复数误差。曲线、漂移、余项常数和该估计的邻域在选取行波分支之前确定。

对每条满足 Branch 的行波，在其充分小的双侧非零振幅下，两支在同一 $`\mu=-x+\nu\varepsilon^2`$ 处同时成立。两者各有非零 $`H^1`$ 特征向量，且 $`\mathrm{Re}\,\Lambda_+>0>\mathrm{Re}\,\Lambda_-`$。特征方程成立的邻域可依赖分支。行波非空性由 [existence](../../../HPTBW/Stokes/Existence.lean) 保证。结论没有断言这两条曲线穷尽全谱。

## 四阶估计如何得到

1. [FullPencil](../../../HPTBW/Reduction/FullPencil.lean) 保留实际算子族的联合解析性，[realized_columns](../../../HPTBW/Instability/Quadratic/Main.lean) 暴露该算子与实际两列。[AnalyticDet](../../../HPTBW/Reduction/AnalyticDet.lean) 把解析性传给 Schur 行列式。[AnalyticSplit](../../../HPTBW/Reduction/AnalyticSplit.lean) 用局部解析逆得到上半平面单根的解析延拓 $`r`$ 及邻域内的唯一性。
2. [Parity](../../../HPTBW/Instability/Quadratic/Parity.lean) 对每个 Fourier 模态乘 $`(-1)^j`$。该平移改变基频符号、保持卷积及加权范数。行波局部唯一性将振幅反号与此平移联系起来。平移后的特征向量仍在加权空间。
3. [Reverse](../../../HPTBW/Reduction/Reverse.lean) 和 [EvenRoot](../../../HPTBW/Instability/Quadratic/EvenRoot.lean) 证明上述特征向量使 $`(-\varepsilon,r(\varepsilon))`$ 处的行列式为零。关键条件是所有输出频率同时非零和补空间块可逆。局部唯一性给出 $`r(-\varepsilon)=r(\varepsilon)`$。这条路线直接证明根的偶性，无需假定整张约化矩阵为偶函数。
4. [QuarticBound](../../../HPTBW/Instability/Quadratic/QuarticBound.lean) 将 $`r`$ 连续取两次延拓差商，再把正负振幅下的精确等式相加，得到 $`r(\varepsilon)=r(0)+\varepsilon^2 A(\varepsilon)`$，其中 $`A`$ 在零连续。恢复时间单位后误差为 $`-ig\varepsilon^4 A(\varepsilon)`$。取 $`K=|-igA(0)|+1`$ 即得局部界。
5. [Mirror](../../../HPTBW/Instability/Quadratic/Mirror.lean) 在相同整数指标上逐项取复共轭，原算子中的 $`i`$ 变号。因此第二个特征值为负共轭，虚部保持，实部反号。这个变换保持复模，两支可共用同一个常数。

## 核验

[空目录构建](../logs/04-pair-build.log) 与[独立导入审计](../logs/04-pair-audit.log) 均退出 0。54 个项目模块全部重建，复用锁定依赖。逐文件核对源文件、审计入口与依赖配置的哈希，两处审计输出逐字节相同。15 条声明的传递公理仅有 propext、Classical.choice、Quot.sound。源码扫描未发现占位证明或新增公理。

按 ARIS 默认 Codex 路由进行同模型族独立只读审查。审读者先反译导出的命题，再核对证明稿式 (2)、(8)、实际证明连接、构建和审计输出，未发现影响结论的差异。审读者未独立编译，跨模型族审读未进行。
