# 退化谱岛、临界水深漂移与一般阶数

[五阶谱岛](../HPTBW/QuinticLaw.lean) · [漂移定理](../HPTBW/MovingZero.lean) · [整窗中性](../HPTBW/MovingNeutral.lean) · [一般退化律](../HPTBW/ExceptionalIsland.lean) · [核验记录](../verification/audits/degeneracy/PROOF_AUDIT.md)

[Creedon、Deconinck 与 Trichtchenko（2021），式 (53) 及图 6](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12) 给出了三阶系数的零点，并报告固定振幅扫描水深时谱岛收缩。[原文 DOI](https://doi.org/10.3390/fluids6040136)。下面区分两个实验。固定精确的三阶零点时，谱岛有五阶宽度。让水深随振幅变化时，确有一条邻近的解析曲线使中心耦合为零。

## 1　同一归一化下的五阶和六阶谱岛

取两个积分常数均为零、右行、实偶的小振幅周期 Stokes 波。设 $a=\alpha>0$， $e=\varepsilon=2\widehat\eta_1$， $c_0=\sqrt{\tanh a/a}$。对固定模态差 $p$，记

$$
w(q)=\sqrt{q\tanh(aq)/\tanh a},\qquad
w(x)+w(x+p)=p,\quad x>0,\quad s=x+w(x).
$$

取展开坐标 $X$，Floquet 指数为 $\mu=-X\bmod 1$，物理特征值为 $\lambda=-i a c(e)W$。用归一化 Schur 矩阵两对角元同时为零的解作中心 $(W_c,X_c)$，令 $t=X-X_c$。记

$$
A_j=\frac{2}{x+j}\left(1-\frac{s}{x+j}\right),\quad
D=\sqrt{-A_0 A_p},\quad v=1+w'(x),\quad u=1-w'(x+p).
$$

这里 $A_0<0<A_p$ 且 $v-u>0$。记 $\beta(e,a)$ 为该中心的有符号非对角元。若 $\beta/e^n\to B\ne0$，则

$$
\begin{aligned}
G(e)&=\max_{\rm local}\Re\lambda
       =\frac{a c_0|B|}{D}|e|^n+o(|e|^n),\\
t_\pm(e)&=\pm\frac{2|B|}{D(v-u)}|e|^n+o(|e|^n),\\
\Delta\mu(e)&=t_+(e)-t_-(e)
       =\frac{4|B|}{D(v-u)}|e|^n+o(|e|^n).
\end{aligned}
$$

$G$ 在固定的碰撞邻域内对全部周期 Bloch 点谱取最大值，实际达到。宽度沿展开的 Floquet 坐标计量。折回第一布里渊区时方向反转，跨边界时按圆周长度计量。两条连续谱支穷尽局部谱窗内每条纤维的谱点。失稳恰在两端点之间，两条谱弧在复平面内各自单射，关于虚轴反射，仅在两端相交。最大值与谱弧的窗口量词分别见 [GrowthLaw](../HPTBW/HigherOrder/Growth/HighOrder.lean) 和 [Measured](../HPTBW/HigherOrder/Isola/ArcMeasured.lean)。不主张不同水深和模态差共享同一个窗口。

| 模态差 | 固定水深 | 耦合首项 | 最大增长率阶数 | 全宽阶数 |
| --- | --- | --- | --- | --- |
| 3 | $\alpha_3\in(1.1862011336998,1.1862011337000)$ | $0.0534433<b_5<0.0534442$ | 5 | 5 |
| 4 | $\alpha_4\in(0.77617355837558051,0.77617355837558052)$ | $0.48620062<b_6<0.48620067$ | 6 | 6 |

表中两个零点均在选择振幅前固定。三阶零点在 $[1.18615,1.18630]$ 中唯一。四阶行指已选定的一个零点。两行均由 [QuinticLaw](../HPTBW/QuinticLaw.lean) 的同一引理给出。三阶问题先平移一个傅里叶指标，将保留模态从 $(-1,-4)$ 对齐到 $(0,-3)$，再消去每行的非零预处理因子。[FiveBeta](../HPTBW/Instability/Quintic/FiveBeta.lean) 通过两条对角残差估计和横截性，将调谐路径上的五阶系数转移到精确中心。旧的单条特征值与整个窗口的最大值首项相同，未断言该路径对每个非零振幅精确取到最大值。

## 2　临界水深随振幅漂移

[Depth.moving_zero](../HPTBW/MovingZero.lean) 没有额外输入假设。在 $(0,\alpha_3)$ 的共同邻域，对联合解析行波分支及其谱中心，有精确分解

$$
\beta(e,a)=e^3(a-r(e))U(e,a),\qquad
U(0,\alpha_3)=b_3'(\alpha_3)\ge 0.03,\qquad U>0.
$$

$r$ 是偶解析函数。对于充分小的非零振幅，邻域中唯一的耦合零点为

$$
\boxed{\alpha_{\rm zero}(e)=r(e)=
\alpha_3-\frac{b_5(\alpha_3)}{b_3'(\alpha_3)}e^2+O(e^4)<\alpha_3.}
$$

在同一邻域的实频率、实 Bloch 偏移下，原加权傅里叶算子束的复核恰为二维，当且仅当两个偏移位于联合中心，且 $e=0$ 或 $a=r(e)$。这里的结论指核的维数。零振幅下每个邻近水深都有未扰动碰撞，唯一性针对除去 $e^3$ 后的耦合。

**证明要点**

1. [DepthMultiplier](../HPTBW/Depth/DepthMultiplier.lean) 用投影到 $|j|=n$ 的算子幂级数表示 $e^{-2a|j|}$，在单位圆内取得算子范数解析性。按指标符号分组并求逆得到 $\tanh(a(X-j))$ 的联合解析乘子。[DepthRop](../HPTBW/Depth/DepthRop.lean) 在载波位置补上恒等算子后求逆，再去掉载波投影。
2. [DepthWave](../HPTBW/Depth/DepthWave.lean) 联合反演波形固定点，得到共同邻域中的真实解。加边算子的逆给出 [Schur 块](../HPTBW/Depth/DepthBlocks.lean)。[DepthCenter](../HPTBW/Depth/DepthCenter.lean) 在两个谱变量上求逆，其雅可比非奇异性来自 $A_0 A_p(v-u)\ne0$。[DepthReality](../HPTBW/Depth/DepthReality.lean) 通过解析延拓把固定水深上的实对称性提升到共同邻域。[DepthConverse](../HPTBW/Depth/DepthConverse.lean) 用两保留坐标证明反向蕴含。
3. [ThreeBeta](../HPTBW/Instability/Quintic/ThreeBeta.lean) 给出每个邻近固定水深的三阶极限。用 [解析除法](../HPTBW/HigherOrder/Growth/EvenDivision.lean) 在共同邻域内消去三次振幅因子，得到 $F=\beta/e^3$ 的解析延拓， $F(0,a)=b_3(a)$。半周期平移给出 $F(-e,a)=F(e,a)$。在精确零点处， $F(e,\alpha_3)/e^2\to b_5(\alpha_3)>0$。这里仅需该点的五阶系数。
4. [CubicSlope](../HPTBW/Certificates/Cubic/CubicSlope.lean) 先证明正水深上的三阶系数解析，再把区间割线下界传给导数。由解析隐函数定理， $F(e,r(e))=0$ 给出唯一偶解析根。[MovingFactor](../HPTBW/Depth/MovingFactor.lean) 作深度方向的解析除法。在 $a=\alpha_3$ 代入精确分解即可求出二次系数，偶性保证余项为四阶。

由此还有一个直接推论。若 $a=\alpha_3+\sigma e^2$ 且 $\sigma$ 位于固定紧集，则

$$
\frac{\beta(e,a)}{e^5}=b_5(\alpha_3)+\sigma b_3'(\alpha_3)+O(e^2).
$$

事实上 $U$ 在 $e\ne0$ 且 $a\ne r(e)$ 时由分解唯一确定，故为偶函数，连续延拓到其余点。联合解析性给出上述一致余项。该推论由分解直接推导。

### 移动临界水深上的局部谱中性

[Depth.moving_neutral](../HPTBW/MovingNeutral.lean) 取上述同一组波形、中心和偶解析曲线。令 $a=r(e)$，以当前水深的零振幅碰撞坐标 $x=x(a)$ 和 $s=x+w(x)$ 为基准。取实 Bloch 偏移 $y$ 和复频移 $z$，令 $\mu=-(x+y)\bmod 1$， $\lambda=-i a c(e)(s+z)$。记 $\Sigma_e(\mu)$ 为该行波在 $\mu$ 处的周期 Bloch 点谱。

存在与振幅无关的 $\delta,\rho>0$，使所有充分小的实振幅（包括零）都满足

```math
\left\{\mathrm{Re}\,\lambda \mid |y|<\delta,\ |z|<\rho,\ \lambda\in\Sigma_e(\mu)\right\}=\{0\}.
```

中心特征值保证谱窗非空。固定 $\alpha_3$ 时仍有第 1 节的五阶失稳。结论限于联合构造的行波分支和这一对碰撞附近的周期 Bloch 点谱。

**Lean 证明路线**

1. [联合行波](../HPTBW/Depth/NeutralWave.lean) 在一个开矩形内解析。固定水深的实偶对称性由振幅方向的解析恒等定理延拓到整个矩形。共同的固定点等式给出行波方程和精确振幅归一化，波速在缩小后的邻域为正。
2. 以移动中心为原点，写 $t=X-X_c$、 $\zeta=W-W_c$。频率在原算子束中线性出现。对[加边逆使用预解式恒等式](../HPTBW/Depth/NeutralPencil.lean)，再对 [Bloch 偏移作解析除法](../HPTBW/Depth/NeutralExpansion.lean)，每个 Schur 元都精确写成 $\zeta L(e,t,\zeta)+t M(e,t)$。振幅 $e$、偏移 $t$ 和复频移 $\zeta$ 的实部与虚部可在共同邻域内独立变化。实频率时系数为实数。常数项消失用的是整条曲线上的双核。
3. [行列式](../HPTBW/Depth/NeutralCrossing.lean) 保留两个非对角元的乘积。写成 $P\zeta^2+Qt\zeta+St^2$ 后， $P,Q,S$ 仍依赖于频率。在基点 $P=A_0 A_3\ne0$， $Q^2-4PS=(A_0 A_3)^2(v-u)^2>0$。取局部解析平方根，[精确因式分解](../HPTBW/Depth/NeutralQuadratic.lean)把全部零点归结为两个方程 $\zeta=t f_\pm(e,t,\zeta)$，全程保留 $t=0$。
4. 在实频率上分别解这两个[解析不动点方程](../HPTBW/Depth/NeutralRoots.lean)，再在复频率的二维实空间使用局部唯一性，排除其余小复根。两条实解析支恰在 $t=0$ 重合。由[原算子残差与对偶可解性](../HPTBW/Depth/NeutralPhysical.lean)把行列式零点与物理特征值双向对应。[共同谱窗](../HPTBW/Depth/NeutralWindow.lean)把结论平移回上式坐标，并用中心处实际达到的谱点证明集合非空。

以上穷尽的是局部谱点集合。代数重数计数及离开曲线后整个邻域内的失稳判别不在这一定理中。原先关于离曲线的纸笔论证仍可另行使用。在 $t=0$ 处，两对角元各含一个频移因子，余下实因子的乘积为负。若中心耦合非零，则行列式在小实直径上严格为负。结合小复圆上的 Rouché 计数及共轭对称性，可以推断存在非实共轭根。

## 3　怎样理解原论文图 6

[整数区间复算](../verification/depth_drift.py) 直接读取 Lean 的三、五阶表达式，结合隐式求导，得到下面的外部计算区间。这里 $C_5$ 表示最大增长率系数， $L_5$ 表示全宽系数。

| 量 | 区间 |
| --- | --- |
| $\alpha_3$ | $(1.18620113369987074534516,\ 1.18620113369987074534517)$ |
| $b_3'(\alpha_3)$ | $[0.09622994490078,\ 0.09622994490079]$ |
| $b_5(\alpha_3)$ | $[0.05344374457312,\ 0.05344374457313]$ |
| $-b_5/b_3'$ | $[-0.55537540448788,\ -0.55537540448787]$ |
| $C_5$ | $[0.06072265223491,\ 0.06072265223492]$ |
| $L_5$ | $[0.22091602888119,\ 0.22091602888120]$ |

[图 6 右图](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=13) 是四个固定振幅下的最大实部随水深变化。下表用相同振幅独立求解截断行波方程及两个对角方程，再对有符号耦合除以 $e^3$ 作割线求根。数据来自 [Galerkin 复算](../verification/evidence/degeneracy/drift.txt)，与原图的读数分开。

| $e$ | 零点偏移二次首项 | 截断零点， $N=5$ | 固定 $\alpha_3$ 的 $G$ 首项 | 固定 $\alpha_3$ 的全宽首项 |
| --- | --- | --- | --- | --- |
| 0.00100 | $-5.554\times10^{-7}$ | 1.186200578321 | $6.072\times10^{-17}$ | $2.209\times10^{-16}$ |
| 0.00075 | $-3.124\times10^{-7}$ | 1.186200821300 | $1.441\times10^{-17}$ | $5.242\times10^{-17}$ |
| 0.00050 | $-1.388\times10^{-7}$ | 1.186200994856 | $1.898\times10^{-18}$ | $6.904\times10^{-18}$ |
| 0.00025 | $-3.471\times10^{-8}$ | 1.186201098989 | $5.930\times10^{-20}$ | $2.157\times10^{-19}$ |

采用 65 位十进制工作精度。 $N$ 为行波的最大谐波编号，谱指标取 $-N,\ldots,3+N$。在 $e=0.001$， $N=6$ 的根为 1.186200578321253，与 $N=5$ 相差约 $1.6\times10^{-14}$。截断差和残差没有提供严格的有限振幅误差界。四组零点与三阶零点写到小数点后四位都是 1.1862。漂移量及固定水深下的微小增长率解释了为什么两种情形在图上很难区分。原作者使用的具体深度网格、浮点精度和判零阈值仍需原始计算记录才能确定。

## 4　任意模态差的退化律

[AllOp.exceptional_isola](../HPTBW/ExceptionalIsland.lean) 适用于每个固定整数 $p\ge4$ 和每个满足 $a>0,\ b_p(a)=0$ 的水深。这里 $b_p$ 为 [一般递推](../HPTBW/HigherOrder/Coupling/GeneralRecurrence.lean) 的终端残差。定理给出实际中心耦合的分解

$$
\beta(e,a)=e^{p+2}g(e),\qquad g(-e)=g(e),\qquad g\text{ 在零点解析}.
$$

于是最大增长率和全宽均为 $O(|e|^{p+2})$。第 1 节的归一化极限取 $n=p+2$、 $B=g(0)$，允许极限为零。只要 $g(0)\ne0$，两者就恰为 $p+2$ 阶。若 $g(0)=0$，两者至少再提高两阶。更一般地，或者局部最大增长率在小振幅下恒为零，或者存在 $k\ge0$，首个非零增长率与全宽均为 $p+2+2k$ 阶。

**证明**　半周期平移在傅里叶模态 $j$ 上乘 $(-1)^j$，保持卷积和线性乘子。波形固定点唯一性将振幅 $e$ 送到 $-e$。规范化列唯一性给 Schur 元乘以 $(-1)^{j+k}$，两个对角元不变，联合中心唯一性给出两个中心坐标均为偶函数。因此 $\beta(-e,a)=(-1)^p\beta(e,a)$，详见 [CenterParity](../HPTBW/HigherOrder/Center/CenterParity.lean)。解析延拓后的 $\beta/e^p$ 是偶函数，零点取值为 $b_p(a)=0$，故能再除去 $e^2$。应用解析零点分解，其余非零首项也只能是偶阶。再用同一对 Schur 列给出两条谱弧、全宽和局部最大值。

### 一般下一阶系数怎样计算

以下递推及区间程序独立于 Lean。它给出逐点检验 $g(0)$ 的方法。全体例外水深上 $g(0)\ne0$ 仍是待证命题。

取 $K(q)=\tanh(aq)/(q\tanh a)$， $K(0)=a/\tanh a$， $C=c/c_0$， $V=u_{\rm wave}/c$。行波方程给出 $V=1-(1+\eta)^{-1}$ 和

$$
K(D)\eta=C^2[1-(1+\eta)^{-2}]/2.
$$

将左列模式写成 $i=-j$， $q_i=X+i,\ u_i=W/q_i$。消去速度扰动，除去非零行因子 $q_i/(1+|i|)$，记 $R_m$ 为 $(1+\eta)^{-m}$ 的傅里叶系数，得到标量对称矩阵

$$
M_{ij}= C^{-2}K(q_i)\delta_{ij}-(R_3)_{i-j}
       +(u_i+u_j)(R_2)_{i-j}-u_i u_j(R_1)_{i-j}.
$$

确切地说，第一方程给速度扰动 $r=(1+\eta)^{-1}((1+\eta)^{-1}-\mathrm{diag}(u_i))h$。代入第二方程即得上式。仅在参与计算的 $q_i\ne0$ 时使用该式，区间检查已排除这些除数为零。以下 $M_{ij}^{[n]}$ 表示沿中心取 $e^n$ 的系数，不含额外阶乘。

- 第 $n$ 阶波形只含 $|j|\le n$ 且 $j\equiv n\bmod 2$ 的谐波，由行波方程递推归纳。乘积中各项的“阶数减去绝对位移”非负，并且总差值不小于各差值之和。从 0 到 $p$ 的 $p+2$ 阶项只需每个因子的 $`n-|j|\in\{0,2\}`$ 两层。
- 写 $C^2=1+T e^2+O(e^4)$。若 $N$ 是行波右侧方括号除二再减去 $\eta$，则 $T=-2N_1^{[3]}$，其余非基波用 $(K(j)-1)\eta_j^{[n]}=N_j^{[n]}+T(\eta_j^{[n-2]}+N_j^{[n-2]})$ 求上述两层。负阶系数为零。程序中的更内层存储值仅作递推占位，不用于这两层的结论。
- 写 $X=x+d e^2+O(e^4)$、 $W=s+f e^2+O(e^4)$。中心二阶方程是 $i=0,p$ 的两个方程 $A_i f+B_i d+\ell_i=0$，其中 $B_i=K'(x+i)-u_i A_i$，此处 $u_i=s/(x+i)$， $\ell_i$ 是固定 $X,W$ 下的二阶对角元减去两个相邻中间模态的一阶往返贡献。更高中心修正至少耗费四阶而不产生位移。代入 $u_i^{[2]}=(f-u_i d)/(x+i)$ 得所需 $M_{ij}^{[n]}$。
- 到达中间指标 $j$ 再到 $p$ 至少耗费 $|j|+|p-j|$ 阶。故只需 $`J=\{-1,1,\ldots,p-1,p+1\}`$。令 $\Delta_j=K(x+j)-(1-u_j)^2$。保留坐标 0 为 1，坐标 $p$ 为 0，消去其余行，得

$$
F_i^{[n]}=M_{i0}^{[n]}-\sum_{j\in J}\sum_{l=|j|}^{n-1}
 M_{ij}^{[n-l]} F_j^{[l]}/\Delta_j.
$$

只取 $l\equiv j\bmod2$ 且 $|i-j|\le n-l$。由于冻结矩阵为对角矩阵，消去的正阶系数恰为 $-F_j^{[l]}/\Delta_j$。所求为 $F_p^{[p]}$ 与 $F_p^{[p+2]}$。在 $p=3$ 的例子， $x-1<0$，程序用奇延拓计算双曲正切。

[外部区间程序](../verification/next_order.py) 先用高精度浮点数定位候选，再用整数向外舍入核对水深区间两端的首项异号、整个区间的碰撞根包围、各除数非零和下一阶区间不含零。[完整区间输出](../verification/evidence/degeneracy/next-order.txt) 给出所有端点。每个区间至少存在一个零点。下面以水深从小到大排列，列出下一阶系数符号。

| $p$ | 不相交区间数 | 同一模态差的 $g(0)$ 符号 | 对应阶数 |
| --- | ---: | --- | ---: |
| 3 | 1 | + | 5 |
| 4 | 2 | + − | 6 |
| 5 | 3 | + − + | 7 |
| 6 | 4 | + − + − | 8 |
| 7 | 5 | + − + − + | 9 |
| 8 | 6 | + − + − + − | 10 |

这些计算提供 21 个局部实例。既未对整个正水深轴计数，也未逐框证明单根性。符号交替和每阶恰有 $p-2$ 个零点可作为进一步检验的猜想。增长率取系数绝对值。
