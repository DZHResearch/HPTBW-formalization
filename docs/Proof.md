# HPT–Boussinesq–Whitham 行波的二阶高频不稳定性

[中文首页](../README.zh-CN.md) · [原论文对照](Alignment.md) · [独立推导与补充讨论](../verification/audits/review/Proof.md)

**证明稿 · 固定任意有限的 $`\alpha>0`$。** 采用原文式 (8) 的无量纲时间、零积分常数与正速度分支。研究对象为 [Creedon、Deconinck、Trichtchenko (2021)](https://doi.org/10.3390/fluids6040136) 第 4 节式 (49) 后的猜想。以下推导从算子出发，原文式 (44) 用于核对归一化。

## 1 结论及记号

记

```math
 t=\tanh\alpha,\quad g=\alpha c_0=\sqrt{\alpha t},\qquad
 w(q)=\sqrt{q\tanh(\alpha q)/t}\quad(q\ge0).
```

令 $`x`$ 为 $`w(x)+w(x+2)=2`$ 的正根，设

```math
 y=x+2,\quad z=x+1,\quad u=w(x),\quad s=x+u,\quad
 a=(2-u)/y,\qquad b=-u/x .
```

这里 $`x,u`$ 是标量参数，空间坐标另记 $`\theta`$，背景速度写成 $`u_S`$。令 $`F`$ 为第 4 节式 (8) 给出的显式有理函数。

**定理。** 碰撞点可取 $`(n,m,\mu_0)=(-2,0,-x)`$，$`\lambda_0=-igs`$。按原文式 (44) 的规范，

```math
 \mathcal S_{2,n}=g\,yF/a,\qquad \mathcal S_{2,m}=g\,xF/b,\qquad
 \mathcal S_{2,n}\mathcal S_{2,m}=-\frac{g^2x^2y^2F^2}{u(2-u)}\lt 0. \tag{1}
```

存在实数 $`\mu_2,\delta`$，使 $`\mu=\mu_0+\mu_2\varepsilon^2`$ 时有两条真实特征值分支

```math
 \lambda_\pm=-igs+\varepsilon^2\left(-ig\delta\ \pm
 \underbrace{\frac{gxyF}{2\sqrt{u(2-u)}}}_{C(\alpha)>0}\right)
 +O_\alpha(\varepsilon^4). \tag{2}
```

对每个充分小的非零实振幅，正号分支均有正实部。使特征方程成立的阈值可依赖于 $`\alpha`$ 和所选分支。

### 共振位置及重数

$`w`$ 严格递增，$`w(1)=1`$，$`w(2)=2/\sqrt{1+t^2}\lt 2`$，故唯一根在 $`(0,1)`$。由 $`\tanh`$ 严格递增，

```math
 u^2\lt x,\qquad (2-u)^2>y,\qquad
 u^2\lt x\lt L:=2-4u+u^2,\quad 0\lt u\lt 1/2. \tag{3}
```

特别地 $`x\lt 1/2`$，因为 $`w(q)/q`$ 在正半轴严格递减，从而 $`x\lt w(x)=u`$。该单调性来自 $`\tanh r-r\,\mathrm{sech}^2r>0`$，其左端在零点为零且导数为正。原文式 (25a) 中两波数为 $`-y,-x`$，两频率均为 $`gs`$。带符号的 $`w`$ 延拓严格递增，故碰撞条件没有第二组平移后的波数。

将扰动写成 $`(h,v/c_0)`$，记 $`R=\mathrm{diag}(1,c_0)`$，

```math
 H(\varepsilon,\mu)=(-ig)^{-1}R^{-1}\mathcal L_{\varepsilon,\mu}R,\qquad
 q=-(j+\mu),\qquad K(q)=\frac{\tanh(\alpha q)}{tq}
```

（零点连续延拓）。$`H_0=H(0,\mu_0)`$ 的第 $`j`$ 个块为

```math
 H_0(q)=q\begin{pmatrix}1&-1\\-K(q)&1\end{pmatrix},\qquad q\in x+\mathbb Z .
```

正 $`q`$ 的频率是 $`q\pm w(q)`$。加号支在 $`x`$ 取 $`s`$，减号支在 $`y`$ 取 $`s`$。减号支在 $`(0,1]`$ 非正，在 $`[1,\infty)`$ 严格递增，因为 $`w'(q)\lt w(q)/q\le1`$。负 $`q`$ 只需检查 $`q=-(1-x)`$，其最大频率 $`w(1-x)-(1-x)\lt x\lt s`$，其余均非正。故恰有两个共振方向。每个块的两个频率相异，碰撞半单。

按 $`n,m`$ 的顺序，取右向量 $`r_a,r_b`$ 与对偶行向量 $`\ell_a,\ell_b`$，其中

```math
 r_\rho=(1,\rho)^T,\quad \ell_\rho=(1,1/\rho)/2.
```

令 $`P`$ 在这两个模态分别为 $`r_\rho\ell_\rho`$，其余为零，$`Q=I-P`$。这是谱投影，未要求正交。

## 2 局部行波与谐波系数

取实偶 $`H^3_{\mathrm{per}}`$，也可取 Fourier 系数带权 $`\sum_j e^{\sigma|j|}|\hat f_j|\lt \infty`$ 的实偶 Banach 代数（固定 $`\sigma>0`$），后者直接给出空间解析性。写 $`d_c=c/c_0,\ U_S=u_S/c_0`$。由行波方程

```math
 U_S=d_c\,\eta/(1+\eta),\qquad
 G(\eta,d_c)=d_c^2\frac{\eta(2+\eta)}{2(1+\eta)^2}-K(D)\eta=0 .
```

此映射在 $`(0,1)`$ 附近解析。设 $`\eta=\varepsilon\cos\theta+f`$，$`f`$ 的基频为零。去除基频的方程对 $`f`$ 的导数为 $`1-K(D)`$ 在补空间的限制。$`K(0)>1=K(1)>K(2)`$ 以及单调性给出有界逆。因此可解析解出 $`f(\varepsilon,d_c)`$，且 $`f(0,d_c)=f_\varepsilon(0,d_c)=0`$。剩余余弦系数除以 $`\varepsilon`$ 后在零点解析延拓为 $`d_c^2-1`$，导数为 $`2`$，再用隐函数定理即得唯一局部分支。平移 $`\pi`$ 改变基频符号，唯一性给出 $`d_c`$ 为偶函数，背景在 $`\varepsilon\mapsto-\varepsilon`$ 下恰平移 $`\pi`$。两种空间的解由局部唯一性相符。

于是 $`d_c=1+O(\varepsilon^2)`$。令 $`E,V`$ 分别是 $`\eta,U_S`$ 的 $`\varepsilon^2 e^{2i\theta}`$ 系数。一次项均为 $`\varepsilon\cos\theta`$，故

```math
 V=E-1/4,\qquad V=K(2)E+1/8,\qquad
 E=\frac{3(1+t^2)}{8t^2}. \tag{4}
```

这里用的是复 Fourier 系数。二次项仅有零频和 $`\pm2`$，零频与速度修正进入对角元。

## 3 无限维约化与真实谱

令 $`X=H^1_{\mathrm{per}}(\mathbb T;\mathbb C^2),\ Y=L^2_{\mathrm{per}}(\mathbb T;\mathbb C^2)`$。$`H:X\to Y`$ 对 $`(\varepsilon,\mu)`$ 局部解析。乘积求导项由背景的 $`W^{1,\infty}`$ 控制，非局部项的符号为常数倍的 $`\tanh(\alpha(j+\mu))`$，在 $`|\mathrm{Im}\,\mu|\lt \pi/(4\alpha)`$ 上一致有界，Cauchy 估计给出算子范数解析性。

在 $`QX\to QY`$ 上 $`Q(s-H_0)Q`$ 可逆。事实上大 $`|q|`$ 时块行列式为 $`(s-q)^2-q^2K(q)=q^2+O_\alpha(|q|)`$，伴随矩阵各项为 $`O_\alpha(|q|)`$，逆块为 $`O_\alpha(1/|q|)`$，足以从 $`Y`$ 回到 $`X`$。有限多个小模态已在第 1 节排除其余共振。记逆为 $`G_0`$。由 Neumann 级数，$`\xi`$ 近 $`s`$ 且参数近基点时 $`G=[Q(\xi-H)Q]^{-1}:QY\to QX`$ 仍存在并解析。

将 $`H\psi=\xi\psi`$ 分块消元得到精确等价式

```math
 M=PHP+PHQGQHP,\qquad
 Mv=\xi v,\quad 0\ne v\in PX,\qquad
 \psi=v+GQHPv. \tag{5}
```

故所得特征函数 $`R\psi`$ 属于题设空间，且非零。$`M`$ 的矩阵用上述对偶基书写。实参数下 $`H`$ 的 Fourier 矩阵为实，因而基点各 Taylor 系数为实。平移 $`\pi`$ 与 $`P,Q`$ 交换，在 $`PX`$ 上为恒等（两模态都是偶数），由 (5) 知 $`M`$ 对 $`\varepsilon`$ 为偶函数。

写 $`H(\varepsilon,\mu_0)=H_0+\varepsilon H_1+\varepsilon^2H_2+\cdots`$。令 $`\mu=\mu_0+\nu\varepsilon^2,\ \xi=s+\varepsilon^2\zeta`$。由于 $`PH_0Q=QH_0P=0`$ 且 $`PH_1P=0`$，有

```math
 \frac{M-\xi I}{\varepsilon^2}
 =B+\nu\mathrm{diag}(d_n,d_m)-\zeta I+O_\alpha(\varepsilon^2),
 \qquad B=PH_2P+PH_1QG_0QH_1P. \tag{6}
```

左边按解析延拓理解，余项对有界的 $`\nu,\zeta`$ 局部一致。投影后的 $`\mu`$ 导数等于相应简单块特征值的导数（对特征方程求导再乘左向量），故

```math
 d_n=-1+w'(y),\qquad d_m=-1-w'(x),\qquad d_n-d_m>0 .
```

取 $`\mu_2=\nu=(B_{mm}-B_{nn})/(d_n-d_m)`$，$`\delta=B_{nn}+\nu d_n=B_{mm}+\nu d_m`$。若 $`B_{nm}B_{mn}\lt 0`$，则 (6) 的行列式在 $`\varepsilon=0`$ 有两个单根 $`\zeta_\pm=\delta\pm i\sqrt{-B_{nm}B_{mn}}`$。解析隐函数定理给出两支 $`\zeta_\pm(\varepsilon)=\zeta_\pm+O_\alpha(\varepsilon^2)`$，偶性来自局部唯一性。下面直接计算所需乘积。

## 4 两个非对角元的共同因子

在 Fourier 行 $`j`$、列 $`k`$ 上，令 $`q=-(j+\mu)`$。由原文式 (20) 的乘积求导直接得到

```math
 H_{jk}=q\begin{pmatrix}
 d_c\,\delta_{jk}-\widehat U_S(j-k)&-\delta_{jk}-\widehat\eta(j-k)\\
 -K(q)\delta_{jk}&d_c\,\delta_{jk}-\widehat U_S(j-k)
 \end{pmatrix}.
```

导数给出的是**输出**行的波数。因此一次换模的块为 $`-qT_1/2`$，二次直接换模的块为 $`-qT_2`$，其中

```math
 T_1=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 T_2=\begin{pmatrix}V&E\\0&V\end{pmatrix}.
```

从 $`x`$ 到 $`y`$ 或反向，连续两次换一个模态只能经过 $`z`$。记

```math
 d=(1-u)/z,\quad K_z=K(z),\quad D_z=K_z-d^2>0 .
```

最后一个不等式由 $`w(z)>1>1-u`$ 得出。于是

```math
 (sI-H_0(z))^{-1}=\frac{1}{zD_z}
 \begin{pmatrix}d&1\\K_z&d\end{pmatrix}.
```

故 (6) 中两种传递的总块均为 $`qW`$，其中

```math
 W=-T_2+\frac1{4D_z}
 \begin{pmatrix}d+K_z&1+2d+K_z\\K_z&d+K_z\end{pmatrix}.
```

两对角元相同，这使两个投影共享标量

```math
 F=(a+b)W_{11}+abW_{12}+W_{21},\qquad
 B_{nm}=\frac{yF}{2a},\qquad B_{mn}=\frac{xF}{2b}. \tag{7}
```

在原变量中，$`Rr_a,Rr_b`$ 是原文式 (29) 的两列，$`2\ell_aR^{-1},2\ell_bR^{-1}`$ 是式 (35) 的两个伴随向量对应的行。因为 $`g=\alpha c_0`$，两列的第二分量分别由 $`\omega_\alpha(-y)/(-\alpha y)=c_0a`$ 和 $`-\omega_\alpha(-x)/(-\alpha x)=c_0b`$ 确定。

实际上 $`\ell_a W r_b=F/(2a)`$，互换 $`a,b`$ 即得另一个。回到 $`\lambda=-ig\xi`$，将核方向系数取为 $`(1,\gamma_0)`$，二阶方程第一行是
$`2(\lambda_2+ig(B_{nn}+\nu d_n))+2ig B_{nm}\gamma_0=0`$，第二行同理。与原文式 (44a,b) 对照，$`\mathcal S_{2,j}=2gB_{jk}`$（$`k\ne j`$），得到 (1) 的等式部分。另有 $`\mathcal P_{2,j}=-gB_{jj}`$，相应群速度为 $`gd_j`$。因此第 3 节选出的 $`\mu_2`$ 正是原文式 (49) 的 $`\mu_{2,\ast}`$。改变第二个方向的尺度会使两个非对角元按互逆因子变化，乘积保持不变。

### 消去双曲函数

置 $`r=u^2/x,\ l=(2-u)^2/y,\ T=t^2`$。由双曲正切加法公式

```math
 l=\frac{2+(1+T)r}{1+T+2Tr},\qquad
 K_z=\frac{1+r}{z(1+Tr)} .
```

设 $`H_*=2x+3u^2-u^3,\ J=x(u^2-2u+2)+u^2`$，两者均正。第一式交叉相乘后的差为

```math
 l(1+T+2Tr)-2-(1+T)r
 =\frac{2[(1-u)H_*T-s^2]}{xy}.
```

故

```math
 T=\frac{s^2}{(1-u)H_*},\quad K_z=\frac{(1-u)H_*}{zJ},\quad
 D_z=\frac{2(1-u)s^2}{z^2J},\quad
 E=\frac{3[u^2(2-u)^2+xy]}{8s^2}.
```

代入 (7)，先将直接项和间接项写为

```math
 F=-(a+b)V-abE+
 \frac{(a+b)(d+K_z)+ab(1+2d+K_z)+K_z}{4D_z}.
```

通分得

```math
 \boxed{F=\frac{N(x,u)}{8x(1-u)(x+u)(x+2)}} . \tag{8}
```

其中

```math
\begin{aligned}
 B_0&=4u^4-16u^3+27u^2-28u+12,\\
 N(x,u)&=2(1-u)x^3+B_0x^2\\
 &\quad+(-8u^5+48u^4-92u^3+74u^2-24u)x\\
 &\quad+3u^6-26u^5+74u^4-76u^3+24u^2 .
\end{aligned}
```

所有除数的非零性均由 (3) 及上述正性保证。附带的 [精确恒等式检查](../verification/verify.py) 直接对两个投影分别通分。

## 5 全参数正性证书

令 $`h=1-2u>0`$。则 $`4B_0=h^4+4h^3+9h^2+22h+12>0`$。设

```math
 C_0=-14u^5+63u^4-92u^3+74u^2-24u,\qquad
 P_8=\sum_{j=0}^8 p_j h^{8-j}u^j ,
```


```math
 (p_0,\dots,p_8)=(576,7584,42300,130968,246068,286208,199959,76158,12096).
```

关键恒等式为

```math
\begin{aligned}
 4B_0N={}&4B_0\left[9u^4(L-x)+2(1-u)(x-u^2)^2(x+2u^2)\right]\\
          &+(2B_0x+C_0)^2+u^2hP_8.
\end{aligned}\tag{9}
```

可以直接展开核对。其构造是用 $`x^3-3u^4x+2u^6=(x-u^2)^2(x+2u^2)`$ 取出三次项，再减去 $`9u^4(L-x)`$，使剩余二次式在极限点 $`(x,u)=(1/4,1/2)`$ 具有重根。该二次式的一次项系数恰为 $`C_0`$，常数为
$`4u^7-10u^6+10u^5+56u^4-76u^3+24u^2`$。配方后，将负判别式除以 $`u^2h`$，按 $`h+2u=1`$ 齐次化即得 $`P_8`$。

由 (3)，(9) 右边各项非负，且 $`u^2hP_8>0`$。因此 $`N>0`$，进而 $`F>0`$。[Lean 定理 HPTBW.sign](../HPTBW/Instability/Quadratic/Sign.lean) 在任意线性有序域中验证了 (9) 及其对式 (1) 乘积符号的推论。

## 6 回到原问题

由于 $`a>0>b`$，(7) 给出 $`B_{nm}B_{mn}\lt 0`$。将它代回第 3 节的两个单根，恢复时间单位后便得 (2)。特别地，对每个固定 $`\alpha>0`$，再缩小局部振幅半径，使 $`\mu`$ 落在开区间 $`(-1/2,1/2)`$、余项实部的绝对值不超过 $`C(\alpha)\varepsilon^2/2`$，则

```math
 0\lt |\varepsilon|\lt \varepsilon_0(\alpha,S)
 \quad\Longrightarrow\quad
 \mathrm{Re}\,\lambda_+(\varepsilon)\ge
 \tfrac12 C(\alpha)\varepsilon^2>0,\qquad
 \lim_{\varepsilon\to0}\frac{\mathrm{Re}\,\lambda_+(\varepsilon)}{\varepsilon^2}
 =C(\alpha).
```

(5) 同时重建非零特征函数。因此对于每条题设小分支和全部充分小的非零实振幅，均存在增长的 Bloch 模态。原文式 (47) 中的平方根若取正号，则 $`|\mathcal S_2|=g^2xyF`$。结论适用于题设的 HPT–BW 模型和每个有限正水深参数。完整 Euler 自由表面问题的二阶换模矩阵需要另行计算。

---

**量级核对。** 以原文图 4 左图的 $`\alpha=1,\ \varepsilon=5\times10^{-4}`$ 为例，正根约为 $`0.2609087011`$，$`F\approx0.1958908203`$，$`C(1)\approx0.0710313096`$，故实部的二阶主项约为 $`1.776\times10^{-8}`$。这只用于核对时间尺度和 Fourier 归一化。

**核验范围。** 本文的公式编号独立于原论文。Lean 在指数加权 Fourier 空间构造特征向量，再用已验证的函数空间等价定理回到周期微分方程。主结论与双谱支的周期版本见 [Physical.lean](../HPTBW/Physical.lean)。这里的数值示例仅用于说明量级。各步所用的空间和假设见[原文逐项对照](Alignment.md)。
