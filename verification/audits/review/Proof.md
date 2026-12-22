# HPT–BW 小振幅行波的二阶高频谱失稳

**独立数学推导**　[审计报告](PROOF_AUDIT.md) · [论文原文](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=10) · [本次代数复算](evidence/algebra.py)

本文给出可脱离 Lean 阅读的证明。采用论文式 (8) 的时间单位。先用解析隐函数定理确定所有局部小波，再在固定算子定义域上消去非共振模态。有限维矩阵来自无限维方程的精确消元。下文另说明这种写法与 Lean 所用的逐行除法如何相接。

## 1　问题和精确结论

任取 $`\kappa,h_0>0`$，设 $`\alpha=\kappa h_0`$。空间变量为 $`\theta\in\mathbb T=\mathbb R/(2\pi\mathbb Z)`$。令 $`D=-i\partial_\theta`$，并记

```math
 \widehat f_j=\frac1{2\pi}\int_{-\pi}^{\pi} f(\theta)e^{-ij\theta}\,d\theta,\qquad
 k(q)=\frac{\tanh(\alpha q)}{\alpha q},\quad k(0)=1,\quad K_\alpha=k(D).
```

把独立时间变量记作 $`\tau`$。论文的无量纲方程写为

```math
 \alpha^{-1}\eta_\tau=(c\eta-u-\eta u)',\qquad
 \alpha^{-1}u_\tau=(cu-u^2/2-K_\alpha\eta)' .
```

撇号表示空间导数。定常时两通量为常数，指定二者的平均值均为零，便得到

```math
 c\eta=u+\eta u,\qquad cu=K_\alpha\eta+u^2/2. \tag{1}
```

反向微分也成立，乘子与空间导数可交换。考虑光滑实偶的周期解，满足 $`2\widehat\eta_1=\varepsilon`$，$`\eta,u`$ 在一致范数下趋零，$`c\to c_0=\sqrt{\tanh\alpha/\alpha}>0`$。取零振幅值 $`(0,0,c_0)`$。余弦基频精确为 $`\varepsilon`$，当 $`\varepsilon\ne0`$ 时波非常数，任何周期 $`l`$ 都须满足 $`e^{il}=1`$，故基本周期为 $`2\pi`$。

**定理。** 这样的局部分支存在。存在只依赖 $`\alpha`$ 的 $`\mu_0\in(-1/2,0)`$、实数 $`\nu,\delta`$、$`\lambda_0\in i\mathbb R\setminus\{0\}`$ 和 $`C>0`$。对每一条上述分支，所有充分小的正负非零 $`\varepsilon`$，在 $`\mu=\mu_0+\nu\varepsilon^2`$ 的 Bloch 问题中有两个非零特征向量，对应

```math
 \lambda_\pm=\lambda_0+\varepsilon^2(-ig\delta\pm C)+O_\alpha(\varepsilon^4),
 \qquad g=\alpha c_0 .
 \tag{2}
```

此处 $`g`$ 仅为正的时间缩放因子，区别于原论文的有量纲重力加速度。碰撞的模态为 $`n=-2,m=0`$，标签分别为 $`+1,-1`$。特别地 $`\mathrm{Re}\,\lambda_+\ge C\varepsilon^2/2>0`$ 且 $`|\lambda_+|>|\lambda_0|/2`$。下文的复展开比待审主声明单独写出的实部极限更强。所有局部估计先固定 $`\alpha`$，将任意给定分支识别为同一个局部解时允许再缩小邻域。

## 2　小波的存在、唯一性和振幅

令 $`t=\tanh\alpha`$，$`U=u/c_0`$，$`d_c=c/c_0`$，$`K(q)=k(q)/c_0^2`$，故 $`K(q)=\tanh(\alpha q)/(tq)`$，$`K(0)=\alpha/t`$。下文 $`K`$ 与 $`K_\alpha`$ 有此固定倍数差。

**为什么一致小已经足够。** 对光滑解，式 (1) 求导给出

```math
 (c-u)u'=K_\alpha\eta',\qquad (c-u)\eta'=(1+\eta)u'.
```

足够小时 $`c-u\ge c_0/2`$ 且 $`\|\eta\|_\infty\le1`$。取归一化测度下的范数。由于 $`|j k(j)|\le1/\alpha`$，Parseval 给出

```math
 \|u'\|_2\le\frac{2}{\alpha c_0}\|\eta\|_2,\qquad
 \|\eta'\|_2\le\frac4{c_0}\|u'\|_2 .
```

所以两个剖面均在 $`H^1`$ 趋零。Cauchy–Schwarz 不等式给出

```math
 \sum_j|\widehat f_j|\le
 \left(\sum_j(1+j^2)^{-1}\right)^{1/2}
 \left(\|f\|_2^2+\|f'\|_2^2\right)^{1/2}.
 \tag{3}
```

这一步排除了小振幅伴随任意大高频尾部而逃离局部唯一域的可能。反向一致范数至多为绝对系数和。

**构造分支。** 在实偶 Fourier 代数 $`A_\sigma`$ 上取范数 $`\sum_j e^{\sigma|j|}|\widehat f_j|`$，先取 $`\sigma=0`$，再取 $`\log 2`$。权重次乘，绝对卷积估计使它成为 Banach 代数。$`1+\eta`$ 在单位球附近可用几何级数求逆。由第一行消去 $`U`$ 后，式 (1) 等价于

```math
 U=\frac{d_c\eta}{1+\eta},\qquad
 G(\eta,d_c)=d_c^2\frac{\eta(2+\eta)}{2(1+\eta)^2}-K(D)\eta=0.
```

写 $`\eta=\varepsilon\cos\theta+f`$，其中 $`f`$ 无基频。以 $`\Pi`$ 表示取基频的投影。方程 $`(1-\Pi)G=0`$ 在 $`(f,\varepsilon,d_c)=(0,0,1)`$ 对 $`f`$ 的导数是 $`1-K(D)`$ 在补空间的限制。函数 $`\tanh r/r`$ 在 $`r>0`$ 严格递减，因为 $`\tanh r-r\,\mathrm{sech}^2r`$ 在零点为零且导数严格正。故

```math
 K(0)>1=K(1)>K(2)\ge K(j)>0\quad(|j|\ge2).
```

逆乘子在两个空间均有界。解析隐函数定理给出唯一的小解 $`f(\varepsilon,d_c)`$。由零解与基频投影，$`f(0,d_c)=\partial_\varepsilon f(0,d_c)=0`$。剩余余弦系数除以 $`\varepsilon`$ 后在零点解析延拓，取值为 $`d_c^2-1`$，对 $`d_c`$ 的导数在 1 为 2。再次用隐函数定理，得到唯一的非零小振幅解在零点的解析延拓。两次构造由 $`A_{\log 2}\subset A_0`$ 及唯一性相符，故解实际上空间解析。式 (3) 使每条题设分支在自身的某个邻域内与该解相同。这里没有预设给定分支对振幅可微。

平移 $`\pi`$ 保持偶性并改变基频符号。唯一性使 $`d_c`$ 为偶函数，负振幅剖面为正振幅剖面的平移。于是

```math
 \eta=\varepsilon\cos\theta+\varepsilon^2\eta_2+O(\varepsilon^3),\quad
 U=\varepsilon\cos\theta+\varepsilon^2 U_2+O(\varepsilon^3),\quad
 d_c=1+O(\varepsilon^2).
```

二阶非线性由 $`\cos^2\theta`$ 产生，只含 $`0,\pm2`$。第一谐波由归一化和两方程确定为零。记 $`E=\widehat{\eta_2}_2`$，$`V=\widehat{U_2}_2`$。因 $`\widehat{\cos^2\theta}_2=1/4`$ 且 $`K(2)=1/(1+t^2)`$，

```math
 V=E-\tfrac14=K(2)E+\tfrac18,\qquad E=\frac{3(1+t^2)}{8t^2}.
 \tag{4}
```

零模态并未丢弃。它和二阶波速只进入稍后矩阵的对角元。

## 3　从通量到谱问题

在两通量上取扰动 $`e^{i\mu\theta}(h,r)`$ 的一阶变分。局部乘积的导数是 $`uh+\eta r`$ 与 $`ur`$，移去相位后空间微分变成 $`\mathcal D_\mu=\partial_\theta+i\mu`$。非局部项按论文的实频率乘子作用，每一模态 $`e^{i(j+\mu)\theta}`$ 上取 $`k(j+\mu)`$。得到

```math
 \mathcal L_{\varepsilon,\mu}\binom h r =
 \binom{\alpha \mathcal D_\mu((c-u)h-(1+\eta)r)}
 {\alpha \mathcal D_\mu((c-u)r)-i\tanh(\alpha(D+\mu))h}.
 \tag{5}
```

这是论文 (20) 的散度写法。$`q=0`$ 时 $`\alpha q k(q)=\tanh(\alpha q)=0`$ 仍成立。特别是第一行展开后有 $`-u'h-\eta'r`$。若让导数只作用在扰动上，就会漏掉这两项。

**定义域的两个方向。** 对 $`f,g\in L^2`$，弱导数 $`f'=g`$ 指每个周期 $`C^1`$ 测试函数 $`\phi`$ 均有 $`\langle\phi,g\rangle=-\langle\phi',f\rangle`$，内积第一槽共轭。取单一模态得到 $`\widehat g_j=ij\widehat f_j`$。反向对任意测试函数用 Parseval 与 Cauchy–Schwarz 求和即得分部积分等式。Riesz–Fischer 定理于是给出 $`H^1`$ 与加权平方和的双射，式 (3) 又给出唯一连续代表。对 $`C^1`$ 系数与 $`H^1`$ 扰动的弱乘积法则由把系数的共轭乘入测试函数得到。式 (3) 允许绝对卷积，乘积求导使用输出指标 $`j`$，导数级数在 $`L^2`$ 中解释。由此 (5) 与每个整数模态上的方程双向等价，非零性由 Fourier 唯一性保留。

令 $`R=\mathrm{diag}(1,c_0)`$，$`H=(-ig)^{-1}R^{-1}\mathcal L_{\varepsilon,\mu}R`$，$`\lambda=-ig\xi`$，从此定义 $`q=-(j+\mu)`$。在第 $`j`$ 行、第 $`k`$ 列，矩阵为

```math
 H_{jk}=q
 \begin{pmatrix}
 d_c\delta_{jk}-\widehat U_{j-k}&-\delta_{jk}-\widehat\eta_{j-k}\\
 -K(q)\delta_{jk}&d_c\delta_{jk}-\widehat U_{j-k}
 \end{pmatrix}.
 \tag{6}
```

从 (5) 到 (6) 有两次易错的符号变化，分别来自 $`q=-(j+\mu)`$ 和除以 $`-ig`$。恢复原时间时 $`\mathrm{Re}\,\lambda=g\mathrm{Im}\,\xi`$。

## 4　找准碰撞，排除第三个共振方向

定义 $`w(q)=\sqrt{q\tanh(\alpha q)/t}`$，此处仅取 $`q\ge0`$。它严格递增，$`w(1)=1`$，$`w(2)=2/\sqrt{1+t^2}\lt 2`$。故 $`w(x)+w(x+2)=2`$ 有且仅有一个正根，且 $`0\lt x\lt 1`$。下文为简化有理式，**标量** $`u=w(x)`$ 取代此前的背景速度记号，背景仍用 $`U`$ 表示。置

```math
 y=x+2,\quad z=x+1,\quad s=x+u,\qquad
 a=(2-u)/y,\quad b=-u/x .
```

双曲正切严格递增给出 $`u^2\lt x`$ 与 $`(2-u)^2>y`$。又因 $`w(q)/q`$ 严格递减，$`u>x`$。所以

```math
 u^2\lt x\lt L:=2-4u+u^2,\qquad 0\lt x\lt u\lt \tfrac12 .
 \tag{7}
```

令 $`\mu_0=-x`$，$`\lambda_0=-igs`$。在振幅零、$`\mu=\mu_0`$ 时，第 $`j`$ 块为

```math
 H_0(q)=q\begin{pmatrix}1&-1\\-K(q)&1\end{pmatrix},
 \qquad q=x-j .
```

两个特征值为 $`q\pm w(|q|)`$。$`q=x`$ 的加号和 $`q=y`$ 的减号均给出 $`s`$。对正 $`q`$，加号支严格递增，减号支在 $`(0,1]`$ 非正，在 $`[1,\infty)`$ 严格递增，因为 $`w'(q)\lt w(q)/q\le1`$。对负 $`q`$，若 $`|q|\ge1`$，两个值皆非正。其余只剩 $`q=x-1`$，最大值 $`w(1-x)-(1-x)\lt x\lt s`$。每个块两根相异，因此碰撞恰为半单二重。

用论文的有符号频率 $`\omega(k)=\mathrm{sgn}(k)\sqrt{\alpha k\tanh(\alpha k)}`$ 和 $`\Omega_\sigma(k)=-gk+\sigma\omega(k)`$，有 $`\Omega_+(-y)=g(y-w(y))=gs`$ 及 $`\Omega_-(-x)=g(x+w(x))=gs`$。这给出 $`(n,m)=(-2,0)`$ 和 $`m-n=2`$。若另一对波数相差 2 且同样碰撞，则 $`\omega(k)+\omega(k+2)=-2g`$，其左端严格递增，故只能是这一对。这里的高频指谱点在极限中远离原点。

在 $`n,m`$ 两个模态上依次选

```math
 r_\rho=(1,\rho)^T,\qquad \ell_\rho=\tfrac12(1,1/\rho),\qquad \rho=a,b .
```

由 $`K(y)=a^2,K(x)=b^2`$ 可验 $`H_0r_\rho=sr_\rho`$、$`\ell_\rho H_0=s\ell_\rho`$、$`\ell_\rho r_\rho=1`$，均理解为对应频率块。令 $`P`$ 在两块上为 $`r_\rho\ell_\rho`$，其余为零，$`Q=1-P`$。这是与 $`H_0`$ 交换的有界投影，不要求正交。

## 5　精确消元与二阶矩阵

取 $`X=(H^1_{\rm per})^2`$，$`Y=(L^2_{\rm per})^2`$。式 (6) 作为 $`X\to Y`$ 的有界算子族在基点附近解析。事实上指数权控制背景及一阶导数的一致范数，乘积求导连续。移频非局部符号 $`\tanh(\alpha(j+\mu))`$ 在 $`|\mathrm{Im}\,\mu|\lt \pi/(4\alpha)`$ 一致有界，在更小圆盘上由 Cauchy 估计得到算子范数收敛的幂级数。

在 $`QX\to QY`$ 上，$`Q(s-H_0)Q`$ 有有界逆 $`G_0`$。对大 $`|q|`$，其块行列式为 $`(s-q)^2-q^2K(q)=q^2+O_\alpha(|q|)`$，伴随矩阵为 $`O_\alpha(|q|)`$。逆块为 $`O_\alpha(1/|q|)`$，正好补回一阶导数。有限多个剩余块由第 4 节排除零特征值，共振块只保留另一个方向。由 Neumann 级数，$`\xi`$ 近 $`s`$，$`\mu`$ 近 $`\mu_0`$ 且振幅小时，逆 $`G=[Q(\xi-H)Q]^{-1}:QY\to QX`$ 仍存在且解析。

将 $`\psi=v+w`$ 分成 $`P,Q`$ 两部分。补方程给出 $`w=GQHPv`$，代回得到

```math
 Mv=\xi v,\qquad M=PHP+PHQGQHP,\qquad
 \psi=v+GQHPv .
 \tag{8}
```

若 $`v=0`$ 则 $`w=0`$，反向若 $`v\ne0`$ 则重建后 $`P\psi=v\ne0`$。因此没有把不可提升的近似向量当成特征函数。

写 $`H(\varepsilon,\mu_0)=H_0+\varepsilon H_1+\varepsilon^2H_2+\cdots`$，取 $`\mu=\mu_0+\nu\varepsilon^2`$，$`\xi=s+\varepsilon^2\zeta`$。$`H_1`$ 只换相邻模式，故 $`PH_1P=0`$。基点两交叉块均为零。平移 $`\pi`$ 在两共振方向上均为恒等，且与 $`P,Q`$ 交换，故 $`M`$ 关于 $`\varepsilon`$ 为偶函数。由 (8) 直接展开得

```math
 \frac{M-\xi I}{\varepsilon^2}
 =B+\nu\mathrm{diag}(d_n,d_m)-\zeta I+O_\alpha(\varepsilon^2),
 \qquad B=PH_2P+PH_1QG_0QH_1P .
 \tag{9}
```

左边在零点解析延拓，余项在固定有限的 $`\nu,\zeta`$ 邻域内一致。$`B`$ 的各项在 Fourier 坐标中均为实。$`\mu`$ 导数不换模态，左乘对偶向量后等于相应简单块特征值的导数，因此

```math
 d_n=-1+w'(y),\qquad d_m=-1-w'(x),\qquad d_n-d_m>0.
```

选 $`\nu=(B_{mm}-B_{nn})/(d_n-d_m)`$，则两对角修正同为 $`\delta=B_{nn}+\nu d_n`$。只需证明 $`B_{nm}B_{mn}\lt 0`$。

**与源码中除以输出波数的写法对照。** 在此邻域 $`x-\nu\varepsilon^2\in(0,1)`$，故 $`q_j=x-j-\nu\varepsilon^2`$ 对所有整数 $`j`$ 非零，且在足够小的邻域一致离零。把 $`\xi-H`$ 的各行除以 $`q_j`$ 得 $`T+\varepsilon N+\varepsilon^2M_2`$。在指数权绝对和空间中，基点非共振块的除后逆为 $`q_j(s-H_0(q_j))^{-1}`$，由上面的估计一致有界。在两个共振块以 $`P`$ 补上核方向，$`T+P`$ 可逆。令 $`\mathcal V`$ 插入两右向量，$`\mathcal J`$ 读取对偶坐标，$`P=\mathcal V\mathcal J`$。于是 $`\mathcal JN\mathcal V=0`$，一阶补修正为 $`-(T+P)^{-1}N\mathcal V`$。二阶主行正是

```math
 -\mathrm{diag}(y,x)\mathcal J
 \big[M_2(0,\zeta)\mathcal V-N(T+P)^{-1}N\mathcal V\big] .
```

负号将 $`\xi-H`$ 改回 $`H-\xi`$。分母漂移贡献中乘基点残差的部分作用在 $`\mathcal V`$ 上为零，剩下的就是 (9) 的极限矩阵。除法没有丢掉整数零模态。源码用稳定化后的补块逆恢复所有模态，最终乘回 $`igq_jR`$ 得原方程残差。此对照不要求每个 $`H^1`$ 元素都具有指数衰减。

## 6　重新计算耦合强度

由 (4)、(6)，一次换模和相差二的直接二次换模分别为 $`-qT_1/2`$ 与 $`-qT_2`$，其中

```math
 T_1=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 T_2=\begin{pmatrix}V&E\\0&V\end{pmatrix}.
```

两次各换一阶只能经过 $`j=-1`$，其 $`q=z`$。令 $`d=(1-u)/z`$，$`K_z=K(z)`$，$`D_z=K_z-d^2`$。由 $`w(z)>1>1-u`$ 可知 $`D_z>0`$。因为 $`s-z=-zd`$，直接求逆给出

```math
 (sI-H_0(z))^{-1}=\frac1{zD_z}
 \begin{pmatrix}d&1\\K_z&d\end{pmatrix}.
```

从任一共振模态到另一个的二阶总块为

```math
 -qT_2+\tfrac{qz}{4}T_1(sI-H_0(z))^{-1}T_1=qW,\qquad
 W=-T_2+\frac1{4D_z}
 \begin{pmatrix}d+K_z&1+2d+K_z\\K_z&d+K_z\end{pmatrix}.
```

两对角元相同。令 $`F=(a+b)W_{11}+abW_{12}+W_{21}`$。由 $`\ell_aWr_b=F/(2a)`$ 和 $`\ell_bWr_a=F/(2b)`$，

```math
 B_{nm}=\frac{yF}{2a},\qquad B_{mn}=\frac{xF}{2b},\qquad
 B_{nm}B_{mn}=-\frac{x^2y^2 F^2}{4u(2-u)} .
 \tag{10}
```

相反符号由 $`a>0>b`$ 给出，尚需排除直接项与间接项完全抵消。

## 7　全正水深上的严格符号

令 $`r=u^2/x`$，$`l=(2-u)^2/y`$，$`T=t^2`$。由 $`w(x)=u,w(y)=2-u`$ 以及两次双曲正切加法公式，

```math
 l=\frac{2+(1+T)r}{1+T+2Tr},\qquad K_z=\frac{1+r}{z(1+Tr)} .
```

置 $`H_*=2x+3u^2-u^3`$，$`J=x(u^2-2u+2)+u^2`$。二者均正。第一式通分得到

```math
 l(1+T+2Tr)-2-(1+T)r
 =\frac{2[(1-u)H_*T-s^2]}{xy}=0.
```

代入 $`K_z,D_z,E`$ 得

```math
 T=\frac{s^2}{(1-u)H_*},\quad K_z=\frac{(1-u)H_*}{zJ},
 \quad D_z=\frac{2(1-u)s^2}{z^2J},\quad
 E=\frac{3[u^2(2-u)^2+xy]}{8s^2}.
```

于是

```math
 \begin{aligned}
 F&=-(a+b)V-abE+
 \frac{(a+b)(d+K_z)+ab(1+2d+K_z)+K_z}{4D_z}\\
 &=\frac{N}{8x(1-u)(x+u)(x+2)},\\
 B_0&=4u^4-16u^3+27u^2-28u+12,\\
 N&=2(1-u)x^3+B_0x^2\\
 &\quad+(-8u^5+48u^4-92u^3+74u^2-24u)x\\
 &\quad+3u^6-26u^5+74u^4-76u^3+24u^2.
 \end{aligned}
```

为了核实符号，取 $`h=1-2u>0`$。注意 $`4B_0=h^4+4h^3+9h^2+22h+12>0`$。从 $`N`$ 中减去 $`9u^4(L-x)+2(1-u)(x-u^2)^2(x+2u^2)`$，所得关于 $`x`$ 的二次式首项系数为 $`B_0`$，线性项系数为 $`c_*=-14u^5+63u^4-92u^3+74u^2-24u`$。配方后直接展开可核对

```math
 \begin{aligned}
 4B_0N={}&4B_0\left[9u^4(L-x)+2(1-u)(x-u^2)^2(x+2u^2)\right]\\
 &+(2B_0x+c_*)^2+u^2 h\sum_{j=0}^8 p_j h^{8-j}u^j,\\
 (p_0,\ldots,p_4)={}&(576,7584,42300,130968,246068),\\
 (p_5,\ldots,p_8)={}&(286208,199959,76158,12096).
 \end{aligned}
 \tag{11}
```

式 (7) 保证方括号非负，末项严格正。全部分母非零，故 $`N>0`$、$`F>0`$。这排除了任一有限正 $`\alpha`$ 上的精确抵消，无需在水深上抽样。附带的[代数记录](evidence/algebra.txt)是从左右投影重新求出分子，再由判别式提取系数的交叉核验。

## 8　特征值、真实扰动和增长

式 (9) 在 $`\varepsilon=0`$ 的行列式是 $`(\delta-\zeta)^2-B_{nm}B_{mn}`$。由 (10) 和 (11)，有两个简单根

```math
 \zeta_\pm(0)=\delta\pm i\sqrt{-B_{nm}B_{mn}} .
```

行列式对 $`\zeta`$ 的导数 $`2(\zeta-\delta)`$ 在根处非零。解析隐函数定理给出真实的复特征值曲线。由偶性和各根的局部唯一性，$`\zeta_\pm(\varepsilon)=\zeta_\pm(0)+O_\alpha(\varepsilon^2)`$。对实振幅，矩阵在 Fourier 坐标下具有实系数，故两支互为复共轭，换回 $`\lambda`$ 便互为负共轭。极限矩阵两非对角元都非零，取第一坐标为 1 就能从第一行解出第二坐标，极限为 $`(\zeta_\pm(0)-\delta)/B_{nm}\ne0`$。因此两模态均实际参与分裂。式 (8) 将它们恢复为原问题的非零 $`H^1`$ 特征函数。

乘回 $`-ig`$ 即得到 (2)，其中

```math
 C=g\sqrt{-B_{nm}B_{mn}}=\frac{gxyF}{2\sqrt{u(2-u)}}>0,\qquad
 \lim_{\varepsilon\to0,\ \varepsilon\ne0}
 \frac{\mathrm{Re}\,\lambda_+}{\varepsilon^2}=C .
```

由于 $`\mu_0`$ 严格位于区间内部，$`\lambda_0\ne0`$，可同时取足够小的振幅保证 $`|\mu|\lt 1/2`$、$`|\lambda_+|>|\lambda_0|/2`$ 和 $`\mathrm{Re}\,\lambda_+\ge C\varepsilon^2/2`$。对任一固定 $`\alpha`$ 两个符号的非零小振幅均成立。

**有界且光滑的实线扰动。** 设 $`(h,r)`$ 是正增长特征函数。由 (5)，两行一阶导数的系数矩阵为

```math
 \alpha\begin{pmatrix}c-u_S&-(1+\eta_S)\\0&c-u_S\end{pmatrix}.
```

它有光滑有界的逆。其余项包括一个在每个 $`H^k`$ 上有界的双曲正切乘子。故若 $`(h,r)\in H^k`$，方程给出 $`(h',r')\in H^k`$。从 $`k=1`$ 归纳，周期向量光滑。这里 $`u_S`$ 是原速度剖面。$`e^{\lambda_+\tau}e^{i\mu\theta}(h,r)`$ 在每个固定时刻空间有界，逐项移频可由光滑性保证。代入 (5) 就是线性化解，其周期包络的两个一致范数之和乘上 $`e^{\tau\mathrm{Re}\,\lambda_+}`$。实系数方程允许取实部或虚部。更具体地，取非零分量的一点，平移整数个周期产生相位 $`2\pi\mu`$ 的倍数。因 $`\mu`$ 近 $`\mu_0\in(-1/2,0)`$，平移零次与一次所得两条投影方向不平行，任意时间相位下至少一条实投影的模有固定正下界乘以该分量的模。故也能得到实值有界空间扰动的指数增长。按论文第 3 节判据，结论成立。

## 9　方向和结论的边界

按论文附录 B 的右行约定，上述已经证明第 4 节的存在性猜想。若把负速度方向也计入，取 $`(\eta_S,u_S,c)\mapsto(\eta_S,-u_S,-c)`$，$`J_0=\mathrm{diag}(1,-1)`$。由 (1)、(5) 逐行可验新旧算子满足 $`\mathcal L_{\rm left}J_0=-J_0\mathcal L_{\rm right}`$。把右行的衰减支 $`\lambda_-`$ 送到 $`-\lambda_-`$ 即得左行增长支。两模态编号不变，色散标签交换，基频振幅不变。这是纸笔推论。

同样，若将漂移系数改为 $`\nu+\beta`$，式 (9) 在零振幅的两根虚部大小为 $`\sqrt{-B_{nm}B_{mn}-\beta^2(d_n-d_m)^2/4}`$，只要根号内严格正，简单根论证仍成立。故存在一段内部漂移产生失稳。此补充说明并未求出精确端点或整个谱岛，主结论仅需 $`\beta=0`$。证明不使用作者补充软件中的有符号系数，也不声称非线性失稳。
