# P3 核对结果 · 临界零点与五阶反例

本页保存最初的核对过程。临界根局部唯一性与笔记符号的 Lean 证明见[补充说明](P3Signed.md)及[原频率代入](../HPTBW/Certificates/Cubic/P3Original.lean)。

**结论。** 在 Creedon、Deconinck 与 Trichtchenko（2021）采用的双零积分常数、正波速实偶 Stokes 波上，论文图 6 所指的三阶零点就是五阶定理固定的水深。此处存在实部为正的 $p=3$ Bloch 特征值，反驳第 5 节式 (53) 后关于更高阶仍无失稳的猜想。三阶耦合消失、四阶无实部修正与五阶增长相容。

[原文第 12 页](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=12) · [附录 C 第 23–24 页](https://depts.washington.edu/bdecon/papers/pdfs/BWbubbles.pdf#page=23) · [论文指定的 Zenodo v1.0](https://doi.org/10.5281/zenodo.4637882) · [Lean 定理](../HPTBW/P3Correspondence.lean) · [五阶证明](P3.md)

## 1. 两种记号对应同一次碰撞

取 $a=\alpha>0$， $c_0^2=\tanh(a)/a$， $g=ac_0$， $w(q)=\sqrt{q\tanh(aq)/\tanh(a)}$。取 $x\in(0,1)$ 满足 $w(x)+w(x+3)=3$， $s=x+w(x)$， $q_i=x+i$。对正 $q$， $w(q)$ 严格递增，故 $x$ 唯一，见 [loc_spec 与 rising](../HPTBW/Certificates/Cubic/P3Location.lean)。在下文核对的水深区间内， $0.81375<x<0.81381$。

| 对应项 | 原文 | 项目 |
|---|---|---|
| 行波与振幅 | (11)–(13)，Remark 1 | $I_1=I_2=0$， $\varepsilon=2\widehat\eta(1)$ |
| 碰撞 | (21)–(24)， $m-n=3$ | $n=-4,m=-1,\mu_0=1-x$， $n+\mu_0=-q_3,m+\mu_0=-q_0$ |
| 有符号频率 | $\omega_j=\omega_a(j+\mu_0)$ | $\omega_n=-g w(q_3),\ \omega_m=-g w(q_0)$， $\lambda_0=-igs\ne0$ |
| 谱问题 | (19)–(20)，第 5 页的判据 | [Physical.Eigen](../HPTBW/PhysicalSpace/PhysicalPDE.lean)，周期 $H^1$ 非零向量，同一时间单位 |

[Third](../HPTBW/Certificates/Cubic/P3Modes.lean) 核查两支色散关系和第一布里渊区。水深先固定，Bloch 指数随振幅调整。

## 2. 从两条可解性条件直接推导

令 $r_i=1-s/q_i$， $K_i=w(q_i)^2/q_i^2$， $D_i=K_i-r_i^2$。则 $r_0=-w(x)/x<0$， $r_3=w(x+3)/(x+3)>0$。中间两个 $D_i$ 均非零。事实上 $q_i+w(q_i)>s$ 且 $q_i-w(q_i)<s$，后者用 $q_i>1$ 上 $w'(q_i)\le w(q_i)/q_i<1$ 和 $q_3-w(q_3)=s$。故 $D_i>0$。

第 $j$ 阶行波中频率 $j$ 的复 Fourier 系数记作 $H_j,V_j$，分别对应 $\eta,u/c_0$。令 $k_j=\tanh(ja)/(j\tanh a)=C_j^2/c_0^2$。由 (11) 或附录 A 的 (A1)–(A5)，

$$
H_1=V_1=1/2,\quad H_2=\frac3{8(1-k_2)},\quad H_3=\frac{5+4k_2}{16(1-k_2)(1-k_3)},\quad
V_2=H_2-1/4,\quad V_3=H_3-H_2+1/8 .
$$

行波在第 $j$ 阶至多移动 $j$ 个模态。这可由 (11) 的卷积逐阶归纳，前三阶也见附录 A。三阶跨越三格必须每次都取同向最大位移。因此均值、波速修正、谱中心漂移、Bloch 指数修正及高阶齐次自由项都不能改变这两条跨模态系数。用 $c(\varepsilon)$ 代替 $c_0$ 归一化速度的差异同样消耗阶数而不移动模态。

沿 $i_0,\ldots,i_3=(0,1,2,3)$ 或反序，起点为 $(h_0,v_0)=(1,r_{i_0})$，速度分量已除以 $c_0$。按走过的步数 $j=1,2,3$ 定义

$$
F_j=\sum_{d=0}^{j-1}(V_{j-d}h_d+H_{j-d}v_d),\quad
P_j=\sum_{d=0}^{j-1}V_{j-d}v_d,\qquad R_j=r_{i_j}F_j+P_j .
$$

由 (20)，在输出波数 $-q_i$ 上，将速度行除以 $c_0$，再把 $\lambda-L$ 除以 $igq_i$，两行变成 $r_i h_j-v_j-F_j$ 与 $-K_i h_j+r_i v_j-P_j$。中间两步取 $h_j=-R_j/D_{i_j}$， $v_j=r_{i_j}h_j-F_j$。两方向的 $R_3$ 相等且为 $b_3$，见 [reciprocity、rows](../HPTBW/P3Correspondence.lean) 与 [offdiag](../HPTBW/Instability/Quintic/FiveMatch.lean)。

终点左向量由 (35) 得 $(1,1/r_i)$，与右向量配对为 2。将 $-igq_i(F_3+P_3/r_i)$ 中的 $i$ 提出，按 (A28a,b) 读取系数，得到

$$
S_{3,n}=-\frac{g(x+3)^2}{w(x+3)}b_3,\qquad
S_{3,m}=\frac{gx^2}{w(x)}b_3 .
$$

无须除以 $b_3$、 $\lambda_3$ 或未知混合系数。两式代入 (A29)，即 $S_{3,n}S_{3,m}=-\mathcal S_3^2/(\omega_m\omega_n)$，得到

$$
\mathcal S_3^2=\big[g^2x(x+3)b_3\big]^2,\qquad
\boxed{\mathcal S_3=0\iff b_3=0}.
$$

因子 $g^2x(x+3)>0$。这一步由 Lean 的 signed、square、zero_iff 检查，完全不需要选择平方根的符号。

## 3. 原始补充文件的独立检查

Zenodo 压缩包 MD5 为 9e7e09435863c0ed922e756719b84cf1。解出的 hptbw_isolap3.nb 与 [GitHub 固定版本](https://github.com/rpac5130/hptbw_isola/blob/334db95b7e31ec7c14bc6151788c3305c235981a/hptbw_isolap3.nb#L15112-L15982) 逐字节一致。SHA-256 见[符号记录](../verification/evidence/cdt-symbolic.txt)。

[核对程序](../verification/p3_cdt.py) 直接解析归档内三个已保存的 Output 单元，分别为第 12722–13066、13332–14070、15112–15982 行。前两式保留的一阶列向量分别代入从 $m$ 至 $m-1$ 及从 $n$ 至 $n+1$ 的第一步，速度分量乘回 $c_0$。保持 $H_2,H_3,V_2,V_3$ 独立，用碰撞关系消去 $w(x+3)$，将三条表达式与上述递推通分，差的分子全部为零。第三个输出给出**正号**

$$
\mathcal S_3=g^2x(x+3)b_3 .
$$

再代入附录 A，按双曲正切加法公式核对 [b3Core](../HPTBW/Certificates/Cubic/P3Formula.lean) 中参与结果的运算。分母除常数外只涉及正尺度、正波数、非零端点频率、两个中间色散间隙、正的双曲正切加法分母及 $1-k_j>0$。后者来自 $\tanh z/z$ 在正轴严格递减。笔记中的成对线性频率分母之积为 $-g^2 q_i^2 D_i$。原式和通分步骤在临界点均有效。未依赖 PowerExpand 选根的合法性，也未运行整本 Mathematica。

### 原文与注释中的差异

* (A26) 右下角印作 $+u_3'$。由 (20) 的 $-\partial_x(u_S v)$ 得 $-u_3'$，笔记第 10224–10232 行也使用负号。以上按 (20) 和保存的输出核对。
* 笔记第 15989–16136 行为注释。其 $N_{2,2}$ 用 $3/4$，与 (A2)–(A3b) 中 $2N_{2,2}\cos(2x)$ 对应的 $3/8$ 相差一倍。末尾还把 $C_j$ 替成了 (A1) 的 $C_j^2$。按注释同时代入，在认证零点处得到 $8.95159\ldots$，见[对照试验](../verification/evidence/cdt-isolation.txt)。本结论使用论文附录 A 与保存的符号式，未假定作者绘图时执行了这段注释。
* Remark 8 写出 $\gamma_0=1$。临界点代入 (62) 后第二列为零，(66)–(67) 使第二行成为第一行的 $\gamma_0$ 倍，四阶相容性本身不能唯一选定该值。式 (19) 没有限制两模态的比值，五阶定理直接构造非零特征向量。

## 4. 哪个零点，以及为何足以反驳

[整数区间程序](../verification/p3_isolate.py) 将 $[1.18615,1.18630]$ 等分为 32 段，覆盖四位小数舍入和截断。每段用两端异号包住 $x$，对 $F=w(x)+w(x+3)-3$ 验证 $F_x>0$，再用 $x'=-F_a/F_x$ 对源码和上述正因子求导。端点以 $10^{-40}$ 为单位向外舍入，平方根用整数开方。计算双曲正切所需的 $e^z$ 在 $0\le z\le10$ 上取至 96 次，余项小于等于第 97 项的两倍，因后继项比不超过 $10/98$。

[严格区间记录](../verification/evidence/cdt-isolation.txt) 给出 $0.2860<\mathcal S_3'<0.3016$，且下列两端符号分别为负、正，

$$
1.18620113369987074534516<\alpha_*<1.18620113369987074534517.
$$

所以这里有且仅有一个单零点。Lean 的 starA 是较宽区间 $(1.1862011336998,1.1862011337000)$ 内的精确零点，故必为此根。直接取十进制 $1.1862$ 时 $\mathcal S_3\approx-3.33110\times10^{-7}$。局部唯一性由上述区间程序给出，未断言全正轴唯一。

[反例定理](../HPTBW/P3Correspondence.lean) 固定该水深，在 $\mu=1-x-d\varepsilon^2-D\varepsilon^4$ 上应用 [critical_instability](../HPTBW/Instability/Quintic/FiveMain.lean)。至少有一族符合条件的波。对每族及其所有充分小的非零实振幅，都有趋于上述非零碰撞频率的特征值，满足

$$
\Re\lambda_+(\varepsilon)=C|\varepsilon|^5+o(|\varepsilon|^5),\qquad
C=\frac{g b_5}{\sqrt{-A_0A_3}}>0,\qquad A_i=2r_i/q_i .
$$

这里 $0.0534433<b_5<0.0534442$， $C\approx0.06072265$。二阶与四阶对角漂移已消去，五阶非对角项产生实部分裂。按第 3 节式 (20) 后的判据，一个允许的 Bloch 指数即足够。无需证明整座谱岛的形状或最大增长率。

## 5. 复现

在仓库根目录执行。Python 检查使用 SymPy 1.14.0，zip 参数为上方 Zenodo v1.0 下载文件。Lean 检查独立于两个 Python 程序。

~~~sh
python verification/p3_cdt.py /path/to/hptbw_isola-v1.0.zip
python verification/p3_isolate.py
lake build HPTBW.P3Correspondence
lake env lean -j2 -s65536 verification/CorrespondenceAudit.lean
lake env lean -j2 -s65536 --run verification/CorrespondenceReplay.lean
~~~

本轮用 Lean 4.36.0 与原有依赖对象编译新增模块。[七项公理检查](../verification/evidence/cdt-audit.txt) 仅见三项标准公理。[内核重放](../verification/evidence/cdt-replay.txt) 覆盖该入口的 124 个项目模块、9,459 个常量，零跳过，44 个直接外部导入沿用预编译对象。原文到递推的解释、笔记解析和区间定位在 Lean 之外。同系列复核者另行解析三式并检验了局部导数符号。
