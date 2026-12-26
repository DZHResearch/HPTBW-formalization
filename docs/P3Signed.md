# P3 临界根的局部唯一性与符号

[原有对应推导](P3Correspondence.md)的两个外部核对环节现已有 Lean 证明。[入口](../HPTBW/Certificates/Cubic/P3Signed.lean)采用原始五阶定理的精确根 $\alpha_*=\texttt{Five.starA}$。

## 唯一性

取闭区间 $I=[1.18615,1.18630]$。对 $a,b\in I$ 且 $a<b$，[slope_lower](../HPTBW/Certificates/Cubic/P3Isolation.lean) 给出

$$
b_3(b)-b_3(a)>0.03(b-a).
$$

[割线规则](../HPTBW/Certificates/Cubic/P3Secant.lean)同时包围两个端点值和一个满足 $`\Delta f=c\,\Delta t`$ 的系数，允许中间两个输入相等。对 $F(a,x)=w_a(x)+w_a(x+3)-3$，先用两端异号得到 $0.813727\le x\le0.813833$。再依次沿 $(a,x(a))$ 到 $(b,x(a))$、 $(b,x(a))$ 到 $(b,x(b))$ 两条线段求系数 $c_a,c_x$。由于 $c_x>0$，隐式位置的割线系数为 $-c_a/c_x$。双曲正切使用中值定理，平方根使用平方差。沿实际的三阶耦合表达式传递这些界，得到上述严格下界。整个区间只需一组证书。

已有的 $`1.1862011336998<\alpha_*<1.1862011337000`$ 位于 $I$ 内。由严格单调性， $\alpha_*$ 是这里唯一的零点。该结论不涉及区间外零点数，也不需要预设位置函数的可微性。

## 笔记采用的符号

原始 [Mathematica 输出](https://github.com/rpac5130/hptbw_isola/blob/334db95b7e31ec7c14bc6151788c3305c235981a/hptbw_isolap3.nb#L15112-L15982) 的分子、分母译为 [savedNum、savedDen](../HPTBW/Certificates/Cubic/P3Notebook.lean)。令 $g=ac_0,\ x=\mathrm{loc}(a),\ w=w_a(x),\ h=w_a(x+2),\ l=w_a(x+1)$。在 $n=-4,m=-1,\mu_0=1-x$ 处，代入 $g(w-3),-gh,-gl$，得到分母

$$8g^4 (l^2-(1-w)^2)(h^2-(2-w)^2).$$

两括号分别为 $(x+1)^2D_1$ 和 $(x+2)^2D_2$。中间模态不共振，分母非零。[notebook_signed](../HPTBW/Certificates/Cubic/P3Signed.lean) 证明对每个 $a>0$ 有

$$\mathcal S_3(a)=g^2x(x+3)b_3(a).$$

因子严格为正，未对 $b_3$ 作除法。故在 $`I`$ 上， $\mathcal S_3$ 在根左侧为负，右侧为正。论文式 (A29) 本身只确定平方，任意符合该式的取值在 $`I`$ 上同样仅在 $`\alpha_*`$ 为零。[isolated_counterexample](../HPTBW/Certificates/Cubic/P3Signed.lean) 把满足笔记零点条件的任意区间内水深接回原 Bloch 特征值的五阶正增长定理。

[original_eq、original_signed、original_sign](../HPTBW/Certificates/Cubic/P3Original.lean) 直接代入原始 $\omega(n+\mu_0)$、 $\omega(n+1+\mu_0)$、 $\omega(n+2+\mu_0)$、 $\omega(m-1+\mu_0)$，在 Lean 中分别证明分母非零、带符号的等式和三种符号与水深的对应。上述指标在临界窗内给出第一区中的代表。对所有正水深成立的是代数恒等式，离开窗口时允许按整数量重新标记模态。

## 复现和范围

使用锁定依赖构建即可。重新生成两份算术证明时另需 Python、SymPy 和 mpmath。

~~~sh
python verification/p3_secant.py
python verification/p3_notebook.py /path/to/hptbw_isolap3.nb
lake build HPTBW.P3Original
~~~

笔记 SHA-256 为 `b7640ce67e186c60f8b91d847213ea26ab8817e81cfd09f41c43c6c76d6c549f`。本机校验该版本，重新生成的两个 Lean 源文件与编译版本逐字节一致。Mathematica 盒结构的解析、表达式转写和物理记号的解释保留在 Lean 之外。Lean 验证所转写分子与分母的代数恒等式、分母非零、割线界、根的唯一性及其与物理五阶定理的连接。原有独立 Python 检查的更窄区间和导数数值仍属于外部证据。
