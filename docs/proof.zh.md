# Kourovka 9.71：否定答案（构造与证明）

> 本文第 0–6 节保留了通过独立审读的书面证明。

## 0. 原题与结论

**原题**（Kourovka Notebook 9.71，A. N. Fomin，1984 年第 9 期提出；引自第 21 版，即 arXiv:1401.0300v51 的正文）：

> Is it true that every infinite 2-transitive permutation groups with locally soluble point stabilizer has a non-trivial irreducible finite-dimensional representation over some field?

约定：群 $G$ 在域 $F$ 上的有限维表示指同态 $\rho\colon G\to \mathrm{GL}_n(F)$（$n\ge 0$）；平凡指 $\rho(g)=1$ 对一切 $g$ 成立。群称为局部可解，若它的每个有限生成子群可解。

**定理。** 存在无限的 2-传递置换群 $G$，其点稳定子局部可解，且对每个域 $F$、每个 $n$，每个同态 $G\to\mathrm{GL}_n(F)$ 都平凡。特别地，$G$ 在任何域上都没有非平凡的有限维表示，更没有非平凡的不可约有限维表示。所以原题的答案是否定的。

## 1. 构造

取 $k=\mathbb Q$。（于是 $K$ 的每个域自同构都逐点固定 $k$。对一般的域 $k$，把下文的 $\mathrm{Aut}(K)$ 换成 $\mathrm{Aut}(K/k)$，论证不变。）设 $(I,<)$ 是非空的稠密线性序集，没有最大元也没有最小元（例如 $I=\mathbb Q$）。这样的序集称为**合格的**。注意：若 $I$ 合格、$j\in I$，则 $I_{<j}=\{i\in I: i<j\}$ 也合格（非空、无最小元来自 $I$ 无最小元；稠密性继承；无最大元来自稠密性）。

- $K=K_I=k(t_i : i\in I)$：以 $I$ 为下标的无穷多个独立变元的有理函数域。
- 对子集 $S\subseteq I$，$K_S=k(t_i: i\in S)\subseteq K$。记 $K_{<j}=K_{I_{<j}}$。$K_S$ 是 $K_{S_0}$（$S_0$ 取遍 $S$ 的有限子集）的有向并，所以对每个 $b\in K_S$ 可以取定一个有限集 $S_b\subseteq S$ 使 $b\in K_{S_b}$。下文说"$b$ 涉及的变元"就指 $t_i$（$i\in S_b$）。
- 对 $j\in I$、$b\in K_{<j}^{*}$，令 $\sigma_{j,b}$ 为 $K$ 的域自同构：$t_j\mapsto b\,t_j$，$t_i\mapsto t_i$（$i\ne j$）。

  **良定义。** 设 $L=K_{I\setminus\{j\}}$，则 $K=L(t_j)$，$t_j$ 在 $L$ 上超越，$b\in L^{*}$。$L(t_j)$ 有唯一的 $L$-自同构把 $t_j$ 送到 $b\,t_j$，其逆是 $\sigma_{j,b^{-1}}$。
- $T=T_I\le\mathrm{Aut}(K)$：由全体 $\sigma_{j,b}$（$j\in I$，$b\in K_{<j}^{*}$）生成的子群。
- 对 $a\in K^{*}$，$m_a\colon K\to K$，$x\mapsto ax$。对 $c\in K$，$\tau_c\colon x\mapsto x+c$。
- $H=H_I=\{\,x\mapsto a\,\sigma(x) : a\in K^{*},\ \sigma\in T\,\}$，$G=G_I=\{\,x\mapsto a\,\sigma(x)+c : a\in K^{*},\ \sigma\in T,\ c\in K\,\}$，都看成集合 $K$ 上的置换群。

基本关系（直接验算；映射复合从右往左）：

- (R1) $\sigma\, m_a\,\sigma^{-1}=m_{\sigma(a)}$（$\sigma\in\mathrm{Aut}(K)$）。因此 $(m_a\sigma)(m_{a'}\sigma')=m_{a\sigma(a')}\,\sigma\sigma'$，$(m_a\sigma)^{-1}=m_{\sigma^{-1}(a^{-1})}\,\sigma^{-1}$，$H$ 是群；$M=\{m_a\}\cong K^{*}$ 是 $H$ 的交换正规子群。$M\cap T=1$（自同构固定 $1$，而 $m_a(1)=a$），所以 $H=M\rtimes T$，每个元素唯一地写成 $m_a\sigma$。另外 $[\sigma,m_a]:=\sigma m_a\sigma^{-1}m_a^{-1}=m_{\sigma(a)/a}$。
- (R2) $h\,\tau_c\,h^{-1}=\tau_{h(c)}$（$h\in H$；$H$ 的元素是 $K$ 的加法自同构）。因此 $(\tau_c h)(\tau_{c'}h')=\tau_{c+h(c')}\,hh'$，$(\tau_ch)^{-1}=\tau_{-h^{-1}(c)}\,h^{-1}$，$G=\{\tau_ch\}$ 是群；$\{\tau_c\}\cong(K,+)$ 是 $G$ 的正规子群，$G=K\rtimes H$。特别地 $[\tau_c,m_a]=\tau_c m_a\tau_c^{-1}m_a^{-1}=\tau_{(1-a)c}$。
- (R3) 设 $\tau\in\mathrm{Aut}(K)$ 固定每个 $t_i$（$i\ge j$），且 $\tau(K_{<j})=K_{<j}$。则对 $b\in K_{<j}^{*}$ 有 $\tau(b)\in K_{<j}^{*}$，且 $\tau\,\sigma_{j,b}\,\tau^{-1}=\sigma_{j,\tau(b)}$。

  验算：两边都是 $K$ 的自同构，只需在生成元 $t_i$ 上比较。在 $t_j$ 上：$\tau^{-1}$ 固定 $t_j$，$\sigma_{j,b}$ 给出 $b\,t_j$，$\tau$ 给出 $\tau(b)\,t_j$，与右边相同。在 $t_i$（$i>j$）上两边都固定它。在 $t_i$（$i<j$）上：$\tau^{-1}(t_i)\in K_{<j}$ 被 $\sigma_{j,b}$ 固定，再用 $\tau$ 回到 $t_i$；右边也固定 $t_i$。

  本文只在两种情形用 (R3)：(a) $\tau=\sigma_{l,c}$，$l<j$（它只动 $t_l$，$t_l\mapsto c\,t_l\in K_{<j}$，逆同理，所以保持 $K_{<j}$）；(b) $\tau$ 是 $K_{<j}$ 的自同构按"固定所有 $t_i$（$i\ge j$）"延拓到 $K$ 的结果。
- (R4) **换位子恒等式。** 设 $l<j$，$b\in K_{<l}^{*}$。则 $\sigma_{l,b}$、$\sigma_{j,t_l}$、$\sigma_{j,b}$ 都是合法生成元，且
  $$\sigma_{j,b}=\sigma_{l,b}\,\sigma_{j,t_l}\,\sigma_{l,b}^{-1}\,\sigma_{j,t_l}^{-1}.$$
  验算：由 (R3)(a)，$\sigma_{l,b}\sigma_{j,t_l}\sigma_{l,b}^{-1}=\sigma_{j,\sigma_{l,b}(t_l)}=\sigma_{j,b\,t_l}$；而同一个 $j$ 的生成元满足 $\sigma_{j,u}\sigma_{j,v}=\sigma_{j,uv}$（$u,v\in K_{<j}^{*}$ 被 $\sigma_{j,\cdot}$ 固定），所以右边 $=\sigma_{j,bt_l}\sigma_{j,t_l^{-1}}=\sigma_{j,b}$。

## 2. $G$ 是无限 2-传递置换群，点稳定子是 $H$

$G$ 忠实地作用在无限集 $K$ 上（它按定义是 $\mathrm{Sym}(K)$ 的子集，由 (R1)(R2) 的显式公式知它对复合和取逆封闭）。$G$ 包含 $\mathrm{AGL}_1(K)=\{x\mapsto ax+c\}$，后者在 $K$ 上已是 2-传递的：给定 $x_1\ne x_2$、$y_1\ne y_2$，取 $a=(y_1-y_2)/(x_1-x_2)$，$c=y_1-ax_1$。$0$ 的稳定子是 $\{x\mapsto a\sigma(x)+c: c=0\}=H$（因为 $\sigma(0)=0$）。2-传递群的各点稳定子互相共轭，所以每个点稳定子都同构于 $H$。

## 3. $T$ 和 $H$ 是完全群；$M=[M,T]$

**引理 3.1.** $T$ 是完全群。

证明。只需证每个生成元 $\sigma_{j,b}$ 是换位子。$b\in K_{<j}^{*}$ 只涉及有限个变元 $t_{i_1},\dots,t_{i_m}$，$i_s<j$。若 $m\ge1$，由稠密性取 $l$ 使 $\max_s i_s<l<j$；若 $m=0$，由 $I$ 无最小元取任意 $l<j$。于是 $b\in K_{<l}^{*}$，由 (R4)，$\sigma_{j,b}$ 是 $T$ 中两个元素的换位子。∎

**引理 3.2.** 每个 $m_b$（$b\in K^{*}$）都形如 $[\sigma,m_a]$，$\sigma\in T$，$a\in K^{*}$。因此 $M\subseteq[M,T]$，$H$ 是完全群。

证明。$b$ 只涉及有限个变元；由 $I$ 无最大元取 $j$ 大于它们全体，则 $b\in K_{<j}^{*}$，$\sigma_{j,b}\in T$，且由 (R1)，$[\sigma_{j,b},m_{t_j}]=m_{\sigma_{j,b}(t_j)/t_j}=m_b$。于是 $[H,H]\supseteq M$，又 $[H,H]\supseteq[T,T]=T$，而 $H=MT$。∎

## 4. $T$ 和 $H$ 局部可解

**引理 4.1.** $T$ 的每个有限生成子群可解。

证明。有限生成子群包含在某个 $P=\langle\sigma_{j_1,b_1},\dots,\sigma_{j_m,b_m}\rangle$ 中（每个元素是有限个生成元及其逆的乘积）。取有限集 $S=\{j_1,\dots,j_m\}\cup S_{b_1}\cup\dots\cup S_{b_m}\subseteq I$，其中 $S_{b_s}\subseteq I_{<j_s}$ 是第 1 节取定的有限集。记 $S=\{s_1<\dots<s_r\}$，$K_d=k(t_{s_1},\dots,t_{s_d})$（$K_0=k$）。于是每个生成元 $\sigma_{j_s,b_s}$ 满足：$j_s=s_e$（某个 $e$），$b_s\in K_{e-1}^{*}$（因为 $S_{b_s}\subseteq S$ 中的下标都小于 $s_e$）。

令 $\mathcal A$ 为满足下面两条的 $\tau\in\mathrm{Aut}(K)$ 的全体：(i) $\tau(t_i)=t_i$ 对 $i\notin S$；(ii) 对每个 $d=1,\dots,r$，$\tau(t_{s_d})=c_d\,t_{s_d}$，其中 $c_d\in K_{d-1}^{*}$。

- 若 $\tau\in\mathcal A$，则对每个 $d$ 有 $\tau(K_d)=K_d$。对 $d$ 归纳（$d=0$：$\tau$ 逐点固定 $K_0=\mathbb Q$）：$\tau(K_{d-1})=K_{d-1}$，$\tau(t_{s_d})=c_dt_{s_d}\in K_d$，故 $\tau(K_d)\subseteq K_d$；又 $t_{s_d}=c_d^{-1}\tau(t_{s_d})$，$c_d\in K_{d-1}=\tau(K_{d-1})$，故 $t_{s_d}\in\tau(K_d)$，从而 $K_d\subseteq\tau(K_d)$。
- $\mathcal A$ 是子群。复合：$\tau'\tau(t_{s_d})=\tau'(c_d)\,c'_d\,t_{s_d}$，而 $\tau'(c_d)\in K_{d-1}^{*}$。逆：$\tau^{-1}(t_{s_d})=\tau^{-1}(c_d^{-1}\tau(t_{s_d}))=\tau^{-1}(c_d)^{-1}t_{s_d}$，而 $\tau^{-1}(c_d)\in K_{d-1}^{*}$。
- 生成元都在 $\mathcal A$ 中，所以 $P\le\mathcal A$。

令 $P_d=\{\tau\in P:\tau(t_{s_e})=t_{s_e},\ e\le d\}$（$0\le d\le r$）。它们是子群，$P_0=P$；$P_r$ 中元素固定全体 $t_i$，而 $K$ 由 $t_i$ 生成，故 $P_r=1$。

断言：$[P_d,P_d]\le P_{d+1}$（$d<r$）。设 $\tau,\tau'\in P_d$，$\tau(t_{s_{d+1}})=c\,t_{s_{d+1}}$，$\tau'(t_{s_{d+1}})=c'\,t_{s_{d+1}}$，$c,c'\in K_d$。$P_d$ 的元素固定 $K_d$ 的每个元素，所以 $\tau\tau'(t_{s_{d+1}})=\tau(c')\,c\,t_{s_{d+1}}=c'c\,t_{s_{d+1}}=\tau'\tau(t_{s_{d+1}})$。又 $\tau\tau'$ 与 $\tau'\tau$ 都逐点固定 $K_d$，所以它们在 $K_{d+1}=K_d(t_{s_{d+1}})$ 上相等；$(\tau'\tau)^{-1}$ 保持 $K_{d+1}$（它属于 $\mathcal A$），于是 $\tau\tau'\tau^{-1}\tau'^{-1}=(\tau\tau')(\tau'\tau)^{-1}$ 在 $K_{d+1}$ 上是恒等，特别地固定 $t_{s_{d+1}}$。它又属于 $P_d$，故属于 $P_{d+1}$。$P_{d+1}$ 是子群，所以 $[P_d,P_d]\le P_{d+1}$。

由此 $P^{(d)}\le P_d$，$P^{(r)}=1$。∎

**推论 4.2.** $H=M\rtimes T$ 局部可解：有限生成子群 $Q\le H$ 在 $T$ 中的像有限生成，从而可解；$Q\cap M$ 交换；所以 $Q$ 可解。

**推论 4.3.** 设 $X$ 是完全的局部可解群，则 $X$ 到任何有限群的同态都平凡。证明：像 $\bar X$ 是有限群，取每个元素的一个原像，它们生成的有限生成子群可解且映满 $\bar X$，故 $\bar X$ 可解；$\bar X$ 又是完全群的像，故完全；可解的完全群平凡。∎

## 5. $H$ 没有非平凡的有限维表示

**引理 5.1（消去引理）。** 设 $X$ 是群，$A\trianglelefteq X$ 是交换正规子群，$F$ 是代数闭域，$n\ge1$。假设：

1. $X$ 是完全群，且局部可解；
2. $A$ 由形如 $xax^{-1}a^{-1}$（$x\in X$，$a\in A$）的元素生成；
3. $X$ 在 $F$ 上每个维数小于 $n$ 的表示都平凡。

则对每个同态 $\rho\colon X\to\mathrm{GL}(V)$（$\dim_FV=n$），有 $\rho(A)=1$。

证明。（$n=1$ 时 $V$ 自动不可约，落入情形二；情形二不用假设 3。）**情形一：$V$ 有真的非零 $X$-不变子空间 $W$。** 由假设 3，$X$ 在 $W$ 和 $V/W$ 上都平凡作用。于是对每个 $x$，$N_x:=\rho(x)-1$ 满足 $N_x(V)\subseteq W$、$N_x(W)=0$，从而 $N_xN_y=0$，$\rho(x)\rho(y)=1+N_x+N_y=\rho(y)\rho(x)$。$\rho(X)$ 交换，而 $X$ 完全，所以 $\rho$ 平凡。

**情形二：$V$ 不可约。** $\rho(A)$ 是一族两两交换的算子，$F$ 代数闭且 $V\ne0$，所以它们有公共特征向量：存在同态 $\chi\colon A\to F^{*}$ 使 $V_\chi:=\{v:\rho(a)v=\chi(a)v\ \forall a\in A\}\ne0$。对 $x\in X$ 定义 $({}^x\chi)(a)=\chi(x^{-1}ax)$；则 $\rho(x)V_\chi=V_{{}^x\chi}$（若 $v\in V_\chi$，$\rho(a)\rho(x)v=\rho(x)\rho(x^{-1}ax)v={}^x\chi(a)\rho(x)v$；反向用 $x^{-1}$）。令 $O$ 为 $\chi$ 的 $X$-轨道。$\sum_{\psi\in O}V_\psi$ 是非零的 $X$-不变子空间，故等于 $V$。不同特征标的公共特征空间线性无关（和是直和），每个 $V_\psi$（$\psi\in O$）非零，所以 $|O|\le n$。$X$ 在有限集 $O$ 上的置换作用给出 $X\to\mathrm{Sym}(O)$；由推论 4.3 它平凡。所以 $O=\{\chi\}$，$V=V_\chi$，且 $\chi(x^{-1}ax)=\chi(a)$ 对一切 $x,a$ 成立，即 $\chi(xax^{-1}a^{-1})=1$。由假设 2，$\chi\equiv1$。于是 $A$ 在 $V=V_\chi$ 上平凡作用。∎

**定理 5.2.** 对每个合格的 $I$、每个域 $F$、每个 $n\ge0$，每个同态 $\rho\colon H_I\to\mathrm{GL}_n(F)$ 都平凡。

证明。对 $n$ 归纳，对所有合格的 $I$ 和所有域同时进行。（实际只用到 $I$ 本身和它的初始段 $I_{<j}$，以及 $F$ 的代数闭包；第 $n$ 层只引用维数小于 $n$ 的结论和引理 5.1，没有循环。）$n=0$ 显然。设 $n\ge1$，且结论对一切更小的维数、一切合格的 $I$ 和一切域成立。把 $\mathrm{GL}_n(F)$ 嵌入 $\mathrm{GL}_n(\bar F)$，可设 $F$ 代数闭。

*第一步：$\rho(M)=1$。* 对 $(X,A)=(H_I,M)$ 用引理 5.1：假设 1 由引理 3.2 和推论 4.2；假设 2 由引理 3.2；假设 3 由归纳假设。

*第二步：对每个 $j\in I$、$b\in K_{<j}^{*}$，$\rho(\sigma_{j,b})=1$。* $I_{<j}$ 合格。记 $K'=K_{<j}=K_{I_{<j}}$，$T'=T_{I_{<j}}\le\mathrm{Aut}(K')$，$H'=H_{I_{<j}}=M'\rtimes T'$。因为 $K=K'(t_i:i\ge j)$ 是 $K'$ 上的纯超越扩张，每个 $\tau\in\mathrm{Aut}(K')$ 唯一地延拓成固定所有 $t_i$（$i\ge j$）的 $\tilde\tau\in\mathrm{Aut}(K)$，$\tau\mapsto\tilde\tau$ 是单同态，并把 $T'$ 的生成元 $\sigma^{I_{<j}}_{i,c}$ 送到 $T$ 的生成元 $\sigma_{i,c}$，所以把 $T'$ 送进 $T$。定义
$$\iota\colon H'\to T,\qquad m_b\,\tau\ \longmapsto\ \sigma_{j,b}\,\tilde\tau\qquad(b\in K'^{*},\ \tau\in T').$$
$\iota$ 是同态：$H'$ 中 $(m_b\tau)(m_{b'}\tau')=m_{b\tau(b')}\,\tau\tau'$（由 (R1)）；$T$ 中 $(\sigma_{j,b}\tilde\tau)(\sigma_{j,b'}\tilde\tau')=\sigma_{j,b}\,\sigma_{j,\tau(b')}\,\tilde\tau\tilde\tau'=\sigma_{j,b\tau(b')}\widetilde{\tau\tau'}$（由 (R3)(b)）。于是 $\rho\circ\iota\colon H'\to\mathrm{GL}_n(F)$ 是 $H'$ 的 $n$ 维表示。对 $(X,A)=(H',M')$ 用引理 5.1（假设 1、2 由引理 3.2、推论 4.2 用于合格的 $I_{<j}$；假设 3 由归纳假设用于 $I_{<j}$），得 $\rho(\iota(m_b))=\rho(\sigma_{j,b})=1$。

*第三步。* $H=MT$，$T$ 由全体 $\sigma_{j,b}$ 生成，所以 $\rho$ 平凡。∎

## 6. 主定理的证明

取 $I=\mathbb Q$，$k=\mathbb Q$，$G=G_I$。由第 2 节，$G$ 是无限集 $K$ 上的 2-传递置换群，点稳定子共轭于 $H$；由推论 4.2，$H$ 局部可解。

设 $\rho\colon G\to\mathrm{GL}_n(F)$ 是同态。由定理 5.2，$\rho|_H$ 平凡。取 $a\in K^{*}$，$a\ne1$（例如 $a=2$）。对任意 $c\in K$，由 (R2)，$\tau_c=[\tau_{c'},m_a]$，其中 $c'=c/(1-a)$；而 $\rho([\tau_{c'},m_a])=\rho(\tau_{c'})\rho(m_a)\rho(\tau_{c'})^{-1}\rho(m_a)^{-1}=1$。所以 $\rho$ 在 $K$ 和 $H$ 上都平凡，而 $G=KH$，故 $\rho$ 平凡。∎

## 7. 说明

- 证明是自足的，只用到：代数闭域上交换算子族有公共特征向量；不同特征标的特征空间线性无关；有理函数域的基本性质。**不需要** Zassenhaus 关于可解线性群导长有界的定理。（若引用该定理，可得更短的论证：完全的局部可解群的线性像是可解的完全群，故平凡。本文不走这条路，以便形式化。）
- 完全局部可解群的有限维表示都平凡，这一经典推论已明确见于 Berrick（1994）的例 1.2。本文构造了具有这种点稳定子的双传递作用，并处理平移子群。[Berrick 原文](https://doi.org/10.1017/S0004972700009503)
- $G$ 可数（$k$、$I$ 可数时），完全，局部可解（$G=K\rtimes H$，交换正规子群乘局部可解群），不是有限生成的。

题目由 A. N. Fomin 提出。构造与初等证明由 Claude Fable 5.2 在 SRestia 项目中给出。[研究贡献与审读](../verification/provenance.md) · [发布前文献核验](../verification/literature-check.md)
