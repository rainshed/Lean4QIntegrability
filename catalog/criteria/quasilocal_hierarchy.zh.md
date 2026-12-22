# 任意多个彼此对易的准局域守恒量

[English](quasilocal_hierarchy.md) | 中文

稳定 ID 为 `QuasilocalHierarchy`，标签为可积。检验阻塞环上是否有任意多个彼此对易的加性准局域守恒量，要求其中包含能量且每格协方差的极限严格正定。

## 判别条件

$$
\forall m\in\mathbb N,\qquad m\ge2\ \Longrightarrow\ P_m(H).
$$

每组有 $m$ 个方向，包含能量。每个 $m$ 都可重新选取整组方向及其阈值、密度和界，各组无需嵌套或来自同一条无穷序列。

设 $H=(H_L)_{L\in S}$ 是链族（`chainFamily`）。长度 $L$ 的物理基由所有相邻两位不能同为一的二进制字串组成，首尾也相邻。令 $I_L$ 为物理空间的恒等算符，$T_L$ 把每一位向右平移一格。归一化物理迹、中心化和归一化 Hilbert–Schmidt 范数分别为

$$
\tau_L(X)=\frac{\operatorname{Tr}_{\rm phys}X}{\dim\mathcal H_L^{\rm phys}},\qquad
\widehat X=X-\tau_L(X)I_L,\qquad
\|X\|_{2,L}^2=\tau_L(X^\dagger X).
$$

对整数 $m\ge2$，令 $A_m=\{0,\ldots,m-1\}$、$S_B=\{L\in S:L\ge B\}$、$R_L=\lfloor L/2\rfloor$。定义 $P_m(H)$ 为

$$
\exists B\in\mathbb N,\quad
\exists (C_a,\mu_a)_{a\in A_m}\in(\mathbb R_{>0}^2)^m,\quad
\exists Q,q,d,\quad \exists\chi\in\mathbb R^{m\times m},\qquad
\bigwedge_{i=1}^{5}\mathcal P_i .
$$

对每个 $a\in A_m$、$L\in S_B$ 和整数 $0\le r\le R_L$，$Q_{a,L}$ 及各层密度 $q_{a,r,L}$ 都是物理空间上的算符。局部矩阵 $d_{a,r,L}$ 只用于 $r<R_L$。五项条件 $\mathcal P_i$ 如下。

1. **精确守恒。** 对每个 $L\in S_B$ 和所有 $a,b\in A_m$，要求

   $$
   Q_{0,L}=H_L,\qquad Q_{a,L}^\dagger=Q_{a,L},\qquad [Q_{a,L},Q_{b,L}]=0 .
   $$

2. **加性和衰减。** 对所有 $a\in A_m$、$L\in S_B$ 和整数 $0\le r\le R_L$，要求

   $$
   \widehat Q_{a,L}=\sum_{j=0}^{L-1}T_L^j
      \left(\sum_{s=0}^{R_L}q_{a,s,L}\right)T_L^{-j},\qquad
   \|q_{a,r,L}\|_{2,L}\le C_a e^{-\mu_a r}.
   $$

   每个方向的常数对所有尺寸和半径统一，$a=0$ 的能量也受此要求。范数界直接作用于各层密度本身。

3. **位置和支撑。** 对每个 $a\in A_m$、$L\in S_B$ 和整数 $0\le r<R_L$，按 $I=(-r,\ldots,0,\ldots,r)$ 的顺序读取格点，下标按 $L$ 取模。令 $W_r$ 为长度 $2r+1$ 的二进制字串集合，要求相邻两位不能同为一。此处只检查区间内部的相邻格点，两端不另行连接。复矩阵 $d_{a,r,L}$ 的行和列按 $W_r$ 编号。行列字串在任一端点的比特不同，该矩阵元就必须为零。$r=0$ 时矩阵必须对角。对所有合法环字串 $x,y$，要求

   $$
   \langle y\rvert q_{a,r,L}\lvert x\rangle
   =\mathbf 1_{\{y_{I^c}=x_{I^c}\}}\,d_{a,r,L}(y_I,x_I).
   $$

   末层 $r=R_L$ 可作用于整环，仍须满足第 2 项。

4. **固定半径的极限。** 对每个 $a\in A_m$、固定整数 $r\ge0$ 和 $u,v\in W_r$，下列极限在 $\mathbb C$ 中存在。

   $$
   \lim_{\substack{L\to\infty\\L\in S_B,\ R_L>r}}d_{a,r,L}(u,v).
   $$

5. **热力学独立性。** 对每个 $a,b\in A_m$，中心化后的每格协方差必须沿所有达到阈值的允许尺寸收敛到严格正定矩阵的有限矩阵元。

   $$
   \chi_{ab}=\lim_{\substack{L\to\infty\\L\in S_B}}
      \frac{\tau_L(\widehat Q_{a,L}\widehat Q_{b,L})}{L},\qquad
   \chi=\chi^{\mathsf T},\qquad
   \forall v\in\mathbb R^m\setminus\{0\},\quad v^{\mathsf T}\chi v>0 .
   $$

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 最近邻阻塞，保留全部合法环字串 |
| 相互作用范围 | 任意 |

1. 允许的正整数尺寸集合 $S$ 无上界，即 $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$。
2. 对每个 $L\in S$，物理空间上的哈密顿量 $H_L$ 自伴。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 对每个正整数 $n$ 都有 $P_{2n}(H)$，不同的 $n$ 可用不同的见证。 | 判别条件成立。对任意 $m\ge2$，取 $2n\ge m$ 时的前 $m$ 个方向。相应主子矩阵仍严格正定。 |
| 存在 $M\ge2$，使得当 $m=M$ 时，满足第 1 至 4 项的每一组方向的极限协方差矩阵都奇异。 | 判别条件在 $M$ 处不成立，即使较小的组都满足要求。 |
| 候选组中有一个方向 $a$ 满足 $\lVert\widehat Q_{a,L}\rVert_{2,L}=o(\sqrt L)$，尽管这些方向在每个环上线性独立。 | 这一组不满足第 5 项，因为 $\chi_{aa}=0$。 |

## 来源与依据

本项目提出这五项条件，用于检验阻塞环上的加性守恒量，包括通过完整矩阵对数定义的算符。归一化迹给每个合法字串相同权重。固定端点使区间矩阵的作用独立于区间外的构型，同时保持阻塞。固定半径的极限在环长增大时比较相同的局部系数。

Ilievski、Medenjak、Prosen 和 Zadnik 在张量积格点系统上讨论平移和、随体积增长的涨落以及正交密度分量在 Hilbert–Schmidt 范数下的指数衰减。这里各层可依赖尺寸，无需相互正交。我们对总量做中心化，各层使用未中心化的归一化物理范数，并联合检验协方差。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

Sanatani、Chiba 和 Shiraishi 讨论了用热力学极限中的无穷多个局域守恒量刻画短程系统的可积性。本项目在这里用可积标签表示，按本文的准局域性和独立性要求，合格的有限组所含的方向数没有上界。这一约定不声称这些守恒量能决定完整能谱。[`Sanatani2026b`，第 IV 节](https://arxiv.org/pdf/2411.02163v1#page=4)
