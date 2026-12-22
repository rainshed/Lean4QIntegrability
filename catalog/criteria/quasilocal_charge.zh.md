# 一个额外的准局域守恒量

[English](quasilocal_charge.md) | 中文

稳定 ID 为 `QuasilocalCharge`，标签为可积。在阻塞环上，能量和另一个守恒量都须具有加性和准局域性，且二者的热力学涨落线性独立。

## 判别条件

$$
P_2(H).
$$

两个方向中第一个是能量。另一个方向必须在每个充分长的允许环上与能量精确对易，任取不全为零的实系数，二者相应线性组合的每格方差都必须有有限且严格为正的极限。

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
| 使 $H_L$ 成为标量算符的允许尺寸集合无上界。 | 判别条件不成立。沿这条子列能量方差为零，与 $\chi_{00}>0$ 矛盾。 |
| 候选第二方向在所有充分大的允许尺寸上满足 $Q_{1,L}=H_L+\alpha_L I_L$，其中 $\alpha_L\in\mathbb R$ 任取。 | 此候选不满足第 5 项。中心化后，若极限存在，$\chi$ 的两列相同。 |
| 候选的两个方向满足第 1 至 4 项，极限协方差为 $\chi=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$。 | 判别条件成立。顺序主子式为 $2$ 和 $1$，无需两方向正交。 |

## 来源与依据

本项目提出这五项条件，用于检验阻塞环上的加性守恒量，包括通过完整矩阵对数定义的算符。归一化迹给每个合法字串相同权重。固定端点使区间矩阵的作用独立于区间外的构型，同时保持阻塞。固定半径的极限在环长增大时比较相同的局部系数。

Ilievski、Medenjak、Prosen 和 Zadnik 在张量积格点系统上讨论平移和、随体积增长的涨落以及正交密度分量在 Hilbert–Schmidt 范数下的指数衰减。这里各层可依赖尺寸，无需相互正交。我们对总量做中心化，各层使用未中心化的归一化物理范数，并联合检验协方差。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

Grabowski 和 Mathieu 在猜想 1 中用一个独立的局域守恒量对周期最近邻链作启发式检验。本项目的双方向检验据此采用可积标签。这里要求在所有充分大的允许尺寸上精确对易，用协方差检验与能量的线性独立性。守恒的对称性生成元也可能合格。仅通过此检验，仍无法判定是否存在更多独立方向。[`Grabowski1995`，猜想 1 和第 2.2 节](https://arxiv.org/pdf/hep-th/9412039v1#page=7)
