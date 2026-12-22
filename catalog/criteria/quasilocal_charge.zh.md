# 一个额外的准局域守恒量

[English](quasilocal_charge.md) | 中文

稳定 ID 为 `QuasilocalCharge`，标签为可积。在周期链上，检验是否存在一个与能量在热力学极限中线性独立的额外准局域守恒量。

## 判别条件

$$
\mathsf{Charges}_1(H).
$$

$\mathsf{Charges}_1(H)$ 要求在能量之外有一个守恒量。两者都须具有加性与准局域性，在每个充分大的允许环上精确对易，且在热力学极限中线性独立。

设 $H=(H_L)_{L\in S}$ 是链族（`chainFamily`）。下文的极限都沿 $S$ 中的全部允许链长取 $L\to\infty$。记 $S_B=\{L\in S:L\ge B\}$。

取单点空间 $V=\mathbb C^d$ 和模型给定的等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。记物理空间的恒等算符为 $I_L$，全链空间上的物理投影为 $\Pi_L=J_LJ_L^\dagger$。令 $U_L$ 将全链向右循环平移一个格点。由下文适用范围中的 $[\Pi_L,U_L]=0$，物理平移算符 $T_L=J_L^\dagger U_LJ_L$ 幺正且满足 $T_L^L=I_L$。

对长度为 $L$ 的物理算符，定义归一化迹、中心化、归一化 Hilbert–Schmidt 范数的平方与平移平均

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**局部矩阵。** 对每个整数 $r\ge0$，取 $\mathcal A_r=\operatorname{End}(V^{\otimes(2r+1)})$。记 $R_L=\lfloor L/2\rfloor$。当 $0\le r<R_L$ 且 $M\in\mathcal A_r$ 时，令 $\operatorname{Embed}_{r,L}(M)$ 在按 $-r,\ldots,r$ 排列的格点上作用为 $M$，下标对 $L$ 取模，其余格点取恒等。将所得全链算符压缩到物理空间，得到

$$
\iota_{r,L}(M)=J_L^\dagger\operatorname{Embed}_{r,L}(M)J_L.
$$

**算符族的加性准局域性。** 对算符族 $A=(A_L)_{L\in S}$，记 $X_L=\widehat{A_L}/L$。若存在下列数据并满足以下各式，记作 $\mathsf{QL}(A)$。

$$
B\in\mathbb N,\quad K>0,\quad 0<\rho<1,\quad
(d_{r,L}\in\mathcal A_r)_{r\ge0,\,L\in S}
$$

其中 $D_L=\sum_{0\le r<R_L}\iota_{r,L}(d_{r,L})$，要求

$$
\begin{aligned}
&\forall r\ge0,\quad \exists d_r\in\mathcal A_r,\quad
             \lim_{L\to\infty}d_{r,L}=d_r,\\
&\forall L\in S_B,\quad \mathbb E_L(X_L)=X_L,\\
&\forall L\in S_B,\quad\forall\,0\le r<R_L,\quad
             \|\iota_{r,L}(d_{r,L})\|_{2,L}^2\le K\rho^r,\\
&\forall L\in S_B,\quad
             \|X_L-\mathbb E_L(D_L)\|_{2,L}^2\le K\rho^{R_L}.
\end{aligned}
$$

第一行固定 $r$，在固定的乘积基中对选取的代表元 $d_{r,L}$ 逐矩阵元取极限。范数界作用于压缩后的物理算符。$r\ge R_L$ 时的矩阵在长度 $L$ 上用不到，对固定的 $r$ 也只涉及有限个长度，可以填零。实常数 $K,\rho$ 和阈值 $B$ 可依赖 $A$，对所有长度和半径统一。最后一行允许剩余项作用于整环。

**每格方差的正极限。** 对 $S$ 上的自伴算符族 $A$，记 $V_L(A)=\tau_L((\widehat{A_L})^2)/L$。定义

$$
\mathsf{PositiveVariance}(A)\iff
\exists c\in\mathbb R_{>0},\quad
\lim_{\substack{L\to\infty\\L\in S}}V_L(A)=c.
$$

**热力学独立性。** 给定整数 $n\ge1$，取 $S$ 上的 $n+1$ 个自伴算符族 $Q=(Q_0,\ldots,Q_n)$。定义

$$
\mathsf{Independent}(Q)\iff
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\mathsf{PositiveVariance}\!\left(\sum_{a=0}^n v_a Q_a\right).
$$

先固定非零实向量 $v$，再沿 $S$ 中的全部允许链长取极限。极限值 $c$ 可依赖 $v$，须有限且严格为正。

**额外守恒量的计数。** 若存在 $S$ 上的自伴算符族 $Q_0,\ldots,Q_n$ 及 $B_{\rm c}\in\mathbb N$，同时满足以下三项，记作 $\mathsf{Charges}_n(H)$。

1. $Q_0=H$，且 $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$。
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$。
3. $\mathsf{Independent}(Q)$。

这里 $n$ 只计算能量以外的方向。从共同阈值起，每个允许长度上都要求精确对易。第 1、2 项中的有限个阈值可以统一取最大值。若额外方向只从该长度起给出，可在较短的链上将它们延拓为零。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无约束或物理空间在一格平移下不变 |
| 相互作用范围 | 任意 |

1. 允许的正整数尺寸集合 $S$ 无上界，即 $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$。
2. 对每个 $L\in S$，物理空间上的哈密顿量 $H_L$ 自伴。
3. 所有格点和尺寸共用单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 固定且有限。
4. 对每个 $L\in S$，模型给定非零物理空间及等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。相应的投影 $\Pi_L=J_LJ_L^\dagger$ 与一格平移 $U_L$ 对易。无约束链取 $J_L$ 为恒等映射。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $H_L$ 在无上界的允许链长子集上为标量算符。 | 判据不成立。取 $v=(1,0)$，沿此子列的每格方差恒为零。 |
| 候选满足 $Q_{1,L}=H_L+\alpha_L I_L$，等式在所有充分大的允许长度上成立，其中 $\alpha_L\in\mathbb R$。 | 此候选组不满足第 3 项。取 $v=(1,-1)$，中心化后的组合方差为零。仍可能有其他候选通过检验。 |
| 一组候选满足第 1、2 项。对任意固定实数 $a,b$，$aH+bQ_1$ 的每格方差极限为 $2a^2+2ab+b^2$。 | 此组通过检验。极限等于 $a^2+(a+b)^2$，系数不同时为零就严格为正。 |
| 在 $d=2,\ L\ge2$ 的无约束环上，$r=0$ 时取 $d_{0,L}=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$。 | 允许这一局部矩阵。嵌入后的算符幺正，故范数平方为 $1$，在 $K\ge1$ 时满足该层的界。仅此还不能断定存在守恒量。 |
| 满足全部适用前提，但在任意大的允许链长上仍有 $[T_L,H_L]\ne0$。 | 判据适用但不成立。第 1 项要求 $\mathsf{QL}(H)$，所以在所有充分大的允许链长上，$\widehat{H_L}/L$ 都须在平移平均下不变，从而在 $T_L$ 共轭下不变。 |

## 来源与依据

本项目借鉴 Ilievski、Medenjak、Prosen 和 Zadnik 在张量积格点系统中讨论的平移和与 Hilbert–Schmidt 范数指数衰减。这里采用归一化物理迹，允许各层依赖链长，无需相互正交，并要求固定半径时局部极限存在。即使约束作用于整条链，局域性仍按所给的嵌入与压缩来理解。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

**最近邻阻塞。** 取 $d=2$，以相邻两位不能同为一的全部二进制环字串为物理基，首尾也相邻，按原字串嵌入乘积基。一格平移置换这些基矢。此时也可以等价地采用保持区间端点的写法。局部矩阵以区间内部没有相邻双占据的字串为指标，行列字串在任一端点不同的矩阵元均为零。在禁用字串上补零，就得到物理作用相同的完整局部矩阵。

反过来，从一般代表元构造保持端点的分解时，可将阈值提高到 $B'=\max(B,2)$，并将保持端点的分解中半径为零的那一层取为零。对 $r+1<R_L$，将 $I_V\otimes d_{r,L}\otimes I_V$ 限制到半径 $r+1$ 的扩展区间的合法字串上。新端点保持不变，物理基矢间的矩阵元与原来相同。两个方向的转换都保持固定半径的逐项极限。移层后的范数平方至多为 $(K/\rho)\rho^{r+1}$。对 $L\in S_{B'}$，将半径 $R_L-1$ 这一层的平移平均并入整环剩余项。由平移平均的收缩性和三角不等式，新剩余项的范数至多为 $\sqrt K(\rho^{R_L/2}+\rho^{(R_L-1)/2})$。因此取 $K'=K(1+\rho^{-1/2})^2$ 即可在同一 $\rho$ 下同时控制所有层和剩余项。

对每个方向，范数界 $Ce^{-\mu r}$（$C,\mu>0$）与范数平方界 $K\rho^r$ 等价。取 $K=C^2,\ \rho=e^{-2\mu}$，反向取 $C=\sqrt K,\ \mu=-\tfrac12\log\rho$。统一阈值或在较短的链上延拓见证只影响有限个长度，所有极限不变。

若整环末层为 $z_L$，则密度平移和除以链长给出 $X_L=\mathbb E_L(D_L+z_L)$。平移平均是幂等的，且作为幺正共轭的平均不会增大归一化 Hilbert–Schmidt 范数。因此 $X_L$ 平移不变，剩余项 $\mathbb E_L(z_L)$ 满足同一界。反向取 $z_L=X_L-\mathbb E_L(D_L)$，平移不变性就给出原等式。

对自伴算符族 $A,B$，由迹的循环性，每格协方差等于 $(V_L(A+B)-V_L(A)-V_L(B))/2$。标量极限因而确定每个协方差矩阵元的极限。记所得矩阵为 $\chi$，则组合的每格方差极限为 $v^{\mathsf T}\chi v$。所以标量检验等价于每格协方差矩阵收敛到严格正定矩阵。

Grabowski 和 Mathieu 针对周期最近邻链的启发式检验，是这里为单个额外方向采用可积标签的依据。此版本允许守恒的对称性生成元通过检验，能否找到更多独立方向仍待研究。[`Grabowski1995`，猜想 1 和第 2.2 节](https://arxiv.org/pdf/hep-th/9412039v1#page=7)
