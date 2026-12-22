# 无非平凡物理局域守恒量

[English](physical_local_charge_absence.md) | 中文

稳定 ID 为 `PhysicalLocalChargeAbsence`，标签为不可积。对每个固定的范围上界，在所有充分大的允许尺寸上，相应压缩局域空间中的守恒量都属于恒等算符和能量的张成空间。

## 判别条件

设 $H=(H_L)_{L\in S}$ 为链族（`chainFamily`），允许尺寸集合为 $S$。采用模型指定的边界和物理空间。对每个 $L\in S$，记指定的等距嵌入为 $J_L:\mathcal H_L^{\mathrm{phys}}\to V^{\otimes L}$，物理空间 $\mathcal H_L^{\mathrm{phys}}$ 上的恒等算符为 $I_L$。令

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\},\qquad
\mathcal T_L=\operatorname{span}_{\mathbb C}\{I_L,H_L\}.
$$

这里 $k$ 是非负整数。全链局域空间 $\mathcal L_{L,k}$（`localSpace`）是恒等算符和所有支撑落在至多 $k$ 个连续格点内的算符的复线性张成。哪些格点连续由所选边界决定。$\mathcal L_{L,k}$ 经压缩得到的像 $W_{L,k}$ 是压缩局域空间（`compressedLocalSpace`）。平凡算符（`trivialCharge`）形如 $\alpha I_L+\beta H_L$，其中 $\alpha,\beta\in\mathbb C$ 可依赖尺寸和算符。

固定允许链长 $L$ 和范围上界 $k$，定义

$$
E(H_L,k)\ \Longleftrightarrow\
\exists Q\in W_{L,k},\quad [H_L,Q]=0\ \land\ Q\notin\mathcal T_L.
$$

候选 $Q$ 可取 $W_{L,k}$ 中的任意复算符，无需自伴或平移不变。系数可随格点和尺寸变化。对易子在物理空间上计算。全链代表元 $A$ 无需保持物理空间，也无需满足守恒方程。

判别条件为

$$
\forall k\in\mathbb N_0,\quad \exists B\in\mathbb N,\quad
\forall L\in S,\quad L\ge B\ \Longrightarrow\ \neg E(H_L,k).
$$

对每个范围上界 $k$，从同一阈值 $B$ 起，每个允许尺寸都必须排除该范围内的所有非平凡候选。阈值可以依赖 $k$。

否定“存在某个固定的 $k$，使所有充分大的允许尺寸都满足 $E(H_L,k)$”得到的要求较弱。这个否定只要求对每个 $k$，在 $S$ 的某个无上界子集上满足 $\neg E(H_L,k)$。

等价地，在固定尺寸和范围上，令

$$
\begin{aligned}
Z_{L,k}&=\{Q\in W_{L,k}:[H_L,Q]=0\},\\
d_{L,k}&=\dim_{\mathbb C}Z_{L,k}-\dim_{\mathbb C}(W_{L,k}\cap\mathcal T_L).
\end{aligned}
$$

$$
\neg E(H_L,k)\ \Longleftrightarrow\ Z_{L,k}\subseteq\mathcal T_L
\ \Longleftrightarrow\ d_{L,k}=0.
$$

不存在见证，等价于每个满足 $[H_L,Q]=0$ 的 $Q\in W_{L,k}$ 都属于 $\mathcal T_L$。所有平凡算符都与 $H_L$ 对易，所以 $W_{L,k}\cap\mathcal T_L=Z_{L,k}\cap\mathcal T_L$。在有限维空间中，这个交空间等于 $Z_{L,k}$ 当且仅当 $d_{L,k}=0$。减去交空间的维数也适用于 $H_L$ 为标量算符或 $H_L\notin W_{L,k}$ 的情形。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | 任意 |
| 物理约束 | 任意 |
| 相互作用范围 | 任意 |

1. 允许的正整数尺寸集合 $S$ 无上界，即 $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$。
2. 所有格点和链长共用同一个有限维单点空间 $V=\mathbb C^d$，其中 $d\ge2$。
3. 对每个 $L\in S$，模型指定非零物理空间 $\mathcal H_L^{\mathrm{phys}}$ 及其到全链空间的等距嵌入 $J_L$。无物理约束时，取 $\mathcal H_L^{\mathrm{phys}}=V^{\otimes L}$、$J_L=I_L$。检验使用整个指定的物理空间，不再另选扇区。
4. 对每个 $L\in S$，哈密顿量 $H_L$ 在 $\mathcal H_L^{\mathrm{phys}}$ 上自伴。
5. 同一种边界条件决定 $\mathcal L_{L,k}$ 中的连续区间和 $H_L$ 的边界项。每种边界分别检验。

## 测试用例

下列用例检验物理空间和量词顺序对判别条件的影响。

| 情形 | 预期 |
| --- | --- |
| $k=0$ 时可能有额外方向吗？ | 没有。对每个 $L\in S$ 都有 $d_{L,0}=0$，因为 $W_{L,0}=\mathbb C I_L$。 |
| 在所有充分大的允许尺寸上，物理空间均为一维。 | 判别条件成立。每个这样的尺寸上，物理算符都是标量算符，所以对每个 $k$ 都有 $W_{L,k}=\mathcal T_L=\mathbb C I_L$ 和 $d_{L,k}=0$。 |
| 对所有 $k$ 及满足 $L>2k$ 的 $L\in S$，都有 $d_{L,k}=0$。 | 判别条件成立。对每个 $k$ 取 $B=2k+1$。 |
| 允许的奇数和偶数尺寸都无上界。每个允许的偶数尺寸都满足 $d_{L,1}>0$。对每个固定的 $k$，所有充分大的允许奇数尺寸都满足 $d_{L,k}=0$。 | 判别条件在 $k=1$ 处不成立。每个候选阈值之上都有允许的偶数尺寸给出反例。 |

## 来源与依据

Park 和 Lee 以无非平凡局域守恒量检验周期 PXP 链的不可积性。正文主结果讨论的长度为 $4\le\ell<L/2$。他们采用 Pauli 串的对易子方程，把在受限子空间中为零的算符称为平凡算符。补充材料讨论了非平移不变算符和平凡算符的处理。[`Park2025`，正文 Model and Notations、Main Result、式 (1)–(3) 及补充材料第 3、7 节](https://arxiv.org/pdf/2403.02335v4)

本项目将这一检验推广到其他单点维数、边界和物理子空间。无约束链上有 $W_{L,k}=\mathcal L_{L,k}$。对最近邻阻塞的周期自旋 $1/2$ 链，物理基由全部合法二进制字串标记。合法的条件是相邻两位不能同时为 1，首尾也相邻。令 $J_L$ 将每个合法字串映到全链空间中的同一字串。这样每个链长和范围上的 $W_{L,k}$ 和 $E(H_L,k)$ 都与阻塞链上的原表述相同，对范围和链长的量词也不变。

本项目的不可积标签只指逐个排除每个固定压缩范围内的非平凡守恒量，包含 $k=1,2,3$。我们只在物理空间上检验对易，把其中整个 $\mathcal T_L$ 都视为平凡。要把所引方程与此条件联系起来，还须另行论证代表元、范围、短程情形和尺寸阈值。此检验不对带有空间尾部的守恒量作出断言。物理空间为一维时，排除条件自动成立，无法据此判断多体动力学的性质。
