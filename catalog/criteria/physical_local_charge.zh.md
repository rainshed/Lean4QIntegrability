# 非平凡物理局域守恒量

[English](physical_local_charge.md) | 中文

稳定 ID 为 `PhysicalLocalCharge`，标签为可积。对每个充分大的允许链长，存在压缩局域范围有统一上界且不属于恒等算符和能量张成空间的守恒量。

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
\exists k\in\mathbb N_0,\quad \exists B\in\mathbb N,\quad
\forall L\in S,\quad L\ge B\ \Longrightarrow\ E(H_L,k).
$$

同一范围上界 $k$ 必须适用于所有达到阈值 $B$ 的允许尺寸。每个尺寸可以分别选取见证 $Q$。

等价地，在固定尺寸和范围上，令

$$
\begin{aligned}
Z_{L,k}&=\{Q\in W_{L,k}:[H_L,Q]=0\},\\
d_{L,k}&=\dim_{\mathbb C}Z_{L,k}-\dim_{\mathbb C}(W_{L,k}\cap\mathcal T_L).
\end{aligned}
$$

$$
E(H_L,k)\ \Longleftrightarrow\ Z_{L,k}\not\subseteq\mathcal T_L
\ \Longleftrightarrow\ d_{L,k}>0.
$$

见证恰好是 $Z_{L,k}$ 中不属于 $\mathcal T_L$ 的元素。所有平凡算符都与 $H_L$ 对易，所以 $W_{L,k}\cap\mathcal T_L=Z_{L,k}\cap\mathcal T_L$。在有限维空间中，这个交空间是 $Z_{L,k}$ 的真子空间当且仅当 $d_{L,k}>0$。减去交空间的维数也适用于 $H_L$ 为标量算符或 $H_L\notin W_{L,k}$ 的情形。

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

下列用例检验物理空间的选取和量词的顺序。

| 情形 | 预期 |
| --- | --- |
| $k=0$ 时可能有额外方向吗？ | 没有。对每个 $L\in S$ 都有 $d_{L,0}=0$，因为 $W_{L,0}=\mathbb C I_L$。 |
| 对每个 $L\in S$ 都有 $H_L=0$，且对每个充分大的允许链长，$W_{L,1}$ 都含有非标量算符。 | 判别条件成立，取 $k=1$。每个这样的算符都与 $H_L$ 对易且不属于 $\mathcal T_L=\mathbb C I_L$。 |
| 对每个 $L\in S$ 都有 $H_L=0$ 且 $\dim\mathcal H_L^{\mathrm{phys}}=1$。 | 判别条件不成立。物理空间上的每个算符都是标量算符，因此对每个 $k$ 都有 $d_{L,k}=0$。 |
| 允许的奇数和偶数尺寸都无上界。每个允许的偶数尺寸都满足 $d_{L,1}>0$。对每个固定的 $k$，所有充分大的允许奇数尺寸都满足 $d_{L,k}=0$。 | 判别条件不成立。尽管有见证的偶数子列无上界，对每个候选 $k,B$，总有某个允许奇数尺寸 $L\ge B$ 没有相应见证。 |

## 来源与依据

Grabowski 和 Mathieu 对平移不变的周期最近邻自旋链提出启发式可积性检验，要求在每个尺寸 $L\ge3$ 上存在独立的守恒量，其各项至多涉及三个连续格点。他们讨论独立性时也考虑低阶对称性。[`Grabowski1995`，猜想 1 和第 2.2 节](https://arxiv.org/pdf/hep-th/9412039v1#page=7)

取 $J_L=I_L$ 时，得到 $W_{L,k}=\mathcal L_{L,k}$。对最近邻阻塞的周期自旋 $1/2$ 链，物理基由所有相邻两位不能同为一的二进制字串组成，首尾也相邻。令 $J_L$ 将每个合法字串映到全链空间中的同一字串。这样每个链长和范围上的 $W_{L,k}$ 和 $E(H_L,k)$ 都与阻塞链上的原表述相同，链长量词也不变。

本项目在指定物理空间上采用可积标签，含义仅限于存在额外的局域守恒律。范围上界可取任意固定值，局域性按压缩像判断，只排除恒等算符和哈密顿量的张成空间。总占据数等对称性生成元也可能合格。仅通过此检验，仍无法判定是否存在彼此对易的守恒量层级。
