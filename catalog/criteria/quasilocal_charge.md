# An additional quasilocal conserved quantity

English | [中文](quasilocal_charge.zh.md)

Stable ID: `QuasilocalCharge`. Label: integrable. On blockaded rings, test for a quasilocal conserved quantity that is thermodynamically independent of energy.

## Criterion condition

$$
\mathsf{Charges}_1(H).
$$

$\mathsf{Charges}_1(H)$ requires one conserved quantity in addition to energy. Both must be additive and quasilocal, commute exactly on every sufficiently large allowed ring and be thermodynamically independent.

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`). At length $L$ the physical basis consists of binary words with no adjacent ones, including across the seam. Write $T_L$ for translation by one site to the right and $I_L$ for the physical identity. All limits are taken over the full set $S$ of allowed lengths as $L\to\infty$. Write $S_B=\{L\in S:L\ge B\}$.

For physical operators at length $L$, use the normalized trace, centering, squared normalized Hilbert–Schmidt norm and translation average

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**Local matrices.** For each integer $r\ge0$, let $W_r$ consist of the binary words on $-r,\ldots,r$ with no adjacent ones inside this interval. The first and last sites are not joined. Let $\mathcal A_r$ be the complex matrices indexed by $W_r$ whose entries vanish whenever the row and column words differ at either endpoint. In particular $\mathcal A_0$ consists of diagonal matrices.

Put $R_L=\lfloor L/2\rfloor$. For $0\le r<R_L$, read the interval $I=(-r,\ldots,r)$ modulo $L$ in the indicated order. For $d\in\mathcal A_r$ and legal ring words $x,y$, define

$$
\langle y\rvert\iota_{r,L}(d)\lvert x\rangle
=\mathbf 1_{\{y_{I^c}=x_{I^c}\}}\,d(y_I,x_I).
$$

**Additive quasilocality of one family.** For an operator family $A=(A_L)_{L\in S}$ put $X_L=\widehat{A_L}/L$. Write $\mathsf{QL}(A)$ if there exist

$$
B\in\mathbb N,\quad K>0,\quad 0<\rho<1,\quad
(d_{r,L}\in\mathcal A_r)_{r\ge0,\,L\in S}
$$

such that, with $D_L=\sum_{0\le r<R_L}\iota_{r,L}(d_{r,L})$,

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

The first limit is entrywise at fixed $r$. Values with $r\ge R_L$ can be set to zero since they are unused at length $L$ and affect only finitely many lengths for that $r$. The real constants $K,\rho$ and the threshold $B$ may depend on $A$ but are uniform in length and radius. The last bound allows a remainder supported on the whole ring.

**Thermodynamic independence.** For self-adjoint $A$ define its variance per site by $V_L(A)=\tau_L((\widehat{A_L})^2)/L$. For an integer $n\ge1$ take $n+1$ self-adjoint families $Q=(Q_0,\ldots,Q_n)$ on $S$. Write $\mathsf{Independent}(Q)$ if

$$
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\exists c_v\in\mathbb R_{>0},\quad
\lim_{L\to\infty} V_L\!\left(\sum_{a=0}^n v_a Q_a\right)=c_v.
$$

The coefficients $v_a$ are fixed as $L$ varies. The variance per site of each combination must converge to a finite, strictly positive value.

**Counting additional charges.** Write $\mathsf{Charges}_n(H)$ if there exist self-adjoint families $Q_0,\ldots,Q_n$ on $S$ and $B_{\rm c}\in\mathbb N$ satisfying all three clauses.

1. $Q_0=H$ and $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$.
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$.
3. $\mathsf{Independent}(Q)$.

Here $n$ counts the directions in addition to energy. Commutation is exact at every allowed length from the common threshold onward. The finitely many thresholds in clauses 1 and 2 can always be replaced by their maximum. Extra directions specified only from that length onward can be extended by zero to shorter lengths.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Nearest-neighbor blockade on the full set of allowed ring words |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. For every $L\in S$, the physical Hamiltonian $H_L$ is self-adjoint.

## Test cases

| Case | Expected result |
| --- | --- |
| $H_L$ is scalar at arbitrarily large allowed lengths. | The condition fails. For $v=(1,0)$ the variance per site vanishes along this subsequence. |
| A candidate satisfies $Q_{1,L}=H_L+\alpha_L I_L$ at all sufficiently large allowed lengths, with $\alpha_L\in\mathbb R$. | This pair fails clause 3. The combination with $v=(1,-1)$ has zero variance after centering. |
| A pair satisfies clauses 1 and 2. For every fixed real $a,b$, the limiting variance per site of $aH+bQ_1$ is $2a^2+2ab+b^2$. | The pair passes. The limit is $a^2+(a+b)^2$, positive for every nonzero pair of coefficients. |
| A proposed layer at $r=0$ has a nonzero off-diagonal entry in its local matrix. | This layer is inadmissible. The only site is both endpoints and its bit must be unchanged. |

## Sources and rationale

This project adapts the translation sums and exponential Hilbert–Schmidt decay studied by Ilievski, Medenjak, Prosen and Zadnik on tensor-product lattices. We weight legal ring words uniformly, keep both endpoints fixed and take a limit at each fixed radius. Layers may depend on length and need not be orthogonal. The bound $K\rho^r$ on their squared norms corresponds to $\sqrt K(\sqrt\rho)^r$ on their norms. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

The remainder $X_L-\mathbb E_L(D_L)$ is itself a possible final density on the whole ring. Translation averaging fixes this remainder and cannot increase the normalized Hilbert–Schmidt norm of any other final density giving the same average. The scalar variance test captures positive definiteness of the limiting covariance per site. Its cross terms are recovered by polarization, $(V_L(A+B)-V_L(A)-V_L(B))/2$.

Grabowski and Mathieu's heuristic test for periodic nearest-neighbor chains motivates the integrable label for a single additional direction. This version permits a conserved symmetry generator and leaves open whether there are further independent directions. [`Grabowski1995`, Conjecture 1 and Sec. 2.2](https://arxiv.org/pdf/hep-th/9412039v1#page=7)
