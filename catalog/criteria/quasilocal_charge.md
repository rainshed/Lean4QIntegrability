# An additional quasilocal conserved quantity

English | [中文](quasilocal_charge.zh.md)

Stable ID: `QuasilocalCharge`. Label: integrable. On periodic chains, test for a quasilocal conserved quantity that is thermodynamically independent of energy.

## Criterion condition

$$
\mathsf{Charges}_1(H).
$$

$\mathsf{Charges}_1(H)$ requires one conserved quantity in addition to energy. Both must be additive and quasilocal, commute exactly on every sufficiently large allowed ring and be thermodynamically independent.

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`). All limits are taken over the full set $S$ of allowed lengths as $L\to\infty$. Write $S_B=\{L\in S:L\ge B\}$.

Use the on-site space $V=\mathbb C^d$ and the model's isometric embedding $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. Denote the physical identity by $I_L$ and the physical projector on the full chain by $\Pi_L=J_LJ_L^\dagger$. Let $U_L$ shift the full chain one site to the right around the ring. Since $[\Pi_L,U_L]=0$ in the scope below, $T_L=J_L^\dagger U_LJ_L$ is unitary and $T_L^L=I_L$.

For physical operators at length $L$, use the normalized trace, centering, squared normalized Hilbert–Schmidt norm and translation average

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**Local matrices.** For each integer $r\ge0$, take $\mathcal A_r=\operatorname{End}(V^{\otimes(2r+1)})$. Put $R_L=\lfloor L/2\rfloor$. For $0\le r<R_L$ and $M\in\mathcal A_r$, let $\operatorname{Embed}_{r,L}(M)$ act by $M$ on the sites $-r,\ldots,r$ in this order modulo $L$ and by the identity elsewhere. Its compression to the physical space is

$$
\iota_{r,L}(M)=J_L^\dagger\operatorname{Embed}_{r,L}(M)J_L.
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

The first limit is entrywise for the chosen representatives $d_{r,L}$ at fixed $r$, in a fixed product basis. The norm bounds apply to the physical operators after compression. Values with $r\ge R_L$ can be set to zero since they are unused at length $L$ and affect only finitely many lengths for that $r$. The real constants $K,\rho$ and the threshold $B$ may depend on $A$ but are uniform in length and radius. The last bound allows a remainder supported on the whole ring.

**Positive limiting variance per site.** For a self-adjoint family $A$ on $S$ put $V_L(A)=\tau_L((\widehat{A_L})^2)/L$. Define

$$
\mathsf{PositiveVariance}(A)\iff
\exists c\in\mathbb R_{>0},\quad
\lim_{\substack{L\to\infty\\L\in S}}V_L(A)=c.
$$

**Thermodynamic independence.** For an integer $n\ge1$ take $n+1$ self-adjoint families $Q=(Q_0,\ldots,Q_n)$ on $S$. Define

$$
\mathsf{Independent}(Q)\iff
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\mathsf{PositiveVariance}\!\left(\sum_{a=0}^n v_a Q_a\right).
$$

Fix the nonzero real vector $v$ before taking the limit along all allowed lengths in $S$. The limit $c$ may depend on $v$ and must be finite and strictly positive.

**Counting additional conserved quantities.** Write $\mathsf{Charges}_n(H)$ if there exist self-adjoint families $Q_0,\ldots,Q_n$ on $S$ and $B_{\rm c}\in\mathbb N$ satisfying all three clauses.

1. $Q_0=H$ and $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$.
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$.
3. $\mathsf{Independent}(Q)$.

Here $n$ counts the directions in addition to energy. Commutation is exact at every allowed length from the common threshold onward. The finitely many thresholds in clauses 1 and 2 can always be replaced by their maximum. Extra directions specified only from that length onward can be extended by zero to shorter lengths.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | Unconstrained or invariant under translation by one site |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. For every $L\in S$, the physical Hamiltonian $H_L$ is self-adjoint.
3. All sites and lengths share $V=\mathbb C^d$ with fixed finite $d\ge2$.
4. For each $L\in S$, the model fixes a nonzero physical space and an isometry $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. Its projector $\Pi_L=J_LJ_L^\dagger$ commutes with the one-site shift $U_L$. For an unconstrained chain take $J_L$ to be the identity.

## Test cases

| Case | Expected result |
| --- | --- |
| $H_L$ is scalar at arbitrarily large allowed lengths. | The condition fails. For $v=(1,0)$ the variance per site vanishes along this subsequence. |
| A candidate satisfies $Q_{1,L}=H_L+\alpha_L I_L$ at all sufficiently large allowed lengths, with $\alpha_L\in\mathbb R$. | This pair fails clause 3. The combination with $v=(1,-1)$ has zero variance after centering. Other candidates may still pass. |
| A pair satisfies clauses 1 and 2. For every fixed real $a,b$, the limiting variance per site of $aH+bQ_1$ is $2a^2+2ab+b^2$. | The pair passes. The limit is $a^2+(a+b)^2$, positive for every nonzero pair of coefficients. |
| On an unconstrained ring with $d=2,\ L\ge2$, at $r=0$ take $d_{0,L}=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. | This local matrix is allowed. Its embedded operator is unitary, so the squared norm is $1$ and the layer bound holds for $K\ge1$. This alone does not establish a conserved quantity. |
| All scope assumptions hold but $[T_L,H_L]\ne0$ at arbitrarily large allowed lengths. | The criterion applies and fails. Clause 1 requires $\mathsf{QL}(H)$, so $\widehat{H_L}/L$ must be fixed by translation averaging and hence by $T_L$ conjugation at every sufficiently large allowed length. |

## Sources and rationale

This project adapts the translation sums and exponential Hilbert–Schmidt decay studied by Ilievski, Medenjak, Prosen and Zadnik on tensor-product lattices. We use the normalized physical trace, allow layers to depend on length without requiring mutual orthogonality and require local limits at fixed radius. Locality refers to the chosen embedding and compression, even for a global constraint. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

**Nearest-neighbor blockade.** For $d=2$ take the physical basis of all binary ring words without adjacent ones, including across the seam, and the inclusion in the product basis. The shift permutes this basis. The condition is equivalent here to using matrices on binary interval words without adjacent ones inside the interval, with zero entries between words differing at either endpoint. Extend such matrices by zero on forbidden words to obtain full local matrices with the same physical action.

Conversely, given general representatives, construct an endpoint-preserving decomposition with threshold $B'=\max(B,2)$ and zero layer at radius zero. For $r+1<R_L$, restrict $I_V\otimes d_{r,L}\otimes I_V$ to the allowed words of the enlarged interval at radius $r+1$. The new endpoints stay fixed and all matrix elements between physical words are unchanged. Both conversions preserve entrywise limits at fixed radius. Each shifted layer has squared norm at most $(K/\rho)\rho^{r+1}$. For $L\in S_{B'}$, move the translation average of the layer at $R_L-1$ into the whole-ring remainder. By contractivity and the triangle inequality, the new remainder has norm at most $\sqrt K(\rho^{R_L/2}+\rho^{(R_L-1)/2})$. Thus $K'=K(1+\rho^{-1/2})^2$ works for all layers and the remainder with the same $\rho$.

For each direction the norm bound $Ce^{-\mu r}$ with $C,\mu>0$ and the squared norm bound $K\rho^r$ are equivalent. Take $K=C^2,\ \rho=e^{-2\mu}$ or, conversely, $C=\sqrt K,\ \mu=-\tfrac12\log\rho$. Taking a common threshold or extending witnesses to shorter rings affects only finitely many lengths and leaves all limits unchanged.

With final density $z_L$ on the whole ring, dividing the translation sum by the length gives $X_L=\mathbb E_L(D_L+z_L)$. Translation averaging is idempotent and, as an average of unitary conjugations, cannot increase the normalized Hilbert–Schmidt norm. Thus $X_L$ is translation invariant and the remainder $\mathbb E_L(z_L)$ obeys the same bound. Conversely, taking $z_L=X_L-\mathbb E_L(D_L)$ recovers the equality by translation invariance.

For self-adjoint families $A,B$, cyclicity of the trace gives the covariance per site as $(V_L(A+B)-V_L(A)-V_L(B))/2$. The scalar limits thus determine all limiting covariance entries. With $\chi$ the resulting matrix, the limiting variance per site of a combination is $v^{\mathsf T}\chi v$. Hence the scalar test is equivalent to convergence of the covariance matrix per site to a strictly positive definite matrix.

Grabowski and Mathieu's heuristic test for periodic nearest-neighbor chains motivates the integrable label for a single additional direction. This version permits a conserved symmetry generator and leaves open whether there are further independent directions. [`Grabowski1995`, Conjecture 1 and Sec. 2.2](https://arxiv.org/pdf/hep-th/9412039v1#page=7)
