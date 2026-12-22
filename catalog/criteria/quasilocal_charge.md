# An additional quasilocal conserved quantity

English | [中文](quasilocal_charge.zh.md)

Stable ID: `QuasilocalCharge`. Label: integrable. On blockaded rings, the energy and one further conserved quantity must be additive, quasilocal and independent in their thermodynamic fluctuations.

## Criterion condition

$$
P_2(H).
$$

Count the energy as the first of the two directions. The other must commute exactly with it on every sufficiently long allowed ring, and every real linear combination with coefficients not both zero must have a strictly positive finite limiting variance per site.

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`). Its physical basis at length $L$ consists of all binary words with no adjacent ones, including across the closing bond. Let $I_L$ be the physical identity and $T_L$ shift each bit one site to the right. Use the normalized physical trace, centering and normalized Hilbert–Schmidt norm

$$
\tau_L(X)=\frac{\operatorname{Tr}_{\rm phys}X}{\dim\mathcal H_L^{\rm phys}},\qquad
\widehat X=X-\tau_L(X)I_L,\qquad
\|X\|_{2,L}^2=\tau_L(X^\dagger X).
$$

For each integer $m\ge2$ let $A_m=\{0,\ldots,m-1\}$, $S_B=\{L\in S:L\ge B\}$ and $R_L=\lfloor L/2\rfloor$. Define $P_m(H)$ by

$$
\exists B\in\mathbb N,\quad
\exists (C_a,\mu_a)_{a\in A_m}\in(\mathbb R_{>0}^2)^m,\quad
\exists Q,q,d,\quad \exists\chi\in\mathbb R^{m\times m},\qquad
\bigwedge_{i=1}^{5}\mathcal P_i .
$$

Here $Q_{a,L}$ and the density layers $q_{a,r,L}$ are physical operators for every $a\in A_m$, $L\in S_B$ and integer $0\le r\le R_L$. The local matrices $d_{a,r,L}$ are used for $r<R_L$. The five clauses $\mathcal P_i$ are as follows.

1. **Exact conservation.** For every $L\in S_B$ and all $a,b\in A_m$, require

   $$
   Q_{0,L}=H_L,\qquad Q_{a,L}^\dagger=Q_{a,L},\qquad [Q_{a,L},Q_{b,L}]=0 .
   $$

2. **Additivity and decay.** For all $a\in A_m$, $L\in S_B$ and integers $0\le r\le R_L$, require

   $$
   \widehat Q_{a,L}=\sum_{j=0}^{L-1}T_L^j
      \left(\sum_{s=0}^{R_L}q_{a,s,L}\right)T_L^{-j},\qquad
   \|q_{a,r,L}\|_{2,L}\le C_a e^{-\mu_a r}.
   $$

   Each pair of constants works for all lengths and radii of its direction, including the energy for $a=0$. The norm bound applies to each layer itself.

3. **Position and support.** For every $a\in A_m$, $L\in S_B$ and integer $0\le r<R_L$, read $I=(-r,\ldots,0,\ldots,r)$ in this order modulo $L$. Let $W_r$ be the binary words of length $2r+1$ with no adjacent ones. Check only the bonds inside the interval, with no extra bond between the endpoints. The complex matrix $d_{a,r,L}$ has rows and columns indexed by $W_r$. An entry is zero unless the row and column words agree at each endpoint. At $r=0$ this requires a diagonal matrix. For all allowed ring words $x,y$, require

   $$
   \langle y\rvert q_{a,r,L}\lvert x\rangle
   =\mathbf 1_{\{y_{I^c}=x_{I^c}\}}\,d_{a,r,L}(y_I,x_I).
   $$

   The final layer $r=R_L$ may act on the whole ring and must still satisfy clause 2.

4. **Fixed-radius limit.** For every $a\in A_m$, fixed integer $r\ge0$ and $u,v\in W_r$, the following limit exists in $\mathbb C$.

   $$
   \lim_{\substack{L\to\infty\\L\in S_B,\ R_L>r}}d_{a,r,L}(u,v).
   $$

5. **Thermodynamic independence.** For every $a,b\in A_m$, the centered covariance per site must converge along all allowed lengths at or above the threshold to a finite entry of a strictly positive definite matrix.

   $$
   \chi_{ab}=\lim_{\substack{L\to\infty\\L\in S_B}}
      \frac{\tau_L(\widehat Q_{a,L}\widehat Q_{b,L})}{L},\qquad
   \chi=\chi^{\mathsf T},\qquad
   \forall v\in\mathbb R^m\setminus\{0\},\quad v^{\mathsf T}\chi v>0 .
   $$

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
| $H_L$ is scalar at arbitrarily large allowed lengths. | The condition fails. Along that subsequence the energy variance vanishes, contradicting $\chi_{00}>0$. |
| A proposed second direction has $Q_{1,L}=H_L+\alpha_L I_L$ for all sufficiently large allowed lengths, with arbitrary $\alpha_L\in\mathbb R$. | This candidate fails clause 5. Centering gives identical columns of $\chi$ if the limits exist. |
| A candidate pair satisfies clauses 1–4 and has limiting covariance $\chi=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$. | The condition holds. The leading principal minors are $2$ and $1$, so orthogonality is unnecessary. |

## Sources and rationale

The project developed the five clauses to test additive conserved quantities on blockaded rings, including those defined through a full matrix logarithm. The trace counts allowed words uniformly. Fixing the endpoints lets each interval matrix act independently of the exterior while preserving the blockade. The fixed-radius limits compare the same local coefficients as the ring grows.

Ilievski, Medenjak, Prosen and Zadnik discuss translation sums, extensive fluctuations and exponential Hilbert–Schmidt decay for orthogonal density components on tensor-product lattices. Here the layers may depend on length and need not be mutually orthogonal. We center the total quantities, use the uncentered normalized physical norm on the layers and impose a joint covariance test. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

Grabowski and Mathieu use an independent local conserved quantity on periodic nearest-neighbor chains as a heuristic test in Conjecture 1. That motivates the integrable label for this project's two-direction test. Here we impose exact commutation at all sufficiently large allowed sizes and use covariance to test linear independence from energy. A conserved symmetry generator can qualify. Passing this test alone leaves the existence of further independent directions open. [`Grabowski1995`, Conjecture 1 and Sec. 2.2](https://arxiv.org/pdf/hep-th/9412039v1#page=7)
