# Absence of nontrivial physical local conserved quantities

English | [中文](physical_local_charge_absence.zh.md)

Stable ID: `PhysicalLocalChargeAbsence`. Label: nonintegrable. At each fixed compressed range, every conserved quantity on every sufficiently long blockaded ring lies in the span of the identity and the energy.

## Criterion condition

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`) with allowed lengths $S$. At each length let $J_L$ embed the physical basis of allowed words into the full chain by keeping each word unchanged. On the physical space, with identity $I_L$, set

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\},\qquad
\mathcal T_L=\operatorname{span}_{\mathbb C}\{I_L,H_L\}.
$$

Here $k$ is a nonnegative integer. The full-chain local space $\mathcal L_{L,k}$ (`localSpace`) is the complex span of the identity and all operators supported within at most $k$ consecutive sites on the ring. Its image $W_{L,k}$ is the compressed local space (`compressedLocalSpace`). The trivial operators (`trivialCharge`) are $\alpha I_L+\beta H_L$ for $\alpha,\beta\in\mathbb C$ that may depend on the length and the operator.

For a fixed allowed length $L$ and range bound $k$, define

$$
E(H_L,k)\ \Longleftrightarrow\
\exists Q\in W_{L,k},\quad [H_L,Q]=0\ \land\ Q\notin\mathcal T_L.
$$

The candidate $Q$ is an arbitrary complex operator in $W_{L,k}$. It need not be self-adjoint or translation invariant. Coefficients may vary by position and length. The commutator is evaluated on the physical space. A full-chain representative $A$ need neither preserve that space nor satisfy a conservation equation.

The criterion requires

$$
\forall k\in\mathbb N_0,\quad \exists B\in\mathbb N,\quad
\forall L\in S,\quad L\ge B\ \Longrightarrow\ \neg E(H_L,k).
$$

For each range bound $k$, every allowed length at or above a common threshold $B$ must exclude all nontrivial candidates of that range. The threshold may depend on $k$.

Negating “there exists a fixed $k$ such that $E(H_L,k)$ holds at all sufficiently large allowed lengths” gives a weaker requirement. That negation requires only that for each $k$, $\neg E(H_L,k)$ hold on some unbounded subset of $S$.

For an equivalent test at a fixed length and range, set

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

The absence of a witness means that every $Q\in W_{L,k}$ with $[H_L,Q]=0$ belongs to $\mathcal T_L$. Every trivial operator commutes with $H_L$, so $W_{L,k}\cap\mathcal T_L=Z_{L,k}\cap\mathcal T_L$. In finite dimension this intersection equals $Z_{L,k}$ exactly when $d_{L,k}=0$. Subtracting the dimension of the intersection also covers a scalar $H_L$ or $H_L\notin W_{L,k}$.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Nearest-neighbor blockade on the full set of allowed ring words |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. For each $L\in S$, the physical space has an orthonormal basis indexed by all binary words with no adjacent ones, including across the closing bond. The physical Hamiltonian $H_L$ is self-adjoint.

## Test cases

The cases below are conditional tests of the quantifiers.

| Case | Expected result |
| --- | --- |
| At $k=0$, can there be an extra direction? | No. $d_{L,0}=0$ for every $L\in S$ because $W_{L,0}=\mathbb C I_L$. |
| For all $k$ and $L\in S$ with $L>2k$, $d_{L,k}=0$. | The condition holds with $B=2k+1$ for each $k$. |
| There are arbitrarily large odd and even allowed lengths. At every even allowed length $d_{L,1}>0$. For every fixed $k$, $d_{L,k}=0$ at all sufficiently large odd allowed lengths. | The condition fails at $k=1$. For every proposed threshold there is a counterexample at an even allowed length above it. |

## Sources and rationale

Park and Lee use the absence of nontrivial local conserved quantities as a test of nonintegrability for a periodic PXP chain. Their main result addresses lengths $4\le\ell<L/2$. They use Pauli-string commutator equations and call an operator trivial if it vanishes in the constrained subspace. Their supplement discusses operators without translation invariance and the treatment of trivial operators. [`Park2025`, Model and Notations, Main Result, Eqs. (1)–(3) and Supplemental Material, Secs. 3 and 7](https://arxiv.org/pdf/2403.02335v4)

The project's nonintegrable label refers to exclusion at every fixed compressed range, including $k=1,2,3$. We test commutation only on the physical space and count all of $\mathcal T_L$ as trivial there. Relating the cited equations to this condition requires a separate argument about representatives, their ranges, the short-range cases and the length thresholds. The test makes no claim about quantities with spatial tails.
