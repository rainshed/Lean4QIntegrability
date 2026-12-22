# A nontrivial physical local conserved quantity

English | [中文](physical_local_charge.zh.md)

Stable ID: `PhysicalLocalCharge`. Label: integrable. On every sufficiently long blockaded ring, a conserved quantity of uniformly bounded compressed range lies outside the span of the identity and the energy.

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
\exists k\in\mathbb N_0,\quad \exists B\in\mathbb N,\quad
\forall L\in S,\quad L\ge B\ \Longrightarrow\ E(H_L,k).
$$

One range bound $k$ must work for all allowed lengths at or above $B$. Each length can have its own witness $Q$.

For an equivalent test at a fixed length and range, set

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

A witness is precisely an element of $Z_{L,k}$ outside $\mathcal T_L$. Every trivial operator commutes with $H_L$, so $W_{L,k}\cap\mathcal T_L=Z_{L,k}\cap\mathcal T_L$. In finite dimension this intersection is a proper subspace of $Z_{L,k}$ exactly when $d_{L,k}>0$. Subtracting the dimension of the intersection also covers a scalar $H_L$ or $H_L\notin W_{L,k}$.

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
| $H_L=0$ for every $L\in S$. | The condition holds with $k=1$ and $B=2$. The occupation projector at site zero distinguishes the vacuum from the word with only that site excited, and commutes with $H_L$. |
| There are arbitrarily large odd and even allowed lengths. At every even allowed length $d_{L,1}>0$. For every fixed $k$, $d_{L,k}=0$ at all sufficiently large odd allowed lengths. | The condition fails. For every proposed $k,B$, some odd allowed length $L\ge B$ has no witness, despite the unbounded even subsequence with witnesses. |

## Sources and rationale

Grabowski and Mathieu propose a heuristic integrability test for translation-invariant periodic nearest-neighbor spin chains using an independent conserved quantity involving at most three consecutive sites at every length $L\ge3$. Their discussion of independence also considers lower-order symmetries. [`Grabowski1995`, Conjecture 1 and Sec. 2.2](https://arxiv.org/pdf/hep-th/9412039v1#page=7)

The project uses the integrable label in the limited sense of an extra local conservation law on the blockaded space. We allow any fixed range bound, measure locality after compression and exclude only the span of the identity and the Hamiltonian. A symmetry generator such as total occupation can qualify. Passing this test alone leaves the existence of a commuting hierarchy open.
