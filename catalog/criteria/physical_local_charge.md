# A nontrivial physical local conserved quantity

English | [中文](physical_local_charge.zh.md)

Stable ID: `PhysicalLocalCharge`. Label: integrable. At every sufficiently large allowed length, a conserved quantity of uniformly bounded compressed range lies outside the span of the identity and the energy.

## Criterion condition

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`) with allowed lengths $S$. Use the boundary and physical spaces fixed by the model. At each $L\in S$ let $J_L:\mathcal H_L^{\mathrm{phys}}\to V^{\otimes L}$ be the specified isometric embedding and $I_L$ the identity on $\mathcal H_L^{\mathrm{phys}}$. Set

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\},\qquad
\mathcal T_L=\operatorname{span}_{\mathbb C}\{I_L,H_L\}.
$$

Here $k$ is a nonnegative integer. The full-chain local space $\mathcal L_{L,k}$ (`localSpace`) is the complex span of the identity and all operators supported within at most $k$ consecutive sites. The chosen boundary determines which sites are consecutive. The image $W_{L,k}$ of $\mathcal L_{L,k}$ under compression is the compressed local space (`compressedLocalSpace`). The trivial operators (`trivialCharge`) are $\alpha I_L+\beta H_L$ for $\alpha,\beta\in\mathbb C$ that may depend on the length and the operator.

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
| On-site degrees of freedom | Any |
| Boundary | Any |
| Physical constraint | Any |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. All sites and lengths share one finite-dimensional on-site space $V=\mathbb C^d$ with $d\ge2$.
3. For every $L\in S$, the model specifies a nonzero physical space $\mathcal H_L^{\mathrm{phys}}$ and its isometric embedding $J_L$ into the full chain. Without a physical constraint, take $\mathcal H_L^{\mathrm{phys}}=V^{\otimes L}$ and $J_L=I_L$. The test uses this entire physical space without choosing a further sector.
4. For each $L\in S$, the Hamiltonian $H_L$ is self-adjoint on $\mathcal H_L^{\mathrm{phys}}$.
5. The same boundary determines the intervals in $\mathcal L_{L,k}$ and the boundary terms of $H_L$. Apply the test separately for each boundary.

## Test cases

The cases below test the choice of physical space and the order of the quantifiers.

| Case | Expected result |
| --- | --- |
| At $k=0$, can there be an extra direction? | No. $d_{L,0}=0$ for every $L\in S$ because $W_{L,0}=\mathbb C I_L$. |
| $H_L=0$ for every $L\in S$, and $W_{L,1}$ contains a nonscalar operator at every sufficiently large allowed length. | The condition holds with $k=1$. Each such operator commutes with $H_L$ and lies outside $\mathcal T_L=\mathbb C I_L$. |
| $H_L=0$ and $\dim\mathcal H_L^{\mathrm{phys}}=1$ for every $L\in S$. | The condition fails. Every operator on the physical space is scalar, so $d_{L,k}=0$ for every $k$. |
| There are arbitrarily large odd and even allowed lengths. At every even allowed length $d_{L,1}>0$. For every fixed $k$, $d_{L,k}=0$ at all sufficiently large odd allowed lengths. | The condition fails. For every proposed $k,B$, some odd allowed length $L\ge B$ has no witness, despite the unbounded even subsequence with witnesses. |

## Sources and rationale

Grabowski and Mathieu propose a heuristic integrability test for translation-invariant periodic nearest-neighbor spin chains using an independent conserved quantity involving at most three consecutive sites at every length $L\ge3$. Their discussion of independence also considers lower-order symmetries. [`Grabowski1995`, Conjecture 1 and Sec. 2.2](https://arxiv.org/pdf/hep-th/9412039v1#page=7)

With $J_L=I_L$ we recover $W_{L,k}=\mathcal L_{L,k}$. For a periodic spin-$1/2$ chain with nearest-neighbor blockade, the physical basis consists of all binary words with no adjacent ones, including across the closing bond. Let $J_L$ send each allowed word to the same word in the full chain. This gives exactly the same $W_{L,k}$ and $E(H_L,k)$ as the blockade formulation at every length and range. The length quantifiers are unchanged.

The project uses the integrable label in the limited sense of an extra local conservation law on the specified physical space. We allow any fixed range bound, measure locality after compression and exclude only the span of the identity and the Hamiltonian. A symmetry generator such as total occupation can qualify. Passing this test alone leaves the existence of a commuting hierarchy open.
