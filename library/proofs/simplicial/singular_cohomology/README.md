# singular_cohomology — real singular cochains, small simplices and evaluation on homology

Real cochains are arbitrary functions on singular simplices, normalized to zero elsewhere. The cochains are read as the dual of the free chains: for every record K of singular simplices with faces and degeneracies, `singular_cochain_complex_of(K)` is the real dual `free_dual_complex` of K's real chains `simplicial_chain_complex(real_ring, K)` based by the identity on its simplices, and cohomology.go reads the cochain complex, the restriction of cochains and their pullback off that duality. The same construction accepts the smooth singular simplicial subset. Restriction to the simplices small for an open cover preserves cohomology; the simplicial subsets the restrictions read, the simplices inside a set and those small for a cover, are simplicial/singular_set's. Evaluation is the dual's evaluation, and identifies cohomology with the real dual of homology.

## The definitions (definitions.go)

| constant | reading |
|---|---|
| `singular_cochain_complex_of(K)` | in degree k the real functions vanishing off `K.simplices(k)`, with pointwise operations; the coboundary of c is `real_sum({i \| i ≤ k + 1}, λi. (-&1)^i * c(K.d(k + 1, i, σ)))` at a (k + 1)-simplex σ and 0 off them |
| `singular_cochain_complex(T)` | `singular_cochain_complex_of(singular_set(T))` |
| `singular_cochain_pullback_of(K, f, k, c, σ)` | `COND(σ ∈ K.simplices(k), c(singular_map(f, k, σ)), &0)` |
| `singular_cohomology_pullback(T, f)` | `cohomology_map(singular_cochain_complex(T), singular_cochain_pullback_of(singular_set(T), f))` |
| `singular_cochain_restriction(K, k, c)` | `normalize_on(K.simplices(k), &0, c)` |
| `singular_cohomology_restriction(K)` | `cohomology_map(singular_cochain_complex_of(K), singular_cochain_restriction(K))` |
| `singular_cohomology_evaluation(K, k)` | `free_dual_evaluation(real_ring, regular_module(real_ring), simplicial_chain_complex(real_ring, K), λn a. a, k)`: a class s goes to the functional that pairing with a cocycle chosen in s induces on the homology of K's real chains in degree k, 0 off the homology classes |
| `singular_betti(T, k)` | `module_dim(real_ring, homology_module(singular_complex(real_ring, T), k))` |
| `singular_euler(T, n)` | `real_sum({k \| k ≤ n}, λk. (-&1)^k * &singular_betti(T, k))` |

## The cochains as a dual (cohomology.go)

In the rows below «chains» is K's real chains,
`simplicial_chain_complex(real_ring, K)`, and «pairing» is the free lift
`free_lift(&0, real_add, &0, real_mul)`:
a k-cochain c and a k-chain z pair by ⟨c, z⟩ = `«pairing»(c, z)`, the
sum Σ_σ z(σ) c(σ) over the finite support of z.

| member | statement |
|---|---|
| `CochainsFreeDual` | `singular_cochain_complex_of(K) = free_dual_complex(real_ring, regular_module(real_ring), «chains», K.simplices, λn a. a, λn a. a)` for every K, simplicial or not |
| `CochainComplex` | `simplicial_set(K) ⇒ cochain_complex(real_ring, singular_cochain_complex_of(K))` |
| `RestrictionFreeDual` | `free_dual_map(real_ring, regular_module(real_ring), K.simplices, λn a. a, λn z. z, λn z. z) = singular_cochain_restriction(K)`: restriction to the simplices of K is the dual of the identity on chains |
| `PullbackCochain` | `simplicial_map(K, L, singular_map(f)) ⇒ cochain_map(real_ring, singular_cochain_complex_of(L), singular_cochain_complex_of(K), singular_cochain_pullback_of(K, f))` |
| `PullbackFreeDual` | `free_dual_map(real_ring, regular_module(real_ring), K.simplices, λn a. a, λn z. z, λn. free_pushforward(real_ring, singular_map(f, n))) = singular_cochain_pullback_of(K, f)`: the pullback along f is the transpose of the pushforward of chains along f |
| `ChainHomotopicPullback` | Simplicial maps singular_map(f), singular_map(g) whose chain pushforwards are chain homotopic induce the same pullback on cohomology |
| `CochainFunctionModule` | In each degree the singular cochains are the module of real functions on the simplices, extended by zero |
| `RestrictionCochainMap` | Restricting singular cochains to a simplicial subset K' of K (`simplicial_subset(K, K')`) is a cochain map |
| `SubspaceComplex` | The singular cochain complex of a subspace is the cochain complex of the space's singular simplices inside it |
| `EdgeCoboundary` | `σ ∈ K.simplices(1) ⇒ singular_cochain_complex_of(K).d(0, c, σ) = c(K.d(1, 0, σ)) - c(K.d(1, 1, σ))`: the coboundary of a 0-cochain at an edge is its value at one end minus its value at the other |
| `RestrictedSetWhole` | Restricting a set of singular simplices of T to the whole space keeps it |
| `PairingExtendsCochain` | ⟨c, ·⟩ is linear from the k-chains, `complex_module(«chains», k)`, to `regular_module(real_ring)`, and takes the value c(σ) at the generator of each simplex σ |
| `PairingCochainLinear` | for a k-chain z, ⟨c + d, z⟩ = ⟨c, z⟩ + ⟨d, z⟩ and ⟨r c, z⟩ = r ⟨c, z⟩, the operations those of `singular_cochain_complex_of(K)` |
| `CoboundaryPairing` | for every K and every (k + 1)-chain y, ⟨δc, y⟩ = ⟨c, ∂y⟩, δ the coboundary of `singular_cochain_complex_of(K)` and ∂ the boundary of «chains» |

The pairing laws are read off the duality, so they stand here beside it,
for every K, simplicial or not: the pairing is the free lift, linear in the
chain (`free_module.FreeLiftHom`) and in the cochain
(`free_module.FreeLiftMapLinear`); and the coboundary is the transpose of the
boundary (`CochainsFreeDual`), which a transpose is under the pairing
(`free_module.HomPrecomposePairing`).

## Evaluation and the universal coefficient theorem (universal_coefficient.go)

The singular cochains are the dual of the real chains based by the
simplices (`CochainsFreeDual`) and the singular evaluation is the dual's, so
these are the theorems of algebra/module/free_complex_duality at that
instance: evaluation reads the pairing at representatives
(`FreeDualEvaluationOfClasses`), and over the field ℝ it identifies the
cohomology with the full algebraic dual of the homology
(`FreeDualUniversalCoefficient`).

| member | statement |
|---|---|
| `EvaluationRepresentatives` | `simplicial_set(K)`, s a cohomology class and t a homology class of degree k, c ∈ s and z ∈ t ⇒ `singular_cohomology_evaluation(K, k, s, t)` = ⟨c, z⟩ |
| `EvaluationOfClasses` | `simplicial_set(K)`, c a k-cocycle and z a k-cycle ⇒ the class of c evaluates on the class of z to ⟨c, z⟩ |
| `UniversalCoefficient` | `simplicial_set(K) ⇒ module_isomorphism(real_ring, cohomology_module(singular_cochain_complex_of(K), k), hom_module(real_ring, homology_module(«chains», k), regular_module(real_ring)), singular_cohomology_evaluation(K, k))` |
| `TopologicalUniversalCoefficient` | Evaluation identifies real singular cohomology of a space with the full algebraic dual of its real singular homology, in every degree |

## Small cochains (small_cochains.go)

In the rows below «chains of K'» is `simplicial_chain_complex(real_ring, K')`,
the real chains of K' as «chains» is K's; «small» is the simplicial set
`singular_small_set(K, 𝒰)` of the simplices of K small for 𝒰, at
`K = singular_set(T)` in `SmallCochainsQuasiIsomorphism`; and
`«singular and affine-closed»(T, K)`, an entry of the chapter's table as of
singular_homology's, is the condition the small-chains theorem puts on K: its
simplices are singular simplices of T, and it is closed under reading through
affine simplices.

| member | statement |
|---|---|
| `RestrictionCohomologyIsomorphism` | `chain_complex(real_ring, «chains») ∧ chain_complex(real_ring, «chains of K'») ∧ chain_homotopy_equivalence(real_ring, «chains of K'», «chains», λn z. z, ρ) ⇒ module_isomorphism(real_ring, cohomology_module(singular_cochain_complex_of(K), k), cohomology_module(singular_cochain_complex_of(K'), k), singular_cohomology_restriction(K', k))` |
| `SmallCochainsQuasiIsomorphismOf` | `«singular and affine-closed»(T, K) ∧ K.d = singular_set(T).d ∧ simplicial_set(K) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ module_isomorphism(real_ring, cohomology_module(singular_cochain_complex_of(K), k), cohomology_module(singular_cochain_complex_of(«small»), k), singular_cohomology_restriction(«small», k))`: restricting the cochains of K to its small simplices is an isomorphism in cohomology, the small chains including into the chains of K by a chain homotopy equivalence |
| `SmallCochainsQuasiIsomorphism` | `𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ module_isomorphism(real_ring, cohomology_module(singular_cochain_complex(T), k), cohomology_module(singular_cochain_complex_of(«small»), k), singular_cohomology_restriction(«small», k))`: restricting the singular cochains to the simplices small for an open cover is an isomorphism in cohomology, `SmallCochainsQuasiIsomorphismOf` at the singular set |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
