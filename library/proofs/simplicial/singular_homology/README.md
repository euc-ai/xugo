# singular_homology — the singular chains of a space with coefficients in a ring, homotopy invariance, small simplices and the Mayer–Vietoris sequence

The singular chains of a space with coefficients in a commutative ring R
are simplicial_chain's chains on its singular simplicial set,
`simplicial_chain_complex(R, singular_set(T))`: the free modules on the
singular simplices with the alternating sum of the faces for boundary. `singular_complex(R, T)` names that
complex; its homology is `homology_module(singular_complex(R, T), n)`,
and a continuous map acts on it through the pushforward of the simplicial
map it induces, `λn. free_pushforward(R, singular_map(f, n))`, a chain
map. The chain algebra — the free chains, chain homotopies and the long
exact sequence of a short exact sequence of complexes — is read from
algebra/module and simplicial/, at the singular simplicial set, and so are
the facts about free modules the subdivision argument needs: a linear
extension carries the chains on one set into the chains on another, a
homomorphism of all chains restricts to the chains on a set, a linear
extension that vanishes on the generators vanishes (algebra/module/free_module),
and the boundary of any face maps is linear (simplicial/simplicial_chain).
The geometry of the subdivision of the standard simplex is
simplicial/affine_subdivision's.

Three theorems carry the geometry. Homotopic maps induce chain homotopic
chain maps, by the prism that cuts Δⁿ × ⟦0, 1⟧ into n + 1 simplices; so a
homotopy equivalence induces isomorphisms in homology, and a contractible
space, homotopy equivalent to a point whose chains are those of a
constant simplicial set, has no homology above degree 0. A nonempty
path-connected space has R for its homology in degree 0, the coefficient
sum of a 0-chain. And the chains of simplices each inside a member of an
open cover compute the same homology as all chains: barycentric
subdivision shrinks every simplex below a Lebesgue number of the cover,
and is chain homotopic to the identity.

For a space covered by two open sets the small chains are the sums of
chains in the one and in the other, which makes a short exact sequence
with the chains of the two sets and of their intersection; its long
exact sequence is the Mayer–Vietoris sequence. Where the two sets have
no homology in two consecutive degrees, the connecting map identifies the
homology of the union one degree up with that of the intersection —
the step the spheres are computed by (vector/sphere).

## The definitions

| constant | entry (file) | reading |
|---|---|---|
| `singular_complex(R, T)` | `SingularComplexDef` (definitions.go) | `simplicial_chain_complex(R, singular_set(T))` |
| `singular_affine_simplex(σ, m, w)` | `SingularAffineSimplexDef` (subdivision.go) | σ read through the affine m-simplex with vertices w, `normalize_on(euclidean_simplex(m), junk, σ ∘ affine_map(m, w))` |
| `singular_subdivision(R, k, σ)` | `SingularSubdivisionDef` (subdivision.go) | the barycentric subdivision of Δᵏ pushed forward along w ↦ `singular_affine_simplex(σ, k, w)` |
| `singular_subdivision_homotopy(R, k, σ)` | `SingularSubdivisionHomotopyDef` (subdivision.go) | the homotopy of Δᵏ between the identity and its subdivision, pushed forward along w ↦ `singular_affine_simplex(σ, k + 1, w)` |
| `subdivision_small(𝒰, σ, k, m)` | `SubdivisionSmallDef` (depth.go) | every simplex of the m-th iterated subdivision of Δᵏ, read through σ, has its image in a member of 𝒰 |
| `subdivision_depth(𝒰, σ, k)` | `SubdivisionDepthDef` (depth.go) | the least m with `subdivision_small(𝒰, σ, k, m)` |
| `small_chain_homotopy(R, 𝒰, k, σ)` | `SmallChainHomotopyDef` (small_chains.go) | `«homotopy sum»(k, subdivision_depth(𝒰, σ, k), delta_at(σ))`: H Sʳ at σ summed over r below the depth of σ |
| `small_chain_retraction(R, 𝒰, d, n, z)` | `SmallChainRetractionDef` (small_chains.go) | z in degree 0; in degree n + 1, z less ∂D(z) + D(∂z), D the linear extension of `small_chain_homotopy` and ∂ the boundary of the face maps d |

## The chapter's abbreviations (family.go)

| name | stands for |
|---|---|
| `«lift»` | `free_lift(R.zero, fun_add(R.add), fun_zero(R.zero), fun_smul(R.mul))`, the linear extension of a map on generators |
| `«subdivision»`, `«homotopy»` | `λn τ. singular_subdivision(R, n, τ)` and `λn τ. singular_subdivision_homotopy(R, n, τ)`: S and H in degree n |
| `«iterate»` | `λn. function_iterate(«lift»(«subdivision»(n)))`: the iterates Sʳ |
| `«small homotopy»` | `λn. «lift»(λσ. small_chain_homotopy(R, 𝒰, n, σ))`: D |
| `«homotopy sum»` | `λn p w. module_sum(…, {r \| r < p}, λr. «lift»(«homotopy»(n), «iterate»(n, r, w)))`: H Sʳ at w summed over r < p |
| `«boundary»`, `«boundary of K»` | `simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, singular_set(T).d)`, and the same at `K.d` |
| `«through σ»` | `λn w. singular_affine_simplex(σ, n, w)`: σ read through the affine n-simplices of its standard simplex |
| `«affine boundary»` | `simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, λn. tuple_delete)`: the boundary of the chains of vertex lists |
| `«vertexwise»(L, w)` | `λj. L(w(j))`: a map of ℝⁿ applied to each vertex of a vertex list |
| `«affine-closed»(K)` | K is closed under reading through affine simplices: `σ ∈ K.simplices(k) ∧ w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ singular_affine_simplex(σ, m, w) ∈ K.simplices(m)` |
| `«singular and affine-closed»(T, K)` | `(∀k. K.simplices(k) ⊆ singular_simplices(T, k)) ∧ «affine-closed»(K)` |

## Singular homology (singular_homology.go)

| member | statement |
|---|---|
| `SingularChainComplex` | `comm_ring_on(R) ⇒ chain_complex(R, singular_complex(R, T))` |
| `SingularChainMap` | `comm_ring_on(R) ∧ continuous_map(T, S, f) ⇒ chain_map(R, singular_complex(R, T), singular_complex(R, S), λn. free_pushforward(R, singular_map(f, n)))` — card |
| `SingularHomotopyChainHomotopy` | `comm_ring_on(R) ∧ homotopic_rel(T, S, ∅, f, g) ⇒ ∃h. chain_homotopy(R, singular_complex(R, T), singular_complex(R, S), λn. free_pushforward(R, singular_map(f, n)), λn. free_pushforward(R, singular_map(g, n)), h)` — card |
| `HomotopyEquivalenceHomology` | `comm_ring_on(R) ∧ homotopy_equivalence(T, S, f, g) ⇒ module_isomorphism(R, homology_module(singular_complex(R, T), n), homology_module(singular_complex(R, S), n), homology_map(singular_complex(R, S), λk. free_pushforward(R, singular_map(f, k)), n))` — card |
| `ContractibleAcyclic` | `comm_ring_on(R) ∧ contractible_space(T) ⇒ cycles(singular_complex(R, T), n + 1) = boundaries(singular_complex(R, T), n + 1)` — card |
| `PathConnectedZerothHomology` | `comm_ring_on(R) ∧ path_connected_in(T, ⋃T) ∧ x ∈ ⋃T ⇒ module_isomorphic(R, homology_module(singular_complex(R, T), 0), regular_module(R))` — card |
| `SmallChainsQuasiIsomorphism` | `comm_ring_on(R) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ quasi_isomorphism(R, simplicial_chain_complex(R, singular_small_set(singular_set(T), 𝒰)), singular_complex(R, T), λn z. z)`: the inclusion of the small chains, `SmallChainsQuasiIsomorphismOf` at the singular set |
| `MayerVietorisDiagonal` | `comm_ring_on(R)`, u and v open with `⋃T ⊆ u ∪ v`, cycles = boundaries for u and for v in degrees n + 1 and n + 2 ⇒ `module_isomorphic(R, homology_module(singular_complex(R, T), n + 2), homology_module(singular_complex(R, subtopology(T, u ∩ v)), n + 1))` — card |

## Subdivision of singular simplices (subdivision.go)

| member | statement |
|---|---|
| `AffineClosedSingularSet` | `σ ∈ singular_simplices(T, k) ∧ w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ singular_affine_simplex(σ, m, w) ∈ singular_simplices(T, m)` |
| `SingularSetAffineClosed` | `«singular and affine-closed»(T, singular_set(T))`: the singular set is a family of the kind the small-chains theorems read |
| `SingularAffineFace` | `i ≤ m + 1 ⇒ singular_set(T).d(m + 1, i, singular_affine_simplex(σ, m + 1, w)) = singular_affine_simplex(σ, m, tuple_delete(i, w))` |
| `SingularAffineCoface` | for w an affine m-simplex of Δᵏ, the i-th face of σ read through w is σ read through the cofaces δⁱ of w's vertices |
| `SingularAffineIdentity` | `normalize_on(euclidean_simplex(k), junk, σ) = σ ⇒ singular_affine_simplex(σ, k, standard_vertices(k)) = σ`: a singular simplex read through the standard vertices is itself |
| `SingularAffineImage` | `w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ image(singular_affine_simplex(σ, m, w), euclidean_simplex(m)) ⊆ image(σ, euclidean_simplex(k))` |
| `SingularAffineCompose` | `w ∈ affine_simplices(euclidean_simplex(n), m) ⇒ singular_affine_simplex(singular_affine_simplex(σ, n, v), m, w) = singular_affine_simplex(σ, m, «vertexwise»(affine_map(n, v), w))` |
| `SingularSubdivisionNatural` | for v an affine k-simplex, the subdivision and the homotopy of σ read through v are those of v pushed forward along w ↦ σ read through w |
| `SingularAffinePushforwardBoundary` | pushing an (m + 1)-chain c of vertex lists forward through any map σ, w ↦ σ read through w, commutes with the boundary |
| `SingularSubdivisionChains` | `«affine-closed»(K) ∧ σ ∈ K.simplices(k) ⇒` the subdivision of σ is a k-chain of K and its homotopy a (k + 1)-chain of K, and both are chains of simplices with image inside that of σ |
| `SingularBoundaryThroughStandard` | `normalize_on(euclidean_simplex(k + 1), junk, σ) = σ ⇒` the boundary of σ is the boundary of the standard vertices of Δᵏ⁺¹ pushed forward through σ |
| `SingularSubdivisionChainMap` | `normalize_on(euclidean_simplex(k + 1), junk, σ) = σ ⇒ «boundary»(k + 1, singular_subdivision(R, k + 1, σ)) = «lift»(«subdivision»(k), «boundary»(k + 1, delta_at(σ)))` |
| `SingularSubdivisionHomotopy` | `normalize_on(euclidean_simplex(k + 1), junk, σ) = σ ⇒ fun_add(«boundary»(k + 2, singular_subdivision_homotopy(R, k + 1, σ)), «lift»(«homotopy»(k), «boundary»(k + 1, delta_at(σ)))) = fun_add(delta_at(σ), fun_neg(singular_subdivision(R, k + 1, σ)))` |
| `SingularSubdivisionVertex` | `normalize_on(euclidean_simplex(0), junk, σ) = σ ⇒ singular_subdivision(R, 0, σ) = delta_at(σ) ∧ singular_subdivision_homotopy(R, 0, σ) = fun_zero(R.zero)` |

## The depth of a simplex (depth.go)

| member | statement |
|---|---|
| `SubdivisionEventuallySmall` | `σ ∈ singular_simplices(T, k) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ ∃m. subdivision_small(𝒰, σ, k, m)` |
| `SubdivisionSmallMono` | `subdivision_small(𝒰, σ, k, m) ⇒ subdivision_small(𝒰, σ, k, m + 1)` |
| `SubdivisionSmallAbove` | `subdivision_small(𝒰, σ, k, m) ∧ m ≤ n ⇒ subdivision_small(𝒰, σ, k, n)` |
| `SubdivisionSmallFace` | `i ≤ k + 1 ∧ subdivision_small(𝒰, σ, k + 1, m) ⇒ subdivision_small(𝒰, singular_set(T).d(k + 1, i, σ), k, m)` |
| `SubdivisionDepthLeast` | `subdivision_small(𝒰, σ, k, m) ⇒ subdivision_small(𝒰, σ, k, subdivision_depth(𝒰, σ, k)) ∧ subdivision_depth(𝒰, σ, k) ≤ m` |
| `SubdivisionSmallIffDepth` | `σ ∈ singular_simplices(T, k) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ (subdivision_small(𝒰, σ, k, m) ⇔ subdivision_depth(𝒰, σ, k) ≤ m)` |
| `SubdivisionSmallZero` | `subdivision_small(𝒰, σ, k, 0) ⇔ ∃u. u ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ u` |
| `SubdivisionDepthZero` | `σ ∈ singular_simplices(T, k) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ (subdivision_depth(𝒰, σ, k) = 0 ⇔ ∃u. u ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ u)` |
| `SubdivisionDepthFace` | `i ≤ k + 1 ∧ σ ∈ singular_simplices(T, k + 1) ∧ 𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒ subdivision_depth(𝒰, singular_set(T).d(k + 1, i, σ), k) ≤ subdivision_depth(𝒰, σ, k + 1)` |

## Small chains (small_chains.go)

K is a family of singular simplices of the space T closed under reading
through affine simplices of the standard simplex,
`«singular and affine-closed»(T, K)`, and carrying the faces of the
singular set (`K.d = singular_set(T).d`); the singular set itself is one.
The small chains, `simplicial_chain_complex(R, singular_small_set(K, 𝒰))`,
are the chains on the simplices of K each with image inside a member of the
cover 𝒰, and the chains of K are `simplicial_chain_complex(R, K)`, both with
K's faces.

| member | statement |
|---|---|
| `SmallChainsComplex` | for K as above, the small chains form a chain complex |
| `SmallChainsHomotopyEquivalence` | for K as above, `𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒` the inclusion of the small chains into `simplicial_chain_complex(R, K)` is a chain homotopy equivalence, `small_chain_retraction(R, 𝒰, K.d)` its inverse |
| `SmallChainsQuasiIsomorphismOf` | for K as above a simplicial set, `𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒` the inclusion of the small chains into `simplicial_chain_complex(R, K)` is a quasi-isomorphism: a chain homotopy equivalence of two chain complexes, the chains of K one because K is a simplicial set |
| `SmallChainsHomotopyEquivalenceSingular` | `𝒰 ⊆ T ∧ ⋃T ⊆ ⋃𝒰 ⇒` the same at the singular set: the inclusion of `simplicial_chain_complex(R, singular_small_set(singular_set(T), 𝒰))` into `singular_complex(R, T)` is a chain homotopy equivalence, `small_chain_retraction(R, 𝒰, singular_set(T).d)` its inverse |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
