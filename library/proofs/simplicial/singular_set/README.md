# singular_set — the singular simplicial set of a space, a Kan complex whose homotopy groups are the space's

A singular n-simplex of a space is a continuous map of the standard
n-simplex Δⁿ (vector/euclidean_simplex), read as a subspace of ℝⁿ⁺¹,
into the space, normalized to `junk` off the simplex as continuous's
hom sets are, so that it is determined by its values on Δⁿ:
`singular_simplices(T, n)`, the hom set
`continuous_hom_set(subtopology(euclidean_topology(n + 1), euclidean_simplex(n)), T)`.
The singular simplicial set `singular_set(T)` is the record
`mk_simplicial` of these sets with faces and degeneracies by
precomposition — the i-th face of an n-simplex σ is σ after the i-th
coface of Δⁿ⁻¹, the i-th degeneracy σ after the i-th codegeneracy of
Δⁿ⁺¹, each normalized again — so its simplicial identities are the
cosimplicial identities of the standard simplices. A continuous map acts
by postcomposition, `singular_map(f)`, a simplicial map, functorially.

The singular simplices of a subspace are those of the space whose image
lies in it, so the singular set of a subspace is the space's restricted to
them: `singular_restricted_set(K, U)` keeps the simplices of K with image
in U, and `singular_small_set(K, 𝒰)` those with image inside a member of
the cover 𝒰, each with K's faces and degeneracies. The 0-simplices are the
constant maps at the points. A horn of singular simplices pastes, over the
finitely many closed faces of the horn of Δⁿ⁺¹, into one continuous map,
and the retraction of Δⁿ⁺¹ onto its horn extends it: every singular
simplicial set is a Kan complex.
So its homotopy groups are simplicial/homotopy_group's, read at the
vertex of a point — groups for n ≥ 1 and abelian for n ≥ 2 by `GroupOn`
and `AbelianGroupOn`, with no further statement — and the first of them
is the fundamental group of the space at the point.

## The definitions (definitions.go)

| constant | reading |
|---|---|
| `singular_simplices(T, n)` | `continuous_hom_set(subtopology(euclidean_topology(n + 1), euclidean_simplex(n)), T)` |
| `singular_set(T)` | `mk_simplicial(λn. singular_simplices(T, n), λn i σ. normalize_on(euclidean_simplex(n - 1), junk, σ ∘ euclidean_coface(i)), λn i σ. normalize_on(euclidean_simplex(n + 1), junk, σ ∘ euclidean_codegeneracy(i)))` |
| `singular_map(f)` | `λn σ. normalize_on(euclidean_simplex(n), junk, f ∘ σ)` |
| `singular_restricted_set(K, U)` | `mk_simplicial(λk. {σ \| σ ∈ K.simplices(k) ∧ image(σ, euclidean_simplex(k)) ⊆ U}, K.d, K.s)` |
| `singular_small_set(K, 𝒰)` | `mk_simplicial(λk. {σ \| σ ∈ K.simplices(k) ∧ ∃U. U ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ U}, K.d, K.s)` |

## The singular simplicial set (singular_set.go)

| member | statement |
|---|---|
| `SingularSimplicesMember` | `σ ∈ singular_simplices(T, n) ⇔ continuous_map(subtopology(euclidean_topology(n + 1), euclidean_simplex(n)), T, σ) ∧ normalize_on(euclidean_simplex(n), junk, σ) = σ`: a singular simplex is a map continuous on Δⁿ and normalized off it |
| `SingularPrecompose` | g continuous from ℝᵐ⁺¹ to ℝᵖ⁺¹ and carrying Δᵐ into Δᵖ, σ a singular p-simplex ⇒ `normalize_on(euclidean_simplex(m), junk, σ ∘ g) ∈ singular_simplices(T, m)` |
| `SingularFace` | `singular_set(T).d(n + 1, i, σ) = normalize_on(euclidean_simplex(n), junk, σ ∘ euclidean_coface(i))`: the i-th face of an (n + 1)-simplex read through the i-th coface, normalized off Δⁿ |
| `SingularFacePlusTwo` | `singular_set(T).d(n + 2, i, σ) = normalize_on(euclidean_simplex(n + 1), junk, σ ∘ euclidean_coface(i))`: the same reading at an (n + 2)-simplex |
| `InnerNormalizationUnseen` | g carrying Δᵐ into Δᵖ ⇒ `normalize_on(euclidean_simplex(m), junk, normalize_on(euclidean_simplex(p), junk, σ ∘ f) ∘ g) = normalize_on(euclidean_simplex(m), junk, σ ∘ f ∘ g)` |
| `SingularSimplicialSet` | `simplicial_set(singular_set(T))` |
| `SingularMapSimplicial` | `continuous_map(T, S, f) ⇒ simplicial_map(singular_set(T), singular_set(S), singular_map(f))` |
| `SingularMapFace` | `singular_map(f, k, singular_set(T).d(k + 1, i, σ)) = singular_set(S).d(k + 1, i, singular_map(f, k + 1, σ))`: postcomposition commutes with faces, for any map |
| `SingularMapDegeneracy` | `i ≤ k ⇒ singular_map(f, k + 1, singular_set(T).s(k, i, σ)) = singular_set(S).s(k, i, singular_map(f, k, σ))`: postcomposition commutes with degeneracies, for any map |
| `SingularMapIdentity` | `σ ∈ singular_simplices(T, n) ⇒ singular_map(identity_map, n, σ) = σ` |
| `SingularMapCompose` | `singular_map(g ∘ f, n, σ) = singular_map(g, n, singular_map(f, n, σ))` — card |
| `SubspaceSingularSimplices` | `singular_simplices(subtopology(T, u), n) = {σ \| σ ∈ singular_simplices(T, n) ∧ image(σ, euclidean_simplex(n)) ⊆ u}` |
| `SubspaceSingularSet` | `singular_set(subtopology(T, U)) = singular_restricted_set(singular_set(T), U)` |
| `SmallSetSimplicial` | `simplicial_set(singular_small_set(singular_set(T), 𝒰))` |
| `SingularVertex` | `σ ∈ singular_simplices(T, 0) ⇔ ∃x. x ∈ ⋃T ∧ σ = normalize_on(euclidean_simplex(0), junk, λt. x)` |
| `SingularKan` | `kan_complex(singular_set(T))` — card |
| `FundamentalGroupSingular` | `x ∈ ⋃T ⇒ ∃φ. group_isomorphism(fundamental_group(T, x), mk_group(…, simplicial_homotopy_group(singular_set(T), «vertex», 1)), φ)`, «vertex» the 0-simplex at x — card |

## The singular set as a sub-simplicial set (sub_simplicial.go)

| member | statement |
|---|---|
| `SingularSetSubSimplicial` | `simplicial_subset(singular_set(T), singular_set(T))`: the singular set is a simplicial subset of itself, the form in which the local cochains take a set of simplices |
| `SingularSubsetSimplicial` | `simplicial_subset(singular_set(T), K) ⇒ simplicial_set(K)`: a simplicial subset of the singular set is a simplicial set |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
