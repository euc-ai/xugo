# euclidean_simplex — the standard simplices of ℝⁿ⁺¹, the affine maps between them that the singular simplices are read through, and the retraction of a simplex onto a horn

The standard n-simplex Δⁿ is the set of (n + 1)-vectors with
nonnegative coordinates summing to 1: `euclidean_simplex(n)`. Δ⁰ is the
point e₀, Δ¹ the segment from e₀ to e₁. It is compact and convex.

Two families of affine maps carry the standard simplices into one
another. The i-th coface, `euclidean_coface(i)`, inserts a zero
coordinate at i and moves the rest up: for i ≤ n + 1 it carries Δⁿ onto
the face of Δⁿ⁺¹ where coordinate i vanishes. The i-th codegeneracy,
`euclidean_codegeneracy(i)`, adds coordinates i and i + 1 and moves the
rest down: for i ≤ n it carries Δⁿ⁺¹ into Δⁿ, and onto it, since it
undoes the i-th coface (`CodegeneracyCofaceIdentity`). Both are maps of
sequences reading no dimension, as every operation of vector/ reads its
dimension off a term and not a type, so the cosimplicial identities
among them are equations of maps true at every sequence — index
arithmetic, three cases of each definition — and only where a map lands
asks for a dimension. Read through precomposition they are the
simplicial identities of the singular simplices (simplicial/singular_set).

The horn Λᵏ of Δⁿ⁺¹ is the union of its faces but the k-th: the points
where some coordinate other than the k-th vanishes. The simplex retracts
onto it — subtract from each coordinate other than the k-th the least of
them, and add n + 1 times that least value to the k-th — which is what
makes every singular simplicial set a Kan complex.

## The definitions (definitions.go)

| constant | reading |
|---|---|
| `euclidean_simplex(n)` | `{t \| vec⟨n + 1⟩(t) ∧ (∀i. i ≤ n ⇒ &0 ≤ t(i)) ∧ Σ_{i<n + 1} t(i) = &1}` |
| `euclidean_coface(i)` | `λt. λj. COND(j < i, t(j), COND(j = i, &0, t(j - 1)))` |
| `euclidean_codegeneracy(i)` | `λt. λj. COND(j < i, t(j), COND(j = i, t(i) + t(i + 1), t(j + 1)))` |
| `simplex_affine_coordinates(k, x)` | `λi. COND(i = 0, &1 - Σ_{j<k} x(j), COND(i ≤ k, x(i - 1), &0))` |

## Where the maps land (simplex.go)

| member | statement |
|---|---|
| `SimplexConvex` | `convex(euclidean_simplex(n))` |
| `SimplexZeroPoint` | `euclidean_simplex(0) = {basis_vector(0)}` |
| `VertexInSimplex` | `i ≤ n ⇒ basis_vector(i) ∈ euclidean_simplex(n)` |
| `CofaceSimplex` | `t ∈ euclidean_simplex(n) ⇒ euclidean_coface(i, t) ∈ euclidean_simplex(n + 1)` |
| `CofaceImage` | `i ≤ n + 1 ⇒ image(euclidean_coface(i), euclidean_simplex(n)) = {t \| t ∈ euclidean_simplex(n + 1) ∧ t(i) = &0}` — card |
| `CodegeneracySimplex` | `i ≤ n ∧ t ∈ euclidean_simplex(n + 1) ⇒ euclidean_codegeneracy(i, t) ∈ euclidean_simplex(n)` |
| `SimplexPartialSum` | `t ∈ euclidean_simplex(n) ∧ p ≤ n + 1 ⇒ &0 ≤ Σ_{k<p} t(k) ∧ Σ_{k<p} t(k) ≤ &1` |

A zero inserted at a place i ≤ n leaves the sum of the first n + 1
coordinates equal to the sum of t's first n (`CofaceSum`), and merging
the places i ≤ n and i + 1 leaves the first n + 1 coordinates summing to
t's first n + 2 (`CodegeneracySum`); the two membership theorems read
their sums off these. Before the place of the zero, or of the merged
coordinates, the partial sums are t's (`CofaceSumBelow`,
`CodegeneracySumBelow`), and a partial sum of a point of Δⁿ lies in
[0, 1] (`SimplexPartialSum`). A coface carries (n + 1)-vectors to (n + 2)-vectors
(`CofaceVec`), and the i-th codegeneracy, i ≤ n, (n + 2)-vectors to
(n + 1)-vectors (`CodegeneracyVec`).

## The simplex as a space (topology.go)

| member | statement |
|---|---|
| `SimplexSpace` | `⋃subtopology(euclidean_topology(n + 1), euclidean_simplex(n)) = euclidean_simplex(n)` |
| `SimplexCompact` | `compact_in(euclidean_topology(n + 1), euclidean_simplex(n))` |
| `CofaceLinear` | `vec_linear(euclidean_coface(i))` |
| `CodegeneracyLinear` | `vec_linear(euclidean_codegeneracy(i))` |
| `CofaceContinuous` | `continuous_map(euclidean_topology(n + 1), euclidean_topology(n + 2), euclidean_coface(i))` |
| `CodegeneracyContinuous` | `i ≤ n ⇒ continuous_map(euclidean_topology(n + 2), euclidean_topology(n + 1), euclidean_codegeneracy(i))` |
| `PartialSumLinear` | `vec_linear(λu. λr. COND(r = 0, Σ_{k<p} u(k), &0))` |
| `HornRetraction` | `k ≤ n + 1 ⇒ retract_of(subtopology(euclidean_topology(n + 2), euclidean_simplex(n + 1)), {t \| t ∈ euclidean_simplex(n + 1) ∧ ∃i. i ≤ n + 1 ∧ i ≠ k ∧ t(i) = &0})` — card |

Both maps are linear (`CofaceLinear`, `CodegeneracyLinear`), so their
continuity is `euclidean_topology.LinearContinuous`.

## The cone over a map of the simplex (cone.go)

A point t of Δᵏ⁺¹ off the first vertex e₀, projected from e₀, is the
point of Δᵏ whose coordinates are t's later ones rescaled by 1 − t(0).
So squashing the top of the cylinder Δᵏ × [0, 1] to e₀, (s, λ) ↦
λ•e₀ + (1 − λ)•s read on the face opposite e₀, is a quotient map onto
Δᵏ⁺¹, and the cone over a continuous map F of Δᵏ into a convex set C
with apex a ∈ C — t ↦ t(0)•a + (1 − t(0))•F(projection of t), and a at
e₀ — is continuous on Δᵏ⁺¹, as the join (s, λ) ↦ λ•a + (1 − λ)•F(s)
read through the squash.

| member | statement |
|---|---|
| `ConeBaseInSimplex` | `t ∈ euclidean_simplex(k + 1) ∧ t(0) ≠ &1 ⇒ (λi. t(i + 1) / (&1 - t(0))) ∈ euclidean_simplex(k)` |
| `SimplexSquashQuotient` | `quotient_map(«cylinder», subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), «squash»)` |
| `ConeContinuous` | `convex(C) ∧ C ⊆ ⋃euclidean_topology(n) ∧ a ∈ C ∧ continuous_map(subtopology(euclidean_topology(k + 1), euclidean_simplex(k)), subtopology(euclidean_topology(n), C), F) ⇒ continuous_map(subtopology(euclidean_topology(k + 1 + 1), euclidean_simplex(k + 1)), subtopology(euclidean_topology(n), C), «cone»(a, F))` |

## The cosimplicial identities (identities.go)

| member | statement |
|---|---|
| `CofaceCoface` | `i < j ⇒ euclidean_coface(j) ∘ euclidean_coface(i) = euclidean_coface(i) ∘ euclidean_coface(j - 1)` |
| `CodegeneracyCodegeneracy` | `i ≤ j ⇒ euclidean_codegeneracy(j) ∘ euclidean_codegeneracy(i) = euclidean_codegeneracy(i) ∘ euclidean_codegeneracy(j + 1)` |
| `CodegeneracyCofaceBelow` | `i < j ⇒ euclidean_codegeneracy(j) ∘ euclidean_coface(i) = euclidean_coface(i) ∘ euclidean_codegeneracy(j - 1)` |
| `CodegeneracyCofaceIdentity` | `euclidean_codegeneracy(j) ∘ euclidean_coface(j) = (λt. t) ∧ euclidean_codegeneracy(j) ∘ euclidean_coface(j + 1) = (λt. t)` |
| `CodegeneracyCofaceAbove` | `j + 1 < i ⇒ euclidean_codegeneracy(j) ∘ euclidean_coface(i) = euclidean_coface(i - 1) ∘ euclidean_codegeneracy(j)` |

## The affine coordinates (affine.go)

The reduced k-simplex is the set of points x of ℝᵏ with nonnegative
coordinates and Σ x ≤ 1. Its affine coordinates,
`simplex_affine_coordinates(k, x)`, are 1 − Σ x followed by the
coordinates of x: they read the reduced k-simplex in Δᵏ, with the vertex
order 0, 1, …, k, and a point lies in the reduced simplex exactly when its
affine coordinates lie in Δᵏ (`SimplexReading`). They are the vertex e₀
plus a linear map, so smooth, their Jacobian the tangent frame
e_(j + 1) − e₀; and the cofaces commute with them one place up.

| member | statement |
|---|---|
| `SimplexReading` | `x ∈ {y \| vec⟨m⟩(y) ∧ (∀i. i < m ⇒ &0 ≤ y(i)) ∧ Σ_{i<m} y(i) ≤ &1} ⇔ vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)` |
| `AffineCoordinatesPrepend` | `vec⟨k⟩(y) ⇒ simplex_affine_coordinates(k, y) = (λi. COND(i = 0, &1 - Σ_{l<k} y(l), y(i - 1)))` |
| `AffineCoordinatesSmooth` | `vec_smooth_map_on⟨m, m + 1⟩({x \| vec⟨m⟩(x)}, simplex_affine_coordinates(m)) ∧ (∀x. vec_jacobian_matrix⟨m, m + 1⟩(simplex_affine_coordinates(m), x) = (λi. λj. COND(j < m, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0)))` |
| `AffineCoordinatesFirstFace` | `euclidean_coface(0) ∘ simplex_affine_coordinates(k) = simplex_affine_coordinates(k + 1) ∘ simplex_affine_coordinates(k)` |
| `AffineCoordinatesFace` | `j ≤ k ⇒ euclidean_coface(j + 1) ∘ simplex_affine_coordinates(k) = simplex_affine_coordinates(k + 1) ∘ euclidean_coface(j)` |
| `CofaceSmooth` | `vec_smooth_map_on⟨k, k + 1⟩({x \| vec⟨k⟩(x)}, euclidean_coface(j)) ∧ (∀y. vec⟨k⟩(y) ⇒ vec_jacobian_matrix⟨k, k + 1⟩(euclidean_coface(j), y) = (λa. λb. COND(a < k + 1 ∧ b < k, COND(a = COND(b < j, b, b + 1), &1, &0), &0)))` |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
