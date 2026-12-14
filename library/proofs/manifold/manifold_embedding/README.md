# manifold_embedding — compact manifolds in Euclidean space: finite embeddings, the weak Whitney bounds, stabilization isotopy and tubular retractions

The chapter places a compact smooth manifold `M : manifold_ops(A)` in
`euclidean_manifold(N)`. A finite chart cover and a partition of unity give a
smooth embedding into some ℝᴺ; projections along directions outside null sets
lower N to `2 * M.dim + 1` for embeddings and to `2 * M.dim` for immersions;
any two embeddings become smoothly isotopic through embeddings in the sum
dimension; and an embedding has a uniform open normal tubular neighbourhood
that retracts smoothly onto the manifold.

## Compact Euclidean embeddings

A finite chart cover and a subordinate partition of unity give a finite
Euclidean embedding. Its blocks are ρ and ρ times the coordinates of
the associated chart. The support lies inside that chart, so these
products extend smoothly by zero. Wherever ρ>0 their ratios recover the
coordinates, separating points; the differentials of both kinds of
blocks force the kernel to vanish. Compactness then gives the image
topology. The first target dimension need only be finite.

To lower it from N, avoid two chartwise images: the secant cone
`t(i(x)−i(y))`, of parameter dimension `2 * M.dim + 1`, and the tangent cone
`Di(x)v`, of parameter dimension `2 * M.dim`. Smoothness gives local Lipschitz
regularity, so each image is null when its parameter dimension is below
N. A countable chart cover suffices, and the immersion step reads no
compactness. A nonzero direction outside their
union gives a projection with injective point map and differential;
its perpendicular hyperplane is identified linearly with normalized
(N−1)-space. For immersions only the tangent cone must be avoided.
Choose the direction in the punctured Euclidean carrier, which handles
the empty source as well.

Iteration gives the compact weak Whitney embedding bound `2 * M.dim + 1` and
immersion bound `2 * M.dim`. In dimension zero the immersion can identify all
points in zero-space; the embedding instead uses one-space. Given any two
embeddings `f1 : M → ℝ^(N1)` and `f2 : M → ℝ^(N2)`, the linear homotopy
`((1 − t) f1(x), t f2(x))` in `ℝ^(N1 + N2)` stays an embedding for every real
time `t`, smoothly connecting `(f1, 0)` to `(0, f2)`.

| Member | Statement |
|---|---|
| `CompactSmoothEmbedding` | a compact smooth manifold embeds in some finite Euclidean space — card |
| `PointEmbedding` | a point is a compact manifold embedded at the origin of every Euclidean space — card |
| `EmbeddingProjectionStep` | above `2 * M.dim + 1`, a linear projection lowers the embedding dimension by one — card |
| `ImmersionProjectionStep` | above `2 * M.dim`, a linear projection lowers the immersion dimension by one — card |
| `WhitneyEmbedding` | a compact manifold smoothly embeds in `euclidean_manifold(2 * M.dim + 1)` — card |
| `WhitneyImmersion` | a compact manifold smoothly immerses in `euclidean_manifold(2 * M.dim)` — card |
| `EmbeddingStabilizationIsotopy` | two compact Euclidean embeddings become smoothly isotopic through embeddings in the sum dimension — card |

## Tubular retraction

For a supplied compact Euclidean embedding `i : M → euclidean_manifold(N)`,
selecting `N − M.dim` linearly independent columns of the smooth normal
projection `embedding_normal_projection(M, N, i, x)` (`NormalProjectionSpec`,
`NormalProjectionRealSmooth`) supplies a local normal frame without
Gram–Schmidt, making the endpoint map `(x, u) ↦ i(x) + u` a local
diffeomorphism near the zero section. `CompactLocallyInjectiveNeighbourhood`
and compactness of `M` supply a uniform radius `ε > 0` on whose open
`ε`-normal tube the endpoint map is a diffeomorphism onto an open set
`U ∈ euclidean_topology(N)` with smooth inverse base projection `r : U → M`.

The conclusion gives the open Euclidean set `U`, the smooth corestriction of
`i` to `euclidean_open_manifold(N, U)`, the smooth retraction `r`, `r(i(x)) = x`,
and the exact normal-tube radius `ε > 0`: every normal vector `u` at `x` with
`‖u‖_N < ε` lands in `U` with `r(i(x) + u) = x`, and every `y ∈ U` has
`y - i(r(y))` normal at `r(y)` with norm less than `ε`. Empty manifolds use
`U = ∅` and `ε = &1`, and dimension zero and codimension zero are included.

| Member | Statement |
|---|---|
| `CompactTubularRetraction` | every supplied compact Euclidean embedding has a smooth open normal tubular neighbourhood of uniform radius and retraction — card |
