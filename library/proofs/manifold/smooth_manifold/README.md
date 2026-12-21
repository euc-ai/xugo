# smooth_manifold — atlases, smooth maps, partitions of unity, immersions and diffeomorphisms

The points of a manifold live in a simple type A; its carrier is the
union of a topology `M.topology`, not necessarily all of A. A chart is a
pair `c : chart(A)`, the chapter's type alias for
`prod(set(A), A → num → real)`. Its domain is `fst(c)` and its
coordinate map is `snd(c)`. The predicate `manifold_chart⟨n⟩(T, c)`
requires an open domain and a homeomorphism to an open subset of the
zero-padded n-vectors. The inverse is `inverse_on(fst(c), snd(c))`:
only its values on the coordinate image are determined or used.

A `smooth_atlas⟨n⟩(T, 𝒜)` covers the carrier and has smooth changes
of coordinates on the overlap images. The topology axiom is included
even when the atlas is empty. The record `manifold_ops(A)` packs a
dimension, topology and atlas as `mk_manifold(n, T, 𝒜)`, read as
`M.dim`, `M.topology` and `M.atlas`. A `compatible_chart(M, c)` is a
chart of dimension `M.dim` on `M.topology` with smooth transitions in
both directions with every member of `M.atlas`. Two such charts change
smoothly into each other: near a point the change factors through an
original chart containing it. Completing the atlas by all compatible
charts therefore does not change compatibility. This predicate
indexes geometric objects; there is no chosen maximal atlas stored as
additional data.

`smooth_manifold_on(M)` requires the topology, Hausdorffness, second
countability and the smooth atlas of dimension `M.dim`. The dimension
is fixed, including on disconnected spaces. Empty manifolds are
admitted in every dimension; the empty topology is `{∅}`, with empty
carrier. Dimension zero uses the singleton carrier of zero-padded
zero-vectors, so its chart domains are empty or singletons. Second
countability provides a countable subatlas with exactly the same
compatible charts.

`smooth_manifold_map(M, N, f)` includes both manifold conditions and
continuity of the carrier map. For every source chart c and target
chart d, it asks that

    snd(d) ∘ f ∘ inverse_on(fst(c), snd(c))

be smooth on

    image(snd(c), {x | x ∈ fst(c) and f(x) ∈ fst(d)}).

Continuity makes this domain open, and in any two compatible charts
the coordinate map is smooth on it (`CoordinateMapSmooth`). A source
chart need not map into one target chart, and the criterion remains
valid when either dimension is zero. The same tests may use all
compatible charts. Smoothness composes, restricts to open submanifolds,
is local on the source, and depends only on the map's values on the
source carrier.

The canonical Euclidean manifold `euclidean_manifold(n)` and open
Euclidean manifold `euclidean_open_manifold(n, U)` carry the single
identity chart `euclidean_atlas`; the first is the second on the whole
space. Maps between open Euclidean manifolds are smooth exactly when
they are smooth maps of [vec_smooth](../../vector/vec_smooth/README.md)
with image in the target open set. A compatible chart is a
diffeomorphism of its domain onto its coordinate image. The
open submanifold `open_submanifold(M, U)` carries the subtopology on U
and all compatible charts of M whose domains lie in U; its compatible
charts are precisely those same charts.

The product manifold `product_manifold(M, N)` has dimension
`M.dim + N.dim`, product topology, and the products of atlas charts as
its atlas. A product chart's coordinates are the M-chart's in the first
block and the N-chart's in the second, with an explicit zero tail from
index `M.dim + N.dim`. It is a chart because joining the two blocks is a
homeomorphism of ℝᵐ × ℝⁿ onto ℝᵐ⁺ⁿ (euclidean_topology's BlockHomeomorphism)
and the subspace on a rectangle is the product of the two subspaces
(product_topology's SubtopologyRectangle); a change between product charts acts
block by block, so it is smooth when the factor changes are.
Hausdorffness and second countability come from
[product_topology](../../topology/product_topology/README.md).
Zero-dimensional and empty factors are included.

## Definitions

| Member | Constant |
|---|---|
| `ManifoldOpsData` | `manifold_ops(A)` (`mk_manifold(n, T, 𝒜)`: `dim`, `topology`, `atlas`) |
| `SmoothManifoldOn` | `smooth_manifold_on(M)` |
| `ChartDef` | `manifold_chart⟨n⟩(T, c)` |
| `AtlasDef` | `smooth_atlas⟨n⟩(T, 𝒜)` |
| `CompatibleChartDef` | `compatible_chart(M, c)` |
| `ImmersionDef` | `smooth_manifold_immersion(M, N, f)` |
| `DiffeomorphismDef` | `smooth_manifold_diffeomorphism(M, N, f)` |
| `EmbeddingDef` | `smooth_manifold_embedding(M, N, f)` |
| `SmoothMapDef` | `smooth_manifold_map(M, N, f)` |
| `EuclideanAtlasDef` | `euclidean_atlas(U)` |
| `EuclideanManifoldDef` | `euclidean_manifold(n)` |
| `EuclideanOpenManifoldDef` | `euclidean_open_manifold(n, U)` |
| `OpenSubmanifoldDef` | `open_submanifold(M, U)` |
| `ProductManifoldDef` | `product_manifold(M, N)` |

## Atlases and manifolds

| Member | Statement |
|---|---|
| `SmoothManifoldTopology` | The topology field of a smooth manifold is a topology |
| `SmoothManifoldHausdorff` | The topology of a smooth manifold is Hausdorff |
| `SmoothManifoldSecondCountable` | The topology of a smooth manifold is second countable |
| `SmoothManifoldAtlas` | The atlas of a smooth manifold is a smooth atlas of dimension `M.dim` |
| `ChartDomainOpen` | A chart's domain is open |
| `ChartImageOpen` | A chart's coordinate image is open in ℝⁿ |
| `ChartHomeomorphism` | A chart is a homeomorphism of its domain onto its coordinate image |
| `CompatibleChartIsChart` | A compatible chart is a chart |
| `CompatibleChartInjective` | A compatible chart is injective on its domain |
| `CompatibleChartDomainOpen` | The domain of a compatible chart is open |
| `CutTransition` | Cutting a chart's domain down to its part in V leaves its transition to another chart unchanged on that part's coordinates |
| `ChartInjective` | A chart is injective on its domain |
| `ChartOpenImage` | A chart carries the open subsets of its domain to open subsets of ℝⁿ |
| `ChartCoordinateVector` | The coordinates of a point of a chart's domain are a zero-padded n-vector |
| `ChartRestrict` | A chart restricted to an open subset of its domain is a chart |
| `ChartOverlapOpen` | The overlap of two charts is open in the coordinates of the first |
| `ChartPreimageOpen` | The points of a chart's domain whose coordinates lie in a Euclidean open set form an open set |
| `TransitionAtChartPoint` | The change from c to d sends the c-coordinates of a point of c's domain to its d-coordinates |
| `CompatibleChartImage` | A compatible chart's coordinate image is open, and its inverse sends it into the carrier |
| `AtlasMemberCompatible` | Every original chart is compatible |
| `CompatibleChartAround` | Every point of a space with a smooth atlas lies in the domain of a compatible chart |
| `CompatibleChartRestrict` | A compatible chart restricted to an open subset of its domain is compatible |
| `CompatibleChartCut` | A compatible chart cut down to an open set is compatible |
| `OpenSubmanifoldSpace` | The points of the open submanifold on a set of points U are the points of U |
| `ConvexChartNeighbourhood` | Every point of an open set lies in an open part of it inside a compatible chart's domain whose chart image is open and convex |
| `CompatibleTransitionSmooth` | The change between two compatible charts is smooth on their overlap |
| `CompatibleTransition` | Compatible charts have diffeomorphic overlap images |
| `CompatibleAtlas` | All compatible charts form a smooth atlas |
| `CompatibleAtlasInvariant` | Atlas completion preserves compatibility |
| `AtlasSubcover` | A covering subatlas has the same compatible charts |
| `CountableAtlasDomains` | Countably many atlas domains cover the carrier of a manifold |
| `CountableAtlas` | A manifold admits a countable original subatlas with the same compatibility — card |
| `EuclideanIdentityChart` | The identity of an open subset of ℝⁿ is a chart of its subspace |
| `EuclideanOpenManifold` | An open subset of ℝⁿ with its identity chart is a manifold |
| `EuclideanIdentityCompatible` | The identity of an open set U of ℝⁿ is a compatible chart of the Euclidean open manifold on U |
| `EuclideanManifoldWhole` | ℝⁿ as a manifold is the Euclidean open manifold on the whole space |
| `EmptyManifold` | The empty space with the empty atlas is a manifold in every dimension |
| `OpenSubspaceChart` | A chart of an open subspace is a chart of the space with domain in the subset, and conversely |
| `OpenSubmanifold` | An open subset with its restricted compatible atlas is a manifold |
| `OpenCompatibleChart` | For an open U of a space with a smooth atlas, submanifold compatibility is original compatibility with domain in U |
| `WholeOpenSubmanifoldAtlas` | The open submanifold on the whole space carries every compatible chart |
| `NestedOpenSubmanifold` | An open submanifold of an open submanifold is an open submanifold of the manifold |
| `ProductChart` | A chart of each factor gives a product chart of the sum dimension on the product topology |
| `ProductTransition` | The change between two product charts is smooth when the changes between their factor charts are |
| `ProductManifold` | The product charts give the sum-dimensional product manifold |
| `ProductCompatibleChart` | Any two compatible factor charts give a compatible product chart |

## Smooth maps

| Member | Statement |
|---|---|
| `SmoothMapManifolds` | The source and target of a smooth map are manifolds |
| `SmoothMapContinuous` | A smooth map is continuous |
| `CoordinateMapAtChartPoint` | A coordinate map sends the c-coordinates of a point z of c's domain to the d-coordinates of f(z) |
| `ChartPointIn` | The point an injective chart sends to a coordinate point of the image of a part S of its domain lies in S |
| `MapDomainPointIn` | h carries the point over a coordinate point of the map domain of c, t and h into the domain of t |
| `TargetChartAround` | Every coordinate point of a compatible source chart lies in the map domain of that chart and some compatible target chart |
| `CoordinateMapSmooth` | In compatible charts the coordinate domain is open and the coordinate map is smooth on it |
| `SmoothMapCompatibleCharts` | Test smoothness in all compatible charts |
| `SmoothMapIdentity` | The identity map is smooth |
| `TransitionDerivativeInverse` | At a point of two charts c and d compatible with a smooth atlas, the Jacobian action of the change from d to c undoes that of the change from c to d on the n-vectors; read at (d, c) it is the right inverse |
| `SmoothMapCompose` | Smooth maps compose |
| `SmoothMapConstant` | A constant map to a point of the target carrier is smooth. All scalar coordinates are constant where the chart expression is defined. |
| `SmoothMapCongruence` | A map agreeing on the source carrier with a smooth map is smooth. The maps have the same coordinate domains and agree there in every chart pair. |
| `SmoothMapRestrict` | A smooth map restricts to a smooth map between open submanifolds |
| `SmoothMapCorestrict` | A smooth map with values in an open set is smooth into the open submanifold there |
| `SmoothMapLocal` | Smoothness on an open source neighbourhood of every point suffices — card |
| `SmoothOpenInclusion` | Open submanifold inclusion is smooth |
| `SmoothMapEuclidean` | Identity-chart smoothness agrees with Euclidean smoothness and image containment |
| `SmoothEuclideanInclusion` | The inclusion of one open set of ℝⁿ into a larger one is smooth |
| `LinearEuclideanSmooth` | A linear map of ℝᵐ into ℝᵖ carrying an open set V into an open set U is a smooth map of the open manifold on V into the one on U |
| `SmoothProductProjections` | Both product projections are smooth. Each padded coordinate block is followed by a transition to the target chart on the open coordinate domain. |
| `SmoothProductPair` | Two smooth maps with a common source give a smooth map into the product. The coordinate blocks restrict to the common domain of the paired map. |
| `SmoothProductSlice` | A smooth map on M × J, J open in ℝ¹, read on the slice M × {y} at a point y of J is smooth on M |

The definitions use the topology, countability, product topology and
Euclidean smooth-map chapters. The [tangent chapter](../tangent/README.md)
constructs chart-indexed tangent vectors and their paired total space;
the [differential-form chapter](../differential_form/README.md) constructs
compatible Euclidean form families, wedge, exterior derivative and
smooth pullback.

## Convex Euclidean contraction

A nonempty convex Euclidean open U contracts smoothly to any specified
point a. The homotopy is defined on U times the entire real time line,
fixes a, and runs from the constant map at time zero to the identity at
time one. A smooth clock θ with values in [0,1] keeps
`(1−θ(t))a + θ(t)x` inside U for every time. One may take
θ(t) = 1 − ρ(t₀) for a smooth step ρ equal to one up to time 0 and zero
from time 1. The linear clock t itself would leave a bounded U beyond
the endpoints.

| Member | Statement |
|---|---|
| `ConvexOpenContraction` | A convex open with a specified point has a smooth contraction on the whole time line |
| `ConvexOpenSmoothlyContractible` | A nonempty convex open set of ℝⁿ is smoothly contractible |
| `WeightedCombinationSmooth` | Weighted by a smooth w on an open W of ℝᵐ, the combination (1 − w(y))·(y₀, …, yₙ₋₁) + w(y)·a with a fixed n-vector a is a smooth map of W into ℝⁿ |

## Smooth functions, bumps and partitions of unity

`smooth_manifold_function(M, f)` requires smooth scalar expressions
in every compatible chart and zero values outside the base carrier.
The normalization makes the correspondence with zero-forms one-to-one.
A constant scalar on the manifold is therefore normalized to zero off
its carrier. Addition, multiplication and finite sums are pointwise;
a reciprocal is taken pointwise, and is zero off the carrier because 1/0 = 0. Smooth
functions are continuous, and a smooth function of a compatible chart's
coordinates is smooth on the chart's domain.

Smoothness is local on open submanifolds. Restricting f to U normalizes
it to U, so a smooth function on that submanifold already has the same
host type as its zero extension. The extension is smooth when its
support in U is closed in the whole manifold. Its complement then gives
an open neighbourhood where the function is identically zero. Compact
support supplies this ambient closedness because manifolds are Hausdorff.
Support uses [function_support](../../topology/function_support/README.md).

`FunctionBump` puts a compactly supported function inside any open U
containing a compact K, with values in [0,1] and value one on an open
neighbourhood of K. About a point, a Euclidean bump read in a chart and
extended by zero is such a function (`PointBump`); about a compact K it
is the sum of a partition of unity for the one-member cover {U}. For an
open cover C of K,
`manifold_partition_of_unity(M, K, C, N, ψ)` has N nonnegative
smooth functions, each compactly supported inside one member of C.
Their sum is at most one on the manifold and exactly one on an open
neighbourhood of K. Values at indices i ≥ N are unused.

To construct the partition, take finitely many bumps b(0), …, b(N − 1),
each one near a point of K and supported in a member of C, whose
neighbourhoods of one cover K. The weights b(j)·Π_{k<j}(1 − b(k)) are
smooth, nonnegative and supported where b(j) is, and their sum telescopes
to 1 − Π_{k<N}(1 − b(k)): at most one, and one wherever some b(k) is.
No division is needed. Empty K admits N = 0 and an empty neighbourhood.

A manifold is locally compact: a compact neighbourhood inside an open
coordinate image is carried back by the chart's continuous inverse. Each
open set is then the union of a sequence of compact sets, each inside the
interior of the next. A countable partition is built from bumps
instead: bumps about the points of the manifold, each inside
a member of a nonempty open cover, are one on open sets, countably many of
which cover the second countable manifold, and the bumps telescoped along
that sequence give a partition subordinate to the cover: each weight
compactly supported in a member, all weights past some index vanishing
near each point, the sum one. Collecting the weights of each member
regroups any such countable partition into
`manifold_locally_finite_partition(M, C, φ)`, indexed by the members of
C, whose supports are closed but need not be compact.

| Member | Statement |
|---|---|
| `SmoothFunctionDef` | `smooth_manifold_function(M, f)` |
| `PartitionOfUnityDef` | `manifold_partition_of_unity(M, K, C, N, ψ)` |
| `LocallyFinitePartitionDef` | `manifold_locally_finite_partition(M, C, φ)` |
| `SmoothFunctionManifold` | A smooth function lives on a smooth manifold |
| `SmoothFunctionVanishesOff` | A smooth function is zero off the carrier |
| `SmoothFunctionInCharts` | A smooth function reads smoothly in every compatible chart |
| `FunctionConstant` | A normalized constant is smooth |
| `FunctionAdd` | Pointwise sums preserve smooth functions |
| `FunctionMul` | Pointwise products preserve smooth functions |
| `FunctionFiniteSum` | Finite sums preserve smooth functions, including the empty sum |
| `FunctionTelescopingProduct` | For smooth f(0), …, f(N − 1) with values in [0, 1], the products f(j)·Π_{k<j}(1 − f(k)) are smooth and sum to 1 − Π_{k<N}(1 − f(k)), which vanishes where some f(m) is 1 |
| `FunctionReciprocal` | A function nonzero on the carrier has a smooth reciprocal |
| `FunctionContinuous` | Smooth scalar functions are continuous |
| `FunctionLocal` | Local smoothness gives a smooth function after carrier normalization |
| `LocallyConstantFunctionSmooth` | A function locally constant on an open U, read on U, is smooth on the open submanifold there |
| `CoordinateFunctionSmooth` | A smooth function of a compatible chart's coordinates, zero off its domain, is smooth on the domain as an open submanifold |
| `FunctionRestrict` | Normalized restriction to an open submanifold is smooth |
| `FunctionExtendZero` | Ambient closed support makes submanifold zero extension smooth |
| `PointBump` | A point of an open set has a smooth bump with values in [0, 1], compact support inside the set and value one near the point |
| `PartitionOfUnity` | An open cover of a compact set admits a finite subordinate partition near it |
| `FunctionBump` | A compact subset of an open set admits a compact smooth cutoff |
| `SmoothManifoldLocallyCompact` | A smooth manifold is locally compact |
| `ManifoldLocallyCompact` | Each open set of a manifold has a compact exhaustion K(j) ⊆ interior(K(j + 1)) inside it |
| `SubordinateBumpSequence` | A nonempty open cover of the manifold has a sequence of compactly supported bumps inside its members, each one on an open set, these open sets covering the manifold |
| `CountableSmoothPartition` | A nonempty open cover of the manifold has a countable partition of unity, each weight compactly supported in a member and locally all but finitely many zero |
| `MemberIndexedPartition` | Such a countable partition regroups into a locally finite one indexed by the members of the cover |
| `LocallyFiniteSmoothPartition` | An open cover of the manifold has a locally finite partition of unity indexed by its members |
| `OpenSubmanifoldPartition` | An open cover of an open set U has a locally finite partition of unity on the open submanifold U indexed by the cover |
| `OpenSubmanifoldPartitionSupport` | The weight of a member W of such a partition is smooth on U, and its support, closed in U, lies in W and holds the points of U where the weight is not zero; U off the support is open |
| `OpenSubmanifoldPartitionLocal` | Such a partition read in the manifold: near each point of U only finitely many weights are anywhere nonzero, a weight vanishes near each point of U outside its member, and the weights nonzero at a point of U sum to one |
| `OpenSubmanifoldPartitionSum` | The weights of such a partition over any set of members holding every member whose weight is nonzero at a point y of U sum to one at y |

## Immersions and embeddings

An immersion is a smooth map whose Jacobian at every active compatible
chart pair acts injectively on normalized source vectors. It is enough
to check the original atlas pairs: the change of coordinates has an
invertible Jacobian. Immersions compose and can be checked locally on
the source. A nonempty n-manifold can immerse in an m-manifold only
when n≤m; nonemptiness is necessary because an empty manifold is allowed
in every dimension.

A smooth embedding is an immersion that is also a topological embedding
into its image with the subspace topology. A compact injective immersion
has this property because the target is Hausdorff. No equivalence with
an arbitrary smooth injective map is asserted. The
[tangent chapter](../tangent/README.md) identifies the immersion test
with injectivity of the intrinsic tangent differential, and
[manifold_embedding](../manifold_embedding/README.md) embeds every compact manifold in a
Euclidean space.

| Member | Statement |
|---|---|
| `ImmersionAtlasCriterion` | original atlas pairs suffice for the injective Jacobian test — card |
| `ImmersionCompose` | smooth immersions compose — card |
| `ImmersionLocal` | a map that is an immersion on an open cover is an immersion — card |
| `ImmersionDimensionBound` | an immersion with nonempty source has M.dim≤N.dim — card |
| `CompactInjectiveImmersion` | a compact injective immersion is a smooth embedding — card |

## Smooth diffeomorphisms

`smooth_manifold_diffeomorphism(M, N, f)` combines equal dimensions, a
smooth map, a homeomorphism onto the target carrier, and smoothness
of `inverse_on(⋃M.topology, f)`. Values of the total inverse outside
the target carrier are irrelevant. This predicate does not choose an
orientation.

An equal-dimensional immersion is locally a diffeomorphism by the
coordinate inverse function theorem. If it is globally injective,
its image is open and the local inverses glue to a smooth inverse on
that image. Compactness is not needed. Diffeomorphisms invert and
restrict to an open and its actual image, with the compatible atlases
restricted from the ambient manifolds.

| Member | Statement |
|---|---|
| `CompatibleChartDiffeomorphism` | A compatible chart is a diffeomorphism of its domain, as an open submanifold, onto its image with the identity chart |
| `DiffeomorphismInverse` | the carrier inverse of a smooth diffeomorphism is a smooth diffeomorphism — card |
| `DiffeomorphismOpenRestrict` | restriction to an open and its image is a smooth diffeomorphism — card |
| `ImmersionLocalDiffeomorphism` | an equal-dimensional immersion is a diffeomorphism on neighbourhoods of each source point — card |
| `InjectiveImmersionDiffeomorphism` | an injective equal-dimensional immersion is a diffeomorphism onto its open image — card |
