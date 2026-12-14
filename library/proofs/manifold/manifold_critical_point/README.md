# manifold_critical_point — null sets, critical points and regular values on manifolds: Sard's theorem and regular level submanifolds

The chapter is Sard's theorem on manifolds and what stands around it.
It has the null sets of a manifold, tested chart by chart; the
critical points of a smooth map and the regular values of its target;
the theorem that critical values are null and regular values dense,
reduced over countably many chart domains to the Euclidean one
([vec_critical_point](../../vector/vec_critical_point/README.md)); and
the atlas a regular level set carries as an embedded submanifold.
Atlases, smooth maps and embeddings are
[smooth_manifold](../smooth_manifold/README.md)'s.

## Null sets, Sard and regular values

`manifold_null_set(M, K)` requires K to lie in the manifold
carrier `⋃M.topology` and have a null coordinate image in every compatible chart.
It is enough to test the original atlas: second countability supplies
a countable covering subatlas, and smooth transitions preserve null
sets by local Lipschitzness. The union argument uses this countable
cover even if the original atlas has uncountably many charts.
Compatible covering atlas changes, open restriction and equal-dimensional
smooth diffeomorphisms preserve nullity. No orientation or measure is
chosen. In dimension zero, only the empty set is null.

`manifold_critical_point(M, N, f, x)` asks for an active
compatible chart pair whose coordinate differential at x fails to map
the zero-padded `M.dim`-vectors onto the zero-padded `N.dim`-vectors. Its definition
includes x in the source carrier; the laws also require f to be smooth.
The differential of a target chart change has a left inverse, so a
vector one active chart pair misses, carried through it, is missed by
any other: every active chart pair gives the same answer. All
coordinate comparisons are made on the coordinate map's domain
«map domain»(c, d, f), the c-coordinates of the part of c's domain
that f carries into d's domain, since one source chart need not map
into one target chart.

For a smooth f, `manifold_regular_value(M, N, f, y)` requires a point of the
target carrier with no critical preimage. Points with empty fibers are
regular. Manifold Sard reduces to Euclidean Sard chart pair by chart
pair: countably many atlas domains cover the source
(`smooth_manifold.CountableAtlasDomains`, by second countability), and
in each, read in each compatible target chart, the
critical values are null by the Euclidean theorem. Thus the critical values are
null and regular values are dense in the whole target carrier; neither
compactness nor surjectivity is assumed.

| Member | Statement |
|---|---|
| `NullSetDef` | chartwise nullity `manifold_null_set(M, K)` with an explicit manifold-carrier guard |
| `CriticalPointDef` | failure of coordinate-differential surjectivity `manifold_critical_point(M, N, f, x)` in an active chart pair |
| `RegularValueDef` | `manifold_regular_value(M, N, f, y)`: a target-carrier point with no critical preimage |
| `NullEmpty` | the empty set is null — card |
| `NullSubset` | subsets of null sets are null — card |
| `NullCountableUnion` | countable unions of null sets are null — card |
| `NullAtlasCriterion` | the original covering atlas suffices to test nullity — card |
| `NullAtlasInvariant` | a compatible covering atlas determines the same null sets — card |
| `NullOpenRestrict` | open-submanifold nullity agrees with ambient nullity — card |
| `NullEuclidean` | nullity in `euclidean_open_manifold(n, U)` is Euclidean nullity — card |
| `NullZeroDimension` | only the empty subset of a zero-dimensional manifold is null — card |
| `NullOpenIffEmpty` | a null open subset is empty, in every dimension — card |
| `NullDiffeomorphism` | an equal-dimensional smooth diffeomorphism preserves and reflects nullity — card |
| `CriticalPointCoordinate` | any active chart pair tests the same criticality |
| `RegularPointDimensionBound` | a regular source point forces `N.dim ≤ M.dim` — card |
| `RegularValueIff` | regular values are the target-carrier complement of the critical-value image — card |
| `ManifoldSard` | critical values of a smooth manifold map are null |
| `RegularValuesDense` | the closure of the regular values is the whole target carrier — card |

## Regular level submanifolds

At a regular source point, append linear coordinates to the coordinate
expression of f so that the augmented differential is invertible. The
smooth inverse theorem then gives a compatible source chart on which
f is exactly the projection onto the first `N.dim` coordinates. The chart
is contained in the preimage of the chosen target chart.

Fixing a regular value fixes these `N.dim` coordinates. The remaining `M.dim − N.dim`
coordinates give compatible charts on the actual fiber, whose topology
is the source subspace topology. Their inclusion into the source has
injective differential and is a topological embedding. Hausdorffness
and second countability pass to the subspace.

The level theorem explicitly assumes `N.dim ≤ M.dim`. A nonempty regular fiber
already implies this bound by `RegularPointDimensionBound`; an empty
fiber supplies no such dimension information, and is allowed with an
empty atlas. Density of regular values does not assert that a regular
fiber is nonempty.

| Member | Statement |
|---|---|
| `RegularPointCoordinates` | near a regular source point, compatible charts make f a coordinate projection — card |
| `RegularLevelSubmanifold` | a regular fiber with `N.dim ≤ M.dim` admits an `(M.dim − N.dim)`-manifold atlas whose inclusion is a smooth embedding — card |
