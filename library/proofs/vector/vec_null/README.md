# vec_null — null sets in Euclidean space by countable cube covers

A subset of ℝⁿ is null when it has countable open cube covers of
arbitrarily small total n-volume. The volume series uses `real_sums`;
no measure or integration of characteristic functions is involved.
Every set is constrained to the zero-padded n-vector carrier.

In positive dimension cube j has centre c(j), radius r(j) ≥ 0 and
strict coordinate inequalities |x(i) − c(j)(i)| < r(j) for i < n.
A radius-zero cube is empty and contributes zero to the sum, so empty
and finite covers are sequences too. In dimension zero only the
empty set is null.

## The null ideal

Subsets and countable unions preserve nullity. A bounded coordinate
subspace can be covered with cubes whose total volume tends to zero
when its dimension is smaller than the ambient dimension. A nonempty
open set, on the other hand, contains a closed cube of positive side
length; compactness and the finite covering volume inequality prevent
its volume from being arbitrarily small.

| member | statement |
|---|---|
| `NullSetDef` | `vec_null_set⟨n⟩(S)`: countable cube covers of arbitrarily small total volume, with only the empty set null at n = 0 |
| `NullSetPositiveDimension` | `0 < n ⇒` `vec_null_set⟨n⟩(S)` holds exactly when S consists of n-vectors with countable cube covers of arbitrarily small total volume |
| `NullSetFiniteCubes` | in positive dimension, a set of n-vectors is null when for every ε > 0 finitely many cubes of one radius cover it with total volume below ε |
| `NullEmpty` | the empty set is null in every dimension |
| `NullZeroDimension` | `vec_null_set⟨0⟩(S) ⇔ S = ∅` |
| `NullSubset` | `S ⊆ T ∧ vec_null_set⟨n⟩(T) ⇒ vec_null_set⟨n⟩(S)` |
| `NullUnion` | the union of two null sets is null |
| `NullCountableUnion` | the union of a countable family of null sets is null |
| `NullCoordinateSubspace` | `a < b ⇒ vec_null_set⟨b⟩({x \| vec⟨a⟩(x)})` |
| `OpenNonemptyNotNull` | a nonempty open subset of positive-dimensional ℝⁿ is not null — card |

## Images

A locally Lipschitz map preserves null sets in equal dimensions.
The hypotheses use `lipschitz_map` on an open neighbourhood of every
point; this includes the requirement that the image lies in the target
carrier. A covering cube need not stay inside such a neighbourhood:
choose a point of its intersection with the set and centre the image
cube there. A countable neighbourhood cover reduces the local result
to the countable-union law.

For a map from ℝᵃ to ℝᵇ with a < b, extend it to an open cylinder by
ignoring the last b − a coordinates. Its original domain is null in
ℝᵇ, so the same-dimensional result gives null image. This result is
independent of Sard and serves Euclidean projection arguments for
immersions and embeddings.

| member | statement |
|---|---|
| `LocallyLipschitzPreservesNull` | a locally Lipschitz map on an open subset of ℝⁿ carries every null subset to a null set |
| `NullSwapCoordinates` | exchanging two active coordinates preserves nullness |
| `LowerDimensionalImageNull` | a locally Lipschitz map on an open subset of ℝᵃ has null image in ℝᵇ when a < b |

## Images with a power bound (power_cover.go)

On a bounded set in ℝⁿ, a map with ‖f(x) − f(y)‖ ≤ C·‖x − y‖^q is
covered cell by cell: a grid of (p + 1)ⁿ cells of mesh 2B/p, and over
each cell one image cube of radius D/p^q, with D = 1 + C·H^q the strict
margin the open cubes need. The total volume is at most
2ⁿ(2D)ᵐ·pⁿ/p^(qm), which tends to zero as p grows exactly because
n < mq. The padded series of N equal cubes, the volume a finite
equal-radius cover contributes, is the internal member
`paddedCubeSeriesSum`; `NullSetFiniteCubes` reads it, and this theorem
and the compact-slice theorem both close through that criterion.

| member | statement |
|---|---|
| `BoundedPowerImageNull` | a power bound of order q, with constant C ≥ 0, on a bounded subset of ℝⁿ makes its image null in ℝᵐ when n < mq |

## Compact slices

The slice of K ⊆ ℝⁿ⁺¹ at last coordinate t is
`{x | vec⟨n⟩(x) ∧ «append»(x, t) ∈ K}` (euclidean_topology's
«append»), and it is compact: the continuous truncation carries the
points of K at height t onto it (a section of the proof). Each slice is
null, so finitely many small cubes cover it, and a tube lemma (another
section) extends those cubes to the points of K at nearby heights.
Heine–Borel on the bounded heights keeps finitely many such slabs. On
a grid of heights whose step δ is below a quarter of every kept radius
and slab half-width, each kept cube is replaced by equal cubes of
radius 4δ (`TubeGridCover`), and a count of the tubes (a third
section) bounds their total volume by ε/2. This is a compact-set
theorem; it makes no claim about arbitrary sets with null slices.

| member | statement |
|---|---|
| `CompactNullSlices` | a compact K ⊆ ℝⁿ⁺¹ whose every n-dimensional slice is null is null |

The cards are statements awaiting proofs; their notes describe the
arguments and their dependencies expose the remaining card frontier.
