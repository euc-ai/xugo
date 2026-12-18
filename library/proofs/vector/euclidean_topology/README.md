# euclidean_topology — the topology of ℝⁿ: its open sets, convergence by coordinates, compactness of closed bounded sets, and Brouwer's fixed point theorem on the cube

The n-vectors with the distance form a metric space
(`euclidean.EuclideanMetric`), and the open sets of ℝⁿ are that metric
space's open sets: `euclidean_topology(n)` is the metric topology of the
carrier `{u | vec⟨n⟩(u)}` under `vec_dist⟨n⟩`. "u is open" is membership,
`u ∈ euclidean_topology(n)`, as on the line; no openness predicate is
minted. The other constants are coordinatewise open boxes, the unit
cube, the unit sphere, the unit sphere as a space and the closed unit ball.

The space's own theorems are the metric chapter's, read at the n-vectors
and written in their vocabulary — a ball about c is the set of n-vectors
within r of c, not `ball({u | vec⟨n⟩(u)}, vec_dist⟨n⟩, c, r)`. That the
open sets form a topology and that its points are the n-vectors ask
nothing of the distance; that the balls are open and that two distinct
n-vectors lie in disjoint open sets read the distance's axioms, through
the instance. The radius about x is read as the distance from x, or in
the norm spelling the analysis chapters write, ‖y − x‖_n < r
(`OpenIffNorm`). A real function on ℝⁿ is continuous at an n-vector x
exactly when it has the ε-δ property there, the balls about x being the
open sets about it that it needs (`ContinuousAtEpsilonDelta`). Read from
these, ℝⁿ is open in itself, an open set holds only n-vectors, and a
constant map from ℝⁿ to the line is continuous. What ℝⁿ adds to a metric
space is its coordinates: a map
into ℝⁿ is continuous as its coordinates are, a sequence converges as
its coordinates do, a box is compact, being a product of intervals, so
the cube is sequentially compact, and Brouwer's theorem on the
cube is Kuhn's combinatorial lemma brought to the limit.

The chapter binds the real ring once, as `euclidean` does
(`WithInstance(comm_ring.CommRing, real_ring.CommRing)`), so its statements
spell `vec⟨n⟩(u)` and `dist⟨n⟩(u, v)`; and an unanchored numeral `&k` is
a real one (`WithCoerceDomain(RealDomain)`).

## The definitions (definitions.go and open_boxes.go)

| constant | reading |
|---|---|
| `euclidean_topology(n)` | `metric_topology({u \| vec⟨n⟩(u)}, vec_dist⟨n⟩)` |
| `euclidean_open_box⟨n⟩(a, b)` | `{u \| vec⟨n⟩(u) ∧ ∀i < n. a(i) < u(i) ∧ u(i) < b(i)}` |
| `euclidean_box⟨n⟩(a, b)` | `{u \| vec⟨n⟩(u) ∧ ∀i < n. a(i) ≤ u(i) ∧ u(i) < b(i)}` — the half-open box |
| `unit_cube(n)` | `{u \| vec⟨n⟩(u) ∧ ∀i. i < n ⇒ &0 ≤ u(i) ∧ u(i) ≤ &1}` |
| `euclidean_sphere(n)` | `{u \| vec⟨n + 1⟩(u) ∧ ‖u‖_(n + 1) = &1}` — the unit sphere Sⁿ in ℝⁿ⁺¹ |
| `euclidean_sphere_topology(n)` | `subtopology(euclidean_topology(n + 1), euclidean_sphere(n))` — Sⁿ as a space |
| `euclidean_ball(n)` | `{u \| vec⟨n⟩(u) ∧ ‖u‖_n ≤ &1}` — the closed unit ball Dⁿ; $D^{n+1}$ is bounded by euclidean_sphere(n) |

## The space (euclidean_topology.go)

| member | statement |
|---|---|
| `EuclideanTopology` | `is_topology(euclidean_topology(n))` |
| `EuclideanSpace` | `⋃euclidean_topology(n) = {u \| vec⟨n⟩(u)}` — the points of ℝⁿ are the n-vectors |
| `SphereSpace` | `⋃euclidean_sphere_topology(n) = euclidean_sphere(n)` — the points of Sⁿ are the points of the sphere |
| `EuclideanSecondCountable` | `second_countable_space(euclidean_topology(n))`, including n = 0 |
| `OpenIff` | `u ∈ euclidean_topology(n) ⇔ (∀x. x ∈ u ⇒ vec⟨n⟩(x)) ∧ (∀x. x ∈ u ⇒ ∃r. &0 < r ∧ ∀y. vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ u)` |
| `OpenIffNorm` | `u ∈ euclidean_topology(n) ⇔ (∀x. x ∈ u ⇒ vec⟨n⟩(x)) ∧ (∀x. x ∈ u ⇒ ∃r. &0 < r ∧ ∀y. vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ u)` |
| `BallOpen` | `vec⟨n⟩(c) ⇒ {y \| vec⟨n⟩(y) ∧ dist⟨n⟩(c, y) < r} ∈ euclidean_topology(n)` |
| `ContinuousAtEpsilonDelta` | `vec⟨n⟩(x) ⇒ (continuous_map_at(euclidean_topology(n), real_topology, f, x) ⇔ ∀ε. &0 < ε ⇒ ∃δ. &0 < δ ∧ ∀y. vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ \|f(y) - f(x)\| < ε)` |
| `EuclideanHausdorff` | `hausdorff(euclidean_topology(n))` — two distinct n-vectors lie in disjoint open sets |
| `EuclideanSpaceOpen` | `{u \| vec⟨n⟩(u)} ∈ euclidean_topology(n)` — ℝⁿ is open in itself |
| `OpenSubsetSpace` | `u ∈ euclidean_topology(n) ⇒ u ⊆ {x \| vec⟨n⟩(x)}` — an open set holds only n-vectors |
| `ConstantContinuous` | `continuous_map(euclidean_topology(n), real_topology, λx. c)` — a constant map to the line is continuous |
| `ContinuousThroughMap` | `continuous_map(euclidean_topology(m), euclidean_topology(n), P) ∧ (∀x. x ∈ K ⇒ P(x) ∈ U) ∧ continuous_map(subtopology(euclidean_topology(n), U), real_topology, f) ⇒ continuous_map(subtopology(euclidean_topology(m), K), real_topology, λx. f(P(x)))` |

An exhaustion of ℝⁿ by countably many compact sets (`CompactExhaustion`) makes it Lindelöf, and the metric
space theorem turns that into a countable base. Its open subspaces
therefore admit countable subcovers, as used in local analytic
arguments.

## Coordinates (coordinates.go)

A coordinate below n of a difference is at most its norm, and from n on
every point of ℝⁿ has the coordinate 0, so every coordinate is a
continuous real function on ℝⁿ. Conversely a map from any space
into ℝⁿ whose n coordinates are continuous at a point x is continuous at
x once it takes n-vector values on an open set s about x: an open set
about the image holds a ball of some radius r about it, each coordinate
stays within $\frac{r}{n+1}$ of its value on some open set about x, s met
with those n sets is an open set about x, and on it the image lies within
r of the image of x (`euclidean.CoordinateDistBound`). The space itself
being such an s at every point, a map is continuous as soon as it takes
its values in ℝⁿ and its n coordinates are continuous. The
chapter's table names «append»(a, t), the tuple a with its coordinate n
set to t, which appends t to an n-vector a; appending is continuous from
ℝⁿ × ℝ to ℝⁿ⁺¹, its coordinates being the second projection and the
coordinates of the first. So a function continuous at the points of a
set W of ℝⁿ⁺¹ is continuous along each slice t ↦ «append»(y, t) that W
holds over an interval. Appending one parameter to two points keeps their
distance. The cylinder over a compact set K, the image of K × ⟦a, b⟧ under
appending, is compact; so about a point x of an open set U, where W holds
the cylinder over U, a closed ball about x lies in U and a compact set
inside W holds the cylinder over that ball. Joining a pair of vectors
block after block, the first m coordinates those of the first and the
next n those of the second, is a homeomorphism of ℝᵐ × ℝⁿ onto ℝᵐ⁺ⁿ:
each coordinate of the join is a coordinate of one factor, and the two
blocks of a vector, each padded with 0, are its continuous inverse.
The unit cube is ℝⁿ met with the n slabs
0 ≤ x(i) ≤ 1, each the preimage of ⟦0, 1⟧ under a continuous coordinate,
so it is closed; it holds the zero vector, so it is not empty.

| member | statement |
|---|---|
| `CoordinateContinuous` | `continuous_map(euclidean_topology(n), real_topology, λx. x(i))` |
| `LinearFunctionalContinuous` | `continuous_map(euclidean_topology(2), real_topology, λx. a(0) * x(0) + a(1) * x(1))` — a linear functional on the plane is continuous |
| `ContinuousIffCoordinates` | `is_topology(T) ⇒ (continuous_map(T, euclidean_topology(n), f) ⇔ (∀x. x ∈ ⋃T ⇒ vec⟨n⟩(f(x))) ∧ (∀i. i < n ⇒ continuous_map(T, real_topology, λx. f(x)(i))))` |
| `ContinuousAtCoordinates` | `is_topology(T) ∧ s ∈ T ∧ x ∈ s ∧ (∀y. y ∈ s ⇒ vec⟨n⟩(f(y))) ∧ (∀i. i < n ⇒ continuous_map_at(T, real_topology, λy. f(y)(i), x)) ⇒ continuous_map_at(T, euclidean_topology(n), f, x)` |
| `AppendCoordinateVec` | `vec⟨n⟩(a) ⇒ vec⟨n + 1⟩(«append»(a, t))` |
| `AppendTruncation` | `vec⟨n + 1⟩(a) ∧ a(n) = t ⇒` the truncation of a to its first n coordinates is an n-vector, and `«append»` of it and t is a |
| `AppendCoordinateContinuous` | `continuous_map(product_topology(euclidean_topology(n), real_topology), euclidean_topology(n + 1), λp. «append»(fst(p), snd(p)))` |
| `AppendContinuous` | appending is continuous in each variable: x ↦ «append»(x, t) from ℝⁿ into ℝⁿ⁺¹ at each t, and t ↦ «append»(x, t) from the line into ℝⁿ⁺¹ at each n-vector x |
| `AppendSliceContinuous` | `vec⟨n⟩(y)`, W holding `«append»(y, t)` for t ∈ ⟦a, b⟧, G continuous at the points of W `⇒ real_continuous_on(⟦a, b⟧, λt. G(«append»(y, t)))` |
| `AppendDistance` | `‖«append»(y, t) - «append»(x, t)‖_(n + 1) = ‖y - x‖_n` |
| `AppendCylinderCompact` | `compact_in(euclidean_topology(n), K) ⇒ compact_in(euclidean_topology(n + 1), image(λp. «append»(fst(p), snd(p)), set_cross(K, ⟦a, b⟧)))` |
| `CompactCylinderAbout` | U open, W holding every `«append»(y, t)` with y ∈ U and t ∈ ⟦0, 1⟧, `x ∈ U ⇒ ∃ρ T.` ρ > 0, the closed ball of radius ρ about x inside U, T compact in ℝⁿ⁺¹ inside W holding `«append»(y, t)` for y in that ball and t ∈ ⟦0, 1⟧ |
| `BlockHomeomorphism` | joining a pair of vectors block after block, the first m coordinates from the first and the next n from the second, is a homeomorphism of ℝᵐ × ℝⁿ onto ℝᵐ⁺ⁿ |
| `CubeClosed` | `closed_in(euclidean_topology(n), unit_cube(n))` |
| `CubeNonempty` | `unit_cube(n) ≠ ∅` — the zero vector lies in the cube |

## Open boxes (open_boxes.go)

An open box uses independent strict lower and upper bounds in each
active coordinate. The bound functions may have arbitrary tails;
the points in the box are zero-padded n-vectors. At n = 0 there are
no active coordinates and every box is the singleton zero vector.

Boxes are open, and a sufficiently small box around any point of an
open set stays inside it.

| Member | Statement |
|---|---|
| `OpenBoxOpen` | Every coordinatewise open box is Euclidean open |
| `OpenBoxBasis` | Every point of an open set lies in a box contained in that set |

## Finite grids (grid.go)

| member | statement |
|---|---|
| `BoxGridCover` | the box `[-B, B]ⁿ` has a grid cover with `(p + 1)^n` centres and coordinate error at most `2B/p` |
| `TubeGridCover` | finitely many open cubes of edge 8δ cover the slab of ℝⁿ⁺¹ that is the box of half-width r about c times the height interval of half-height 2δ about h, with total volume at most 8ⁿ⁺¹·2ⁿ·δ·(2r)ⁿ |

## Paths and homeomorphisms (paths.go and homeomorphic_regions.go)

The straight segment between two n-vectors is a path in ℝⁿ, so a ball is
path-connected and every open subspace of ℝⁿ is locally path connected;
its path components are therefore open, closed in the subspace, and
path-connected in ℝⁿ. A homeomorphism of ℝⁿ has a homeomorphic inverse,
which carries closures and frontiers to closures and frontiers, so a
partition of the complement of f(c) into two open path-connected regions
with frontier f(c) pulls back to such a partition of the complement of c.

| member | statement |
|---|---|
| `SegmentPath` | the straight segment between two n-vectors is a path in ℝⁿ with those endpoints |
| `OpenSubspaceLocallyPathConnected` | every open subspace of ℝⁿ is locally path connected |
| `OpenSubspacePathComponent` | the path component of a point of an open set u of ℝⁿ, taken in the subspace on u, is open in ℝⁿ, closed in the subspace, path-connected, inside u, and holds the point |
| `HomeomorphismTransfersRegions` | the inverse of a Euclidean homeomorphism pulls back a partition of the complement into open path-connected regions, including their frontiers. A compact container gives a norm bound for its pulled-back region |

## Sequences (sequences.go)

A sequence of n-vectors converges exactly when each of its n coordinates
does: one way by the bound of a coordinate by the norm, the other
because two n-vectors whose n coordinates lie within ε/(n + 1) of each
other lie within ε (`euclidean.CoordinateDistBound`). A Cauchy sequence
of n-vectors has Cauchy coordinates; each
converges on the line, and the sequence converges to its n limits
extended by 0, so ℝⁿ is complete. A closed ball of ℝⁿ is closed in it,
hence complete.

| member | statement |
|---|---|
| `ConvergesIffCoordinates` | `(∀k. vec⟨n⟩(x(k))) ∧ vec⟨n⟩(l) ⇒ (metric_converges_to({u \| vec⟨n⟩(u)}, vec_dist⟨n⟩, x, l) ⇔ ∀i. i < n ⇒ (λk. x(k)(i)) ⟶ l(i))` |
| `EuclideanComplete` | `metric_complete({u \| vec⟨n⟩(u)}, vec_dist⟨n⟩)` |
| `ClosedBallComplete` | `vec⟨n⟩(c) ⇒ metric_complete({u \| vec⟨n⟩(u) ∧ ‖u − c‖_n ≤ r}, vec_dist⟨n⟩)` |

## Brouwer's fixed point theorem (fixed_point.go)

A map of the cube into itself labels each point and coordinate by the
direction it moves that coordinate: ⊥ where it does not move it down, ⊤
where it does not move it up, ⊥ on the lower faces and ⊤ on the upper
ones. Kuhn's lemma (`kuhn_labelling.KuhnLemma`) on the grid of width 1/p then
finds a cell in which every coordinate is moved up at one point and
down at another; the grid is carried into the cube by dividing each
coordinate by p, and the cube's labelling read through that scaling is ⊥
and ⊤ on the grid's faces, as Kuhn's lemma asks. No continuity has
entered yet. As p grows the cells have a convergent subsequence, and
the two points of each coordinate converge with them. A continuous map
of the cube carries convergent sequences of the cube to convergent
sequences: a sequence kept in the shrinking cells is squeezed onto
their limit coordinate by coordinate, its image onto the image of the
limit, and the limit is moved in no coordinate.

| member | statement |
|---|---|
| `KuhnLabelling` | `(∀x. x ∈ unit_cube(n) ⇒ f(x) ∈ unit_cube(n)) ⇒ ∃l.` l(x, i) ⊥ where x(i) = &0, ⊤ where x(i) = &1, `x(i) ≤ f(x)(i)` where ⊥ and `f(x)(i) ≤ x(i)` where ⊤ |
| `AlmostFixedCell` | `0 < p ∧ (∀x. x ∈ unit_cube(n) ⇒ f(x) ∈ unit_cube(n)) ⇒` some point q of the cube has, for each i < n, two points r, s of the cube within &1 / &p of it above in every coordinate with `r(i) ≤ f(r)(i)` and `f(s)(i) ≤ s(i)` |
| `BrouwerCube` | `(∀x. x ∈ unit_cube(n) ⇒ f(x) ∈ unit_cube(n)) ∧ continuous_map(subtopology(euclidean_topology(n), unit_cube(n)), euclidean_topology(n), f) ⇒ ∃x. x ∈ unit_cube(n) ∧ f(x) = x` |

## Compact sets of ℝⁿ (compactness.go and plane_orientation.go)

A box ⟦a, b⟧ⁿ is compact, by induction on n and without sequences: in ℝ⁰
every point is the zero vector, so the box is finite; the box of ℝⁿ⁺¹ is
the box of ℝⁿ times ⟦a, b⟧ with the second factor appended as the
coordinate n, and the product of two compact sets is compact and
appending is continuous, so the image is compact. The unit cube is the
box ⟦0, 1⟧ⁿ, so it is compact, and in a metric space a compact set is
sequentially compact (`complete_metric.CompactImpSequential`): a
sequence of the cube has a subsequence converging in the cube.
Heine–Borel follows:
a closed set whose points have norm at most B lies in the box ⟦−B, B⟧ⁿ,
and a closed set inside a compact set
is compact. The norm is continuous, two norms differing by at most the
distance between the vectors. Conversely a compact set is closed, ℝⁿ
being Hausdorff, and bounded, its norms being a compact set of reals:
the compact sets of ℝⁿ are exactly its closed bounded sets. So the
closed ball of radius r about an n-vector c, the closed ball of the
metric, is closed and its points have norm at most ‖c‖ + r, so it is
compact; the
closed unit ball Dⁿ, the points
whose norm lies in ⟦0, 1⟧, is closed and compact, and the unit sphere Sⁿ,
the points of ℝⁿ⁺¹ of norm exactly 1, is closed inside $D^{n+1}$ and
compact too. What $D^{n+1}$ holds besides Sⁿ is the open unit ball.
An open set of ℝⁿ is the union of an increasing sequence of compact sets,
each inside the interior of the next: the points of norm at most j whose
ball of radius 1/(j + 1) stays in the set. Each coordinate, a continuous
real function, takes a least and a greatest value on a nonempty compact
set. A real function continuous at every point of a compact set K, or
continuous on K as a subspace, is uniformly continuous on K (Heine–Cantor):
K with the distance is a compact metric space whose topology is that of K
in ℝⁿ (`complete_metric.HeineCantor`). A compact plane set with two distinct points has a pair at the
greatest distance, and a similarity of the plane turns that pair into the
set's only contacts with the two vertical sides of a rectangle, at one
height.

| member | statement |
|---|---|
| `BoxAppendCoordinate` | `{u \| vec⟨n + 1⟩(u) ∧ ∀i. i < n + 1 ⇒ a ≤ u(i) ∧ u(i) ≤ b} = image(λp. «append»(fst(p), snd(p)), set_cross({u \| vec⟨n⟩(u) ∧ ∀i. i < n ⇒ a ≤ u(i) ∧ u(i) ≤ b}, ⟦a, b⟧))` |
| `BoxCompact` | `compact_in(euclidean_topology(n), {u \| vec⟨n⟩(u) ∧ ∀i. i < n ⇒ a ≤ u(i) ∧ u(i) ≤ b})` |
| `CubeSubsequence` | `(∀k. x(k) ∈ unit_cube(n)) ⇒ ∃σ l. (∀j. σ(j) < σ(j + 1)) ∧ l ∈ unit_cube(n) ∧ metric_converges_to({u \| vec⟨n⟩(u)}, vec_dist⟨n⟩, x ∘ σ, l)` |
| `HeineBorel` | `closed_in(euclidean_topology(n), k) ∧ (∀x. x ∈ k ⇒ ‖x‖_n ≤ B) ⇒ compact_in(euclidean_topology(n), k)` |
| `CompactIffClosedBounded` | `compact_in(euclidean_topology(n), k) ⇔ closed_in(euclidean_topology(n), k) ∧ ∃B. ∀x. x ∈ k ⇒ ‖x‖_n ≤ B` |
| `CompactCoordinateExtremes` | `compact_in(euclidean_topology(n), k) ∧ k ≠ ∅ ⇒ ∃m M. m ∈ k ∧ M ∈ k ∧ (∀x. x ∈ k ⇒ m(i) ≤ x(i) ∧ x(i) ≤ M(i))` |
| `CompactUniformlyContinuous` | f continuous at every point of a compact K of ℝⁿ, `&0 < ε ⇒ ∃δ. &0 < δ ∧ ∀y z. y ∈ K ∧ z ∈ K ∧ ‖y - z‖_n < δ ⇒ \|f(y) - f(z)\| < ε` |
| `CompactSubspaceUniformlyContinuous` | f a continuous map from a compact K of ℝⁿ, as a subspace, to the line, `&0 < ε ⇒ ∃δ. &0 < δ ∧ ∀y z. y ∈ K ∧ z ∈ K ∧ ‖y - z‖_n < δ ⇒ \|f(y) - f(z)\| < ε` |
| `CompactExhaustion` | `U ∈ euclidean_topology(n) ⇒ ∃K.` each K(j) compact, `K(j) ⊆ U ∧ K(j) ⊆ interior(euclidean_topology(n), K(j + 1))`, and every point of U in some K(j) |
| `NormContinuous` | `continuous_map(euclidean_topology(n), real_topology, λx. ‖x‖_n)` |
| `BallCompact` | `compact_in(euclidean_topology(n), euclidean_ball(n))` |
| `ClosedBallCompact` | `vec⟨n⟩(c) ⇒ compact_in(euclidean_topology(n), {y \| vec⟨n⟩(y) ∧ ‖y - c‖_n ≤ r})` |
| `CompactPlaneRectangleOrientation` | a compact plane set with two distinct points is carried by a plane similarity into a rectangle whose top and bottom lie strictly beyond its image, with a farthest pair of its points as the image's only contacts with the left and right sides, at the same height |
| `SphereSubsetBall` | `euclidean_sphere(n) ⊆ euclidean_ball(n + 1)` |
| `BallMinusSphere` | `euclidean_ball(n + 1) ∖ euclidean_sphere(n) = {u \| vec⟨n + 1⟩(u) ∧ ‖u‖_(n + 1) < &1}` |
| `SphereCompact` | `compact_in(euclidean_topology(n + 1), euclidean_sphere(n))` |
| `OpenBoxConvex` | An open box of ℝⁿ is convex |
| `CombinationContinuous` | A combination f(x)•u(x) + g(x)•v(x) of continuous maps into ℝⁿ with continuous real coefficients is continuous |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
