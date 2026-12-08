# convex_topology — contraction, nearest points, and Brouwer's theorem on compact convex sets and the ball

A coordinatewise open box of ℝⁿ is convex, the empty box among them,
and so is the closed unit ball. A convex set is path-connected along its
segments, and a nonempty one contracts to any of its points along
straight lines. A nonempty closed set has a point nearest to any vector:
the distance attains its minimum on a compact part of the set. In a
convex set, a point y is nearest to x precisely when ⟪x − y, z − y⟫ ≤ 0
for every z in the set; applying this inequality at two vectors shows
that their nearest points lie no farther apart than the vectors do. So
choosing a nearest point for each vector gives a continuous map that
fixes the set: a nonempty closed convex set is a retract of ℝⁿ. No
constant names the nearest point; the members state it by its
minimizing property.

Brouwer's theorem on the cube follows from Kuhn's lemma in
`euclidean_topology`. A nonempty compact convex set lies in a box
⟦−R, R⟧ⁿ, and the nearest point retracts ℝⁿ onto it
(`ClosedConvexRetract`). Rescaling the box onto the unit cube maps the
set into the cube; rescaling back and retracting maps the cube onto the
set and undoes the first map there, so the cube's fixed point property
passes to the set (`continuous.RetractionFixedPoint`). The closed unit
ball is compact, convex and holds the zero vector, so its case is a
corollary.

## Contraction and the nearest point (nearest_point.go)

| member | statement |
|---|---|
| `OpenBoxConvex` | `convex(euclidean_open_box⟨n⟩(a, b))` — card |
| `BallConvex` | `convex(euclidean_ball(n))` |
| `ConvexContractible` | `convex(k) ∧ k ≠ ∅ ∧ k ⊆ {u \| vec⟨n⟩(u)} ⇒ contractible_space(subtopology(euclidean_topology(n), k))` |
| `ConvexPathConnected` | `convex(k) ∧ k ⊆ {u \| vec⟨n⟩(u)} ⇒ path_connected_in(euclidean_topology(n), k)` |
| `NearestPointExists` | `closed_in(euclidean_topology(n), k) ∧ k ≠ ∅ ∧ vec⟨n⟩(x) ⇒ ∃y. y ∈ k ∧ ∀z. z ∈ k ⇒ dist⟨n⟩(x, y) ≤ dist⟨n⟩(x, z)` |
| `NearestPointVariational` | for k convex and y ∈ k: `(∀z. z ∈ k ⇒ dist⟨n⟩(x, y) ≤ dist⟨n⟩(x, z)) ⇔ ∀z. z ∈ k ⇒ ⟪x - y, z - y⟫_n ≤ &0` |
| `NearestPointNonexpansive` | for k convex and y, y' ∈ k nearest to x, x': `dist⟨n⟩(y, y') ≤ dist⟨n⟩(x, x')` |
| `ClosedConvexRetract` | `closed_in(euclidean_topology(n), k) ∧ convex(k) ∧ k ≠ ∅ ⇒ retract_of(euclidean_topology(n), k)` |

## Brouwer's fixed point theorem (fixed_point.go)

| member | statement |
|---|---|
| `CompactConvexFixedPoint` | `compact_in(euclidean_topology(n), k) ∧ convex(k) ∧ k ≠ ∅ ⇒ fixed_point_property(subtopology(euclidean_topology(n), k))` |
| `BallFixedPoint` | `fixed_point_property(subtopology(euclidean_topology(n), euclidean_ball(n)))` |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
