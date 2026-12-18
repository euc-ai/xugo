# jordan_curve — the Jordan curve theorem in the plane, by Maehara's route through Brouwer's fixed point theorem

A simple closed curve in the plane is a subset of ℝ² homeomorphic to the
unit circle, as subspaces; an arc is one homeomorphic to the unit
interval. Both are stated through `homeomorphic` and no constant is
minted.

Maehara's proof reads Brouwer's theorem twice. First, two paths across a
rectangle, one from its left side to its right side and one from its
bottom to its top, meet. Perturb the pair of path parameters by the
coordinate discrepancies and clip both parameters to the unit
interval. Brouwer gives a fixed pair of parameters, and the endpoint
conditions force both discrepancies to vanish. Second, Tietze extension
gives a retraction onto the arc. On a bounded complementary component,
paste that retraction to the identity outside the component. In a
square surrounding the component, the resulting map fixes the boundary
and omits every point of the component. Brouwer forces such a map to
hit every interior point. The exterior of a large rectangle lies in one
path component, so the arc complement is path connected.

The Jordan curve theorem follows: the complement of the curve is the
union of two disjoint nonempty open path-connected sets, one of them
bounded, each with the curve for its frontier. Orient a containing
rectangle so a farthest pair forms its unique left and right contacts.
Split the curve into two arcs at those contacts. Their crossings of the
vertical midline locate a point trapped in a bounded component. A closed
path-connected barrier joining the horizontal sides rules out a second
bounded component:
any such component would have closure contacts on both vertical sides
and would have to meet the path. A frontier that omits a curve point
lies in an arc of the curve. The arc's path-connected complement
then rules out that omission. The midline argument that traps the point
and builds the barrier is one member, OrientedCurveBarrier, whose steps
share one configuration of points and arcs; it has a file of its own,
oriented_curve_barrier.go.

## The plane separation theorem

| member | statement |
|---|---|
| `RectangleCrossing` | a path f in the horizontal strip `b ≤ y ≤ t` with `f(&0)(0) = l`, `f(&1)(0) = r` meets a path g in the vertical strip `l ≤ x ≤ r` with `g(&0)(1) = b`, `g(&1)(1) = t`: `∃σ τ. σ, τ ∈ ⟦0, 1⟧ ∧ f(σ) = g(τ)` |
| `EuclideanPlanePoints` | The points of the Euclidean topology on ℝ² are the plane. |
| `ArcComplementPathConnected` | `s ⊆ vec_plane ∧ homeomorphic(«I», subtopology(euclidean_topology(2), s)) ⇒ path_connected_in(euclidean_topology(2), vec_plane ∖ s)` |
| `JordanCurve` | for `c ⊆ {x \| vec⟨2⟩(x)}` with `homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))`: there are disjoint nonempty open path-connected u and v with `u ∪ v = {x \| vec⟨2⟩(x)} ∖ c`, u bounded, and `frontier(euclidean_topology(2), u) = c = frontier(euclidean_topology(2), v)` |

## Crossings and frontiers

| member | statement |
|---|---|
| `PathConnectedRectangleCrossing` | Two path-connected sets meeting the two pairs of opposite sides of a rectangle intersect when the first lies in the rectangle's horizontal strip and the second in its vertical strip. |
| `RectangleExteriorPathConnected` | The complement of a closed rectangle in the plane is path connected. |
| `CoordBoxOpenClosed` | A box of two open sets of the line is open in the plane, and one of two closed sets is closed. |
| `RectangleCompact` | A closed rectangle of the plane is compact. |
| `ClosedBarrierMeetsRegion` | A path-connected set within a rectangle meets a closed path-connected set joining the horizontal sides if its closure meets both vertical sides at points off that set. |
| `CurveComplementComponentFrontier` | A nonempty open part of a Jordan curve's complement, closed relative to the complement and omitting a complementary point, has frontier equal to the curve. |
| `NormalizeCurveArcs` | A plane homeomorphism puts a farthest pair of a Jordan curve at the vertical sides of a rectangle, at one height, and splits the image there into two arcs. |
| `OrientedCurveBarrier` | A curve in a rectangle made of two arcs meeting at the side contacts traps a complementary component in the rectangle, leaves the exterior in another, and carries a closed path-connected barrier joining the horizontal sides within the curve and those two components. |
| `JordanComplementPartition` | A closed path-connected barrier joining the horizontal sides, within a Jordan curve, the component trapped in the rectangle and the one holding its exterior, leaves no third component; both have the curve for frontier. |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
