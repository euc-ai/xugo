# finite_polyhedra — support functions and infimal convolution

At a maximizing point of the intersection, split the target normal between the two normal cones. Otherwise separate the closed finitely generated cone by a nearest point and move in the separating direction to increase the objective. Use paired half-spaces for points and segments, G23 to change presentations and G22 to prove the required closedness.

Follow the [proof route for G10](../../../erh_card_graph.md#g10) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `PlaneSupportDef` | `plane_support`: set(num → real) → (num → real) → real |
| `PlaneHullDef` | `plane_hull`: set(num → real) → set(num → real) |
| `PlaneCutsDef` | `plane_cuts`: set(num → real) → set(num → real) |
| `PlaneConvolutionDef` | `plane_convolution`: ((num → real) → real) → ((num → real) → real) → (num → real) → real |

## Members

| Member | Statement |
|---|---|
| `FiniteProjection` | [G22](../../../erh_card_graph.md#g22) Eliminating coordinates from finite weak affine inequalities gives an equivalent projected system with nonnegative row certificates and feasible back-substitution. Rational matrices allow rational multipliers. — card |
| `PolygonPresentation` | [G23](../../../erh_card_graph.md#g23) Finite nonempty planar hulls have finite closed half-space descriptions. Every bounded nonempty intersection of finitely many closed half-spaces has a finite vertex description. — card |
| `PolygonSupport` | [G10](../../../erh_card_graph.md#g10) For two intersecting convex polygons the infimal convolution of their support functions equals the support of their intersection and is bounded by their pointwise minimum. — card |
