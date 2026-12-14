# cat_comparison — geodesic comparison and first variation in CAT(0) spaces

Squeeze the comparison cosines by CAT comparison, then rewrite the distance difference quotient. Handle the case when the exterior point is the origin separately.

Follow the [proof route for P06](../../../erh_card_graph.md#p06) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `MetricInterpolantDef` | `metric_interpolant`: set(A) → (A → A → real) → A → A → real → A → bool |
| `CatSpaceDef` | `cat_space`: set(A) → (A → A → real) → bool |
| `CatRayDef` | `cat_ray`: set(A) → (A → A → real) → (real → A) → bool |

## Members

| Member | Statement |
|---|---|
| `CATComparison` | [P05](../../../erh_card_graph.md#p05) The squared midpoint inequality yields strong convexity at all parameters, unique geodesics, convex distances and the four-point difference estimate. These properties pass to the completion. — card |
| `FirstVariation` | [P06](../../../erh_card_graph.md#p06) Comparison angles of two nonconstant geodesic rays converge to the Alexandrov angle at their common origin. The right derivative of distance to an exterior point along a unit geodesic is minus the cosine of this angle. — card |
