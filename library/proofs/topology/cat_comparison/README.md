# cat_comparison — geodesic comparison and first variation in CAT(0) spaces

A CAT(0) space here (`cat_space`) is a geodesic metric space in which every point at a fraction t along a base, a `metric_interpolant`, satisfies the quadratic comparison inequality against every third point. The chapter derives that inequality from its midpoint case, together with the convexity of distance between interpolants and the four-point bound, and states the first variation of distance along geodesic rays (`cat_ray`).

`CATComparison` extends the midpoint inequality to every fraction by doubling residuals. The residual of a probe at an interpolant is its squared distance less the comparison bound. The midpoint inequality on the base from the start to a point at twice the fraction (measured from the nearer end, the base reversed past one half) shows that twice a residual is at most another residual of the same base and probe. The residuals are bounded above by the detour through the start, so their least upper bound is at most its own half, and no residual is positive. Two interpolants at the same fraction t on bases with a common start lie at most t times the distance of the far ends apart; a bridge point at fraction t on the base from a to y then gives the convexity of distance between interpolants. Comparing the points at fraction t on the diagonals from a to y and from b to x bounds t(1 − t)(d(a,y)² + d(b,x)² − d(a,x)² − d(b,y)²) by (1 − t)²d(a,b)² + t²d(x,y)², and at the fraction $\frac{d(a,b)}{d(a,b) + d(x,y)}$ this is the four-point bound, a base of length zero making its endpoints coincide; the bound applied again with x and y exchanged gives the absolute value.

## Definitions

| Member | Statement |
|---|---|
| `MetricInterpolantDef` | `metric_interpolant`: set(A) → (A → A → real) → A → A → real → A → bool |
| `CatSpaceDef` | `cat_space`: set(A) → (A → A → real) → bool |
| `CatRayDef` | `cat_ray`: set(A) → (A → A → real) → (real → A) → bool |

## Members

| Member | Statement |
|---|---|
| `CATComparison` | A geodesic metric space with the squared midpoint inequality is a CAT(0) space: quadratic comparison holds at every fraction, distances between interpolants at the same fraction are convex, and the four-point difference is bounded by twice the product of the two base lengths. |
| `FirstVariation` | Comparison angles of two nonconstant geodesic rays converge to the Alexandrov angle at their common origin. The right derivative of distance to an exterior point along a unit geodesic is minus the cosine of this angle. — card |
