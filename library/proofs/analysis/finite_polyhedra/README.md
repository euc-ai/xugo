# finite_polyhedra — support functions and infimal convolution

The coordinate projection, `FiniteProjection`, is Fourier–Motzkin elimination. It starts with the identity rows. At each coordinate it keeps the zero rows and pairs positive and negative rows so their weighted combination cancels the coordinate. The remaining inequalities give a nonempty interval of possible values for the removed coordinate, so a solution lifts by back-substitution, and the rows formed along the way are nonnegative certificates of the projected inequalities. The plane is ℝ², and the chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

A cut is a vector a read as the half-plane a(0)·x(0) + a(1)·x(1) ≤ −a(2); a cut set is the set of plane points meeting each cut of a set. Cut sets are closed and hold the hull of any nonempty set of their points. The shadow on the plane of a finite linear system is a finite cut set, and a linear functional on a bounded nonempty finite cut set is maximized at a vertex. `PolygonPresentation` combines them: the hull of finitely many plane points is the shadow of the system of their weighted averages, and a bounded nonempty set cut out by finitely many cuts is the hull of its finitely many vertices.

The support of the intersection is computed by LP duality. A point v of both hulls splits its dot product with x as v·y + v·(x − y), which lies below h_S(y) + h_T(x − y), so the support of the intersection is a lower bound of the splits. For the converse, list the pairs of a point of S and a point of T and ask for a split y with s·y + t·(x − y) ≤ m on every pair. Projecting both coordinates of y away is Farkas' lemma for that system: each certificate is a nonnegative weighting of the pairs balanced in both coordinates, and weak duality (`BalancedWeightsBound`) shows that such a weighting satisfies its inequality, so the system is solvable and `SplitAttainsBound` gives a split reaching the support. The bound by the pointwise minimum holds because every point of the intersection lies below both supports.

## Definitions

| Member | Statement |
|---|---|
| `PlaneSupportDef` | `plane_support`: set(num → real) → (num → real) → real |
| `PlaneHullDef` | `plane_hull`: set(num → real) → set(num → real) |
| `PlaneTapDef` | `plane_tap`: (num → real) → (num → real) → real |
| `PlaneCutsDef` | `plane_cuts`: set(num → real) → set(num → real) |
| `PlaneConvolutionDef` | `plane_convolution`: ((num → real) → real) → ((num → real) → real) → (num → real) → real |

## Members

| Member | Statement |
|---|---|
| `FiniteProjection` | [Proof](projection.go) Eliminating coordinates from finite weak affine inequalities gives an equivalent projected system with nonnegative row certificates and feasible back-substitution. Rational matrices allow rational multipliers. |
| `PlaneCutsCoordinates` | [Proof](polygon_presentation.go) A point lies in the cut set of T exactly when it is a plane vector and a(0)·x(0) + a(1)·x(1) ≤ −a(2) for every cut a of T. |
| `HullInsideCuts` | A cut set holds the hull of each nonempty set of its points. |
| `PointSupport` | [Proof](point_support.go) The support of a single point is its inner product with the direction. |
| `CutsClosed` | A cut set is closed in the plane. |
| `VertexMaximizes` | A linear functional on a bounded nonempty set cut out by finitely many cuts attains its maximum at a vertex, a point of the set at which two cuts with independent slopes are tight. |
| `PlaneProjectionCuts` | The shadow on the plane of a finite system of linear inequalities is cut out by finitely many cuts. |
| `PolygonPresentation` | Finite nonempty planar hulls have finite closed half-space descriptions. Every bounded nonempty intersection of finitely many closed half-spaces has a finite vertex description. |
| `PlaneDotCoordinates` | [Proof](polygon_support.go) The plane dot product is the sum of the two coordinate products. |
| `PointBelowSupport` | A point of a finite set is below its support function. |
| `SupportAttained` | The support of a finite nonempty set in a direction of the plane is the value of one of its points. |
| `SupportLeastBound` | A bound on v·u over a nonempty set bounds its support at u. |
| `WeightedDot` | v·u for a weighted average v is the weighted sum of the r(k)·u. |
| `HullHoldsAverage` | A weighted average of points of a finite set lies in its plane hull. |
| `SupportSumBound` | A bound on s·y + t·z over all pairs bounds h_S(y) + h_T(z). |
| `BalancedWeightsBound` | Weak duality: balanced pair weights give Σ w(i)·(q(i)·x) ≤ (Σ w)·m. |
| `SplitAttainsBound` | Strong duality: a bound m on the intersection is reached by a split h_S(y) + h_T(x − y) ≤ m. |
| `PolygonSupport` | For two intersecting convex polygons the infimal convolution of their support functions equals the support of their intersection and is bounded by their pointwise minimum. |
