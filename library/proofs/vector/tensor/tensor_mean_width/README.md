# tensor_mean_width — width of a finite configuration in the spectral plane

For a finite set, the angles at which two vertices tie cut the turn into arcs, each supported throughout by the vertex that wins at its midpoint: the cyclic normal fan (`ConvexPolygonPerimeter`). For a symmetric set the projected seam jumps change sign exactly at two opposite arcs, so their absolute values telescope to four times the support and the quarter-edges express the support.

For a specified normal fan, integrate each supporting vertex's projection on its own arc (`PlaneWidth`). At a shared normal, the difference of the two primitives is the length of the edge between the vertices. Periodicity gives the same identity at the final seam.

The width of a finite set is half the integral of its support function over a full turn of directions (`plane_width`). The support of a finite nonempty set grows with the set (`PlaneSupportMono`), on a union is the larger of the two supports (`PlaneSupportUnion`), scales with a nonnegative multiple of the direction (`PlaneSupportDirectionScale`) and is continuous along the circle of directions (`PlaneSupportContinuous`), so it has an integral over a turn, twice the width (`PlaneSupportIntegral`). Integrating the comparison of two supports, a nonempty part of a finite set has at most the width of the set (`PlaneWidthMonotone`); points on segments between points of the set raise no support and add no width (`PlaneWidthSegmentPoints`). Translating a set keeps its width and scaling it by r ≥ 0 multiplies the width by r (`PlaneWidthTranslate`, `PlaneWidthScale`).

Start with equality on segments. Add triangles from the fan triangulation, using `TriangleWireBound` for their half-perimeter bound and submodularity to subtract the full length of each shared diagonal. Interior edges cancel. Apply `FlatWidthLower` to the resulting upper bound to get the reverse inequality.

The triangle bound itself is a degeneration. Over an infinite field the diagonal of size m² on three sites is the value at zero of a polynomial curve whose other values are restrictions of the triangle of three wires of size 2m (`TriangleDegeneration`, through `PolynomialCurve`); a finite field is first embedded in an algebraically closed one. At m = 2ⁿ this reads n·2d ≤ (n + 1)·p for the bit price d and the perimeter p, and n grows without bound.

In [TriangleWireBound](triangle_wires.go) each edge has its own diagonal price. `PriceProduct` adds those three prices along the bracketing of the wire product, giving the perimeter with a common logarithmic factor.

The plane is ℝ², and the chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`, their difference `u - v` and a multiple `r • u`.

## Definitions

| Member | Statement |
|---|---|
| `HalfArcDef` | `half_arc`: ((num → real) → real) → real |
| `PlaneWidthDef` | `plane_width`: set(num → real) → real |
| `GeomPriceDef` | `geom_price`: ring_ops(A) → (site_tensor(A, num → real) → real) → bool |
| `PolygonFanDef` | `polygon_fan`: set(num → real) → num → (num → real) → (num → num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `ConvexPolygonPerimeter` | [Proof](polygon_perimeter.go) A finite nonempty set has a cyclic normal fan in the plane, and when it is symmetric through the origin its support function on the plane is a sum of absolute values of linear forms. |
| `PlaneWidth` | [Proof](plane_width.go) Twice the planar width of a finite nonempty set equals the sum of the edge lengths of a cyclic normal fan. |
| `PlanePairWidth` | [Proof](plane_width.go) The mean width of two points of the plane is their distance. |
| `WidthConvexPoint` | [Proof](plane_width.go) The width of a finite set Z with one more point is convex in the point: at (1 − t)x + ty it is at most (1 − t) times the width of Z with x plus t times the width of Z with y. |
| `PlaneDotTranslate` | [Proof](width_motion.go) The plane dot product adds over a translation of its first argument. |
| `TranslateFiniteNonempty` | [Proof](width_motion.go) The translate of a finite nonempty set is finite and nonempty. |
| `PlaneSupportTranslate` | [Proof](width_motion.go) Translating a finite nonempty set by v raises its support in every direction by the dot product with v. |
| `DistTranslate` | [Proof](width_motion.go) Translating two points by the same vector keeps their distance. |
| `PlaneWidthTranslate` | [Proof](width_motion.go) The width of a finite nonempty set does not change under translation. |
| `PlaneDotScale` | [Proof](width_motion.go) Scaling the first argument of the plane dot product by r scales the product by r. |
| `PlaneSupportScale` | [Proof](width_motion.go) Scaling a finite nonempty set by r ≥ 0 scales its support in every direction by r. |
| `DistScale` | [Proof](width_motion.go) Scaling two points by r ≥ 0 scales their distance by r, in any dimension. |
| `PlaneWidthScale` | [Proof](width_motion.go) Scaling a finite nonempty set by r ≥ 0 scales its width by r. |
| `CopyWidth` | The price of a shared bit is monotone and submodular on intersecting finite sets of spectral sites. — card |
| `FlatWidthLower` | A half-perimeter upper bound throughout a flat convex region also implies the matching lower bound for the shared-bit price. — card |
| `FlatLaw` | In an isometrically embedded convex planar region, every finite nonempty configuration has shared-bit price equal to its planar width. — card |

### Support and width of a finite set

| Member | Statement |
|---|---|
| `PlaneSupportMono` | [Proof](label_plane_support.go) The support of a nonempty set in a direction is at most the support of a finite set containing it. |
| `PlaneSupportUnion` | [Proof](label_plane_support.go) The support of the union of two finite nonempty sets is the larger of the two supports. |
| `PlaneSupportDirectionScale` | [Proof](label_plane_support.go) Scaling the direction by c ≥ 0 scales the support of a finite nonempty set by c. |
| `PlaneSupportContinuous` | [Proof](label_plane_support.go) Along the circle of directions the support of a finite nonempty set is continuous. |
| `PlaneSupportIntegral` | [Proof](widthconv_support_integral.go) The support of a finite nonempty set along the circle of directions integrates over a full turn to twice the width of the set. |
| `PlaneWidthMonotone` | [Proof](ray_width_monotone.go) A nonempty part of a finite set has width at most that of the set. |
| `PlaneWidthSegmentPoints` | [Proof](conetap_width_segment_points.go) Adding to a finite nonempty set finitely many points, each on a segment between two of its points, leaves the width unchanged. |

### The triangle bound

| Member | Statement |
|---|---|
| `TriangleWireBound` | [Proof](triangle_wires.go) The shared-bit price at three sites is at most half the sum of the three pairwise distances. |
| `TriangleDegeneration` | [Proof](triangle_degeneration.go) Over a field, every spectral point on three distinct sites values the diagonal of size m² at most the triangle of three wires of size 2m. |

### Products over three points

The triangle construction uses [nonzero products](../site_tensor/products.go), [paired labels and weighted label maps](../site_tensor/label_maps.go).

| Member | Statement |
|---|---|
| `ProductOverThreePoints` | [Proof](finite_products.go) The product over three distinct points is the product of the three values. |

### Angles in the plane

| Member | Statement |
|---|---|
| `PolarDirectionPeriodic` | [Proof](plane_angles.go) The polar direction repeats after a full turn. |
