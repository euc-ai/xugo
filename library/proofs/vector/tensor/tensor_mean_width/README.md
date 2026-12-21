# tensor_mean_width — width of a finite configuration in the spectral plane

For a finite set, the angles at which two vertices tie cut the turn into arcs, each supported throughout by the vertex that wins at its midpoint: the cyclic normal fan (`ConvexPolygonPerimeter`). For a symmetric set the projected seam jumps change sign exactly at two opposite arcs, so their absolute values telescope to four times the support and the quarter-edges express the support.

For a specified normal fan, integrate each supporting vertex's projection on its own arc (`PlaneWidth`). At a shared normal, the difference of the two primitives is the length of the edge between the vertices. Periodicity gives the same identity at the final seam.

Start with equality on segments. Add triangles from the fan triangulation, using `TriangleWireBound` for their half-perimeter bound and submodularity to subtract the full length of each shared diagonal. Interior edges cancel. Apply `FlatWidthLower` to the resulting upper bound to get the reverse inequality.

The triangle bound itself is a degeneration. Over an infinite field the diagonal of size m² on three sites is the value at zero of a polynomial curve whose other values are restrictions of the triangle of three wires of size 2m (`TriangleDegeneration`, through `PolynomialCurve`); a finite field is first embedded in an algebraically closed one. At m = 2ⁿ this reads n·2d ≤ (n + 1)·p for the bit price d and the perimeter p, and n grows without bound.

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
| `PlaneDotTranslate` | [Proof](width_translate.go) The plane dot product adds over a translation of its first argument. |
| `TranslateFiniteNonempty` | [Proof](width_translate.go) The translate of a finite nonempty set is finite and nonempty. |
| `PlaneSupportTranslate` | [Proof](width_translate.go) Translating a finite nonempty set by v raises its support in every direction by the dot product with v. |
| `DistTranslate` | [Proof](width_translate.go) Translating two points by the same vector keeps their distance. |
| `PlaneWidthTranslate` | [Proof](width_translate.go) The width of a finite nonempty set does not change under translation. |
| `CopyWidth` | The price of a shared bit is monotone and submodular on intersecting finite sets of spectral sites. — card |
| `FlatWidthLower` | A half-perimeter upper bound throughout a flat convex region also implies the matching lower bound for the shared-bit price. — card |
| `FlatLaw` | In an isometrically embedded convex planar region, every finite nonempty configuration has shared-bit price equal to its planar width. — card |

### The triangle bound

| Member | Statement |
|---|---|
| `TriangleWireBound` | [Proof](triangle_wires.go) The shared-bit price at three sites is at most half the sum of the three pairwise distances. |
| `TriangleDegeneration` | [Proof](triangle_degeneration.go) Over a field, every spectral point on three distinct sites values the diagonal of size m² at most the triangle of three wires of size 2m. |
| `PriceFromSpectralOrder` | [Proof](price_comparison.go) Spectral prices follow the spectral order on a finite set of at least two sites. |

### Site tensors

| Member | Statement |
|---|---|
| `SiteProductNonzero` | [Proof](site_tensors.go) Over an integral domain the product of two nonzero tensors on the same sites is nonzero. |
| `RestrictionByWeightedLabelMap` | A tensor restricts from another when a label map and local weights carry its coefficients from the other's. |
| `PairDiagonalCoefficient` | A two-site diagonal's coefficient at the word reading u and v at its sites is one exactly when u = v. |
| `NumberLabelPairs` | The pairs of number labels below m are m·m labels, each decoded by its first two coordinates. |
| `ProductOverThreePoints` | [Proof](finite_products.go) The product over three distinct points is the product of the three values. |

### Angles in the plane

| Member | Statement |
|---|---|
| `PolarDirectionPeriodic` | [Proof](plane_angles.go) The polar direction repeats after a full turn. |

### Sequences and functions on the line

| Member | Statement |
|---|---|
| `ShiftedMultiplesBound` | [Proof](real_line.go) If n·a ≤ (n + 1)·b for every n ≥ 1, then a ≤ b. |
