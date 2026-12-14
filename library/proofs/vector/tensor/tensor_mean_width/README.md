# tensor_mean_width — width of a finite configuration in the spectral plane

Start with equality on segments. Add triangles from the fan triangulation, using G32 for their half-perimeter bound and submodularity to subtract the full length of each shared diagonal. Interior edges cancel. Apply G36 to the resulting upper bound to get the reverse inequality.

Follow the [proof route for G07](../../../../erh_card_graph.md#g07) for prerequisites and sources.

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
| `ConvexPolygonPerimeter` | [G31](../../../../erh_card_graph.md#g31) A finite planar hull admits a cyclic normal fan. For an origin-symmetric hull the support function is a sum of absolute linear forms. — card |
| `PlaneWidth` | [G04](../../../../erh_card_graph.md#g04) The half-arc integral of planar support equals half the perimeter of the convex hull. A segment contributes its length. — card |
| `TriangleWireBound` | [G32](../../../../erh_card_graph.md#g32) The shared-bit price at three sites is at most half the sum of the three pairwise distances. — card |
| `CopyWidth` | [G06](../../../../erh_card_graph.md#g06) The price of a shared bit is monotone and submodular on intersecting finite sets of spectral sites. — card |
| `FlatWidthLower` | [G36](../../../../erh_card_graph.md#g36) A half-perimeter upper bound throughout a flat convex region also implies the matching lower bound for the shared-bit price. — card |
| `FlatLaw` | [G07](../../../../erh_card_graph.md#g07) In an isometrically embedded convex planar region, every finite nonempty configuration has shared-bit price equal to its planar width. — card |
