# wire_geometry — wire-distance families: their tables, tangent cones and flat norms

A wire family W (`wire_family`) is a family of finite distance tables —
pseudometrics, convex in Busemann's sense and obeying the crossing law
`wire_crossing` — closed under renumbering with scaling, under segment
insertion and under limits. The squared CAT(0) comparison and the tripod law
describe wire-distance tables admitting segment insertions. The tripod law in
`TightSector` implies that a family missing a planar table obeys the
four-point condition. A strict violation therefore forces the family to
realize every finite planar table.

The chapter reads the ultrafilters and pseudometrics of `topology/`, the real
ultralimits of `topology/metric_ultralimit`, the CAT(0) comparison of
`topology/cat_comparison`, the right limits at 0 of `real/real_function_limits`
(a monotone limit, its uniqueness, the dilation of a right derivative), a dense
sequence in [0, 1] of `real/rational`, and `vector/plane_norm`: its seminorm
laws, the maximal inscribed ellipse of a norm on the plane, its plane geometry
(Cramer's rule, distances in coordinates, a far point along a ray, a linear
change of coordinates), and the table entries `«admissible»`, `«maximal»` and
`«continuousN»` the wire norms spell. It reads nothing of tensors.
`vector/tensor/price_distance_crossing` reads its crossing law, which the price
distances of a spectral price obey.

## Definitions

| Member | Statement |
|---|---|
| `WireCrossingDef` | `wire_crossing`: num → (num → num → real) → bool |
| `WireFamilyDef` | `wire_family`: (num → (num → num → real) → bool) → bool |
| `WireFlatDef` | `wire_flat`: (num → (num → num → real) → bool) → bool |
| `MarkedWiresDef` | `marked_wires`: (num → (num → num → real) → bool) → (num → (num → num → real) → (A → num) → bool) → bool |

## Wire-distance tables

`TightSector` proves the squared CAT(0) comparison and the tripod law for a wire-distance family. A finite table of the family is realized inside an admissible geodesic pseudometric, the ultralimit of nested interpolations along a cofinite ultrafilter (`GeodesicRealization`). At a point of a segment its tangent cone, the pointed ultralimit of the dilations, carries two tangent sectors with unit axes (`TangentConeUltralimit`, `SegmentTangentSectors`). A sector distance that scales along rays and contracts under dilations is a seminorm (`SectorSeminorm`); in the coordinates of a maximal inscribed ellipse a norm whose tables are admissible is Euclidean, since the family's crossing law (`wire_crossing`) gives the cosine law (`WireNormEuclidean`, `WireNormFlat`), and a rank-one seminorm gives the tripod. The two sector comparisons yield the squared bound. [Tight sectors](tight_sector.go)

`NonTreeFlat` inserts the point of the segment xz that balances y's two tripod routes, and routes y to a fourth point through it: a strict violation of the four-point condition forces every finite planar table. [Non-tree flatness](non_tree_flat.go)

| Member | Statement |
|---|---|
| `TightSector` | A wire-distance family obeys the squared CAT(0) comparison at any point dividing a segment, the fraction unconstrained. If some finite planar table is absent, distances from a segment point to a third point satisfy the tripod equality. |
| `NonTreeFlat` | A wire-distance family with a strict violation of the tree four-point condition realizes every finite Euclidean plane distance table. |

### Admissible tables and their ultralimits ([wire_tables.go](wire_tables.go), [geodesic_realization.go](geodesic_realization.go))

| Member | Statement |
|---|---|
| `AdmissibleTableAgreement` | A table agreeing below its size with an admissible table of a wire family is admissible. |
| `AdmissibleUltralimit` | A bounded family of distance functions whose finite tables are admissible on sets of an ultrafilter has an admissible ultralimit. |
| `AdmissibleBusemannPseudometric` | A distance whose finite tables all belong to a wire family is a pseudometric on the whole type, convex in Busemann's sense (`pseudometric`, `busemann_convex`). |
| `GeodesicUltralimit` | The admissible ultralimit of distances with approximate interpolants on sets of the ultrafilter is geodesic. |
| `AdmissiblePointedUltralimit` | Admissible distances whose approximate interpolants stay within the radius about base points have a geodesic admissible pointed ultralimit. |
| `GeodesicRealization` | A table of a wire family is realized inside an admissible geodesic pseudometric. |
| `TangentConeUltralimit` | An admissible geodesic pseudometric has an admissible geodesic tangent cone at every point: the pointed ultralimit of its dilations. |

### Tangent sectors and seminorms ([tangent_sectors.go](tangent_sectors.go), [sector_seminorm.go](sector_seminorm.go))

| Member | Statement |
|---|---|
| `AdmissibleQuadrantSector` | Two unit-speed rays whose chords grow linearly span an admissible sector on the quadrant: a pseudometric that scales along rays and contracts under dilations, with the two rays as its axes. |
| `TangentConeRays` | At a point of a segment, the tangent cone carries unit rays toward both ends and toward a third point: the first two are opposite, each makes a homogeneous chord with the third, and at the original lengths they are no farther apart than the original points. |
| `SegmentTangentSectors` | At a point of a segment, an admissible geodesic pseudometric has two tangent sectors with unit axes whose first axes reach at least 2 together and which, at the original lengths, are at most the original sides. |
| `SectorSeminorm` | A sector distance that is a symmetric pseudometric, scales along rays, contracts under dilations and has admissible finite tables is a seminorm of the difference, whose difference tables are admissible. |

### Wire norms ([wire_norm.go](wire_norm.go))

| Member | Statement |
|---|---|
| `WireNormEuclidean` | A norm on the plane whose distance tables are admissible to a wire family is Euclidean in the coordinates of a maximal inscribed ellipse. |
| `WireNormFlat` | A definite norm on the plane whose difference tables are admissible makes the family flat, and N(x, −y)² is a quadratic form x² + y² − 2xy·c. |

## Cards

| Member | Statement |
|---|---|
| `ConstrainedKirszbraun` | A marked wire table dominated by a scaled planar distance extends along any finite injection with the same bound and all marked entries preserved. — card |
