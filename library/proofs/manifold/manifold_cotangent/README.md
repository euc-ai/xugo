# manifold_cotangent — covectors, the cotangent manifold and metric comparison

A covector on a smooth manifold `M` is a normalized family of linear coordinate
functionals at one base point. Compatibility is expressed by equal pairing with
every tangent vector; equivalently its components transform by the inverse
transpose Jacobian. The cotangent charts put the base coordinates before the
fibre coordinates, and `cotangent_manifold(M)` packs the `2 * M.dim` dimension,
induced topology, and lifted atlas into one `manifold_ops` record.

A Riemannian metric `g` (`riemannian_metric_on(M, g)`) gives a smooth fibrewise
isomorphism `cotangent_metric_flat(M, g)` from `tangent_manifold(M)` to
`cotangent_manifold(M)`. This is a proper map on total spaces even though the
projection to the base is generally not proper. Compact-support K theory is
transported through this actual map.

## Members

| Member | Statement or role |
|---|---|
| `CovectorDef` | Definition of `cotangent_covector(M, x, ξ)` |
| `BundleDef` | Definition of `cotangent_bundle(M)` |
| `FromChartDef` | Definition of `cotangent_from_chart(M, c, x, u)` |
| `chartDef` | Definition of `cotangent_chart(M, c)` |
| `CotangentManifoldDef` | Definition of `cotangent_manifold(M)` as a `mk_manifold(2 * M.dim, ...)` record |
| `MetricFlatDef` | Definition of `cotangent_metric_flat(M, g)` |
| `ScaleDef` | Definition of `cotangent_scale(t, p)` |
| `CoordinateCovector` | Inverse-transpose transport constructs a covector with the prescribed chart value — card |
| `CoordinateReconstruction` | A covector is reconstructed from its value in one active chart — card |
| `CotangentManifold` | `cotangent_manifold(M)` is a smooth manifold with carrier `cotangent_bundle(M)` — card |
| `ProjectionSmooth` | The cotangent projection to `M` is smooth — card |
| `MetricIdentification` | A Riemannian metric gives a smooth proper tangent-to-cotangent homeomorphism — card |
