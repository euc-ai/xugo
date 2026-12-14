# smooth_projection_bundle — smooth Hermitian projections over a manifold and the smooth maps between their images

A smooth projection bundle `E : projection_bundle_ops(A)` over a smooth manifold `M : manifold_ops(A)` has ambient size `E.size` and matrix function `E.projection` whose real and imaginary entries are smooth on `M`, vanishing outside `⋃M.topology` and the `E.size × E.size` square, and Hermitian idempotent at every point of `⋃M.topology`. Its image is the bundle; the rank may vary between components of a disconnected base. A smooth bundle map from `im E` to `im F` is a smooth rectangular matrix function fixed by `F.projection` on the left and `E.projection` on the right.

These are the smooth counterparts of [projection_bundle](../../topology/projection_bundle/README.md)'s continuous bundles and maps. The pointwise complex matrix facts (`RealifiedDeterminant` and `HermitianPositiveInverse`) live in [complex_matrix](../../complex/complex_matrix/README.md). Sobolev sections, connections and characteristic forms, frames and total spaces are built on them in their own chapters.

## Members

| Member | Statement or role |
|---|---|
| `SmoothProjectionDef` | Definition of `smooth_projection_bundle` |
| `SmoothBundleMapDef` | Definition of `smooth_projection_map` |
| `SmoothNormalizedInverse` | A normalized inverse of a smooth map between smooth Hermitian projections has smooth entries — card |
| `SmoothBundleContinuous` | A smooth projection bundle is a continuous projection bundle — card |
