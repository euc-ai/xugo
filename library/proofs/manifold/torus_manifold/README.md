# torus_manifold — the closed smooth torus and its half-period Euclidean chart

The n-torus `torus_manifold(n)` is the product of n unit circles, normalized to zero after coordinate n, packed as a `manifold_ops(num → complex)` record with rotated stereographic charts. The half-period exponential chart embeds an open cube, and a coordinatewise bounded diffeomorphism first carries all of Euclidean space into that cube.

This closed ambient manifold supplies the analytic index for compactly supported Euclidean symbols. Its construction is geometric; the Fourier sequence model is connected through the same 2π angular coordinates.

## Members

| Member | Statement or role |
|---|---|
| `CarrierDef` | Definition of `smooth_torus_carrier` |
| `chartDef` | Definition of `smooth_torus_chart` |
| `TorusManifoldDef` | Definition of `torus_manifold(n)` |
| `cubeMapDef` | Definition of `torus_cube_map` |
| `EuclideanMapDef` | Definition of `torus_euclidean_map` |
| `ClosedTorus` | `torus_manifold(n)` is a compact smooth manifold with carrier `smooth_torus_carrier(n)` — card |
| `CubeDiffeomorphism` | The coordinate compression is a diffeomorphism onto the half-period cube — card |
| `EuclideanOpenEmbedding` | `euclidean_manifold(n)` embeds as an open subset of `torus_manifold(n)` — card |
