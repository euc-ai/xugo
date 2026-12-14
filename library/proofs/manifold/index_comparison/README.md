# index_comparison — the normal Bott model and equality of the two indices

Compactly supported tangent classes are realized on the closed torus `torus_manifold(n)` through the half-period Euclidean chart. A Riemannian metric transports the analytic cotangent index to tangent classes on `tangent_manifold(M)`; its independence is a theorem. Open equal-dimensional embeddings use the differential, its inverse on the open tangent image, and compact-support extension.

The normal Bott operator supplies embedding compatibility. Its full orthogonal covariance descends through normal frames; the graded product is glued after order reduction, and its Gaussian spectral gap controls localization. The resulting symbol is the Thom pushforward with the fixed z convention. Point normalization uses the same model. `EmbeddingIndexComparison` equates `analytic_index(M, a)` directly with `embedding_topological_index` for any chosen embedding, metric, and tangent tube, and `AtiyahSingerIndex` reads `topological_index(M, a)` from the existence of one such witness without invoking topological embedding independence.

## Members

| Member | Statement or role |
|---|---|
| `tangentOpenPushDef` | Definition of `tangent_open_push` |
| `tangentAnalyticDef` | Definition of `tangent_analytic_index` |
| `euclideanCoordinatesDef` | Definition of `euclidean_tangent_coordinates` |
| `ambientClassDef` | Definition of `torus_ambient_class` |
| `AmbientIndexDef` | Definition of `euclidean_analytic_index` |
| `OpenTangentTransport` | An equal-dimensional open smooth embedding induces the specified tangent K-theory transport — card |
| `EuclideanTangentCoordinates` | Euclidean tangent coordinates give a proper homeomorphism with complex coordinate space — card |
| `TangentIndexMetricIndependent` | The tangent analytic index is independent of the metric identification — card |
| `AmbientIndexHomomorphism` | The ambient Euclidean analytic index is a homomorphism — card |
| `BottEmbeddingIndex` | The normal Bott pushforward preserves the analytic index — card |
| `PointAnalyticIndex` | The unit class of a point has analytic index one — card |
| `AmbientBottNormalization` | The ambient Bott generator has analytic index one — card |
| `EmbeddingIndexComparison` | The analytic index equals `embedding_topological_index` for any embedding, metric, and tangent tube — card |
| `AtiyahSingerIndex` | The analytic and topological indices agree — card |
