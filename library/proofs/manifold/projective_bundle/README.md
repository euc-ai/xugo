# projective_bundle — projection lines and injective cohomological pullback

For a smooth manifold `M : manifold_ops(A)` and a smooth rank-`r` bundle `E : projection_bundle_ops(A)`, the fibre consists of rank-one Hermitian projections `Q` with `E.projection · Q = Q`. In a local unitary frame, each positive diagonal entry selects an affine projective chart; ratios of matrix entries give its complex coordinates, assembling the total space into the manifold record `projective_bundle_manifold(M, E, r)` (with model fibre `projective_model_manifold(r)`). The tautological projection `Q` and its orthogonal complement `E.projection - Q` split the pulled-back bundle.

The cohomological splitting principle uses proper pullback along these actual compact-fibre bundles. Fibre integration of the `(r - 1)`st power of the dual tautological first Chern class is one, giving a left inverse to pullback. No Euler class is cancelled.

## Members

| Member | Statement or role |
|---|---|
| `SpaceDef` | Definition of `projective_space` |
| `topologyDef` | Definition of `projective_topology` |
| `frameEntryDef` | Definition of `projective_frame_entry` |
| `chartDef` | Definition of `projective_chart` |
| `ManifoldDef` | Definition of `projective_bundle_manifold` |
| `TautologicalDef` | Definition of `projective_tautological` |
| `complementDef` | Definition of `projective_complement` |
| `modelManifoldDef` | Definition of `projective_model_manifold` |
| `trivializationDef` | Definition of `projective_frame_map` |
| `fiberIntegralDef` | Definition of `projective_fiber_integral` |
| `fiberClassDef` | Definition of `projective_fiber_class` |
| `hyperplanePowerDef` | Definition of `projective_hyperplane_power` |
| `compactFiberClassDef` | Definition of `projective_compact_fiber_class` |
| `ProjectiveManifold` | The projective bundle is smooth and its projection is proper — card |
| `TautologicalSplitting` | The tautological line and orthogonal complement split the pulled-back bundle — card |
| `PullbackInjective` | Projective pullback is injective on ordinary de Rham cohomology — card |
| `CompactPullbackInjective` | Projective pullback is injective on compact de Rham cohomology — card |
| `ModelOrientation` | The projective model is compact with its complex orientation — card |
| `FiberIntegral` | Projective fibre integration satisfies the geometric local formula — card |
| `HyperplaneNormalization` | The top hyperplane power has fibre integral one — card |
| `ProjectiveLeftInverse` | Projective fibre integration after hyperplane multiplication is a left inverse to ordinary pullback — card |
| `FiberIntegralCompact` | Projective fibre integration preserves compact support — card |
| `FiberIntegralDifferential` | Projective fibre integration commutes with exterior differentiation — card |
| `FiberIntegralStokes` | The degree-zero fibre integral of an exact `(2(r - 1) - 1)`-form vanishes — card |
| `CompactProjectiveLeftInverse` | The same hyperplane integral is a left inverse to compact pullback — card |
