# projection_geometry — smooth total spaces and local unitary frames

A frame is an actual rectangular matrix of smooth orthonormal columns spanning `im E` on an open set of a smooth manifold `M : manifold_ops(A)` for a bundle `E : projection_bundle_ops(A)`. Bundle charts use the base chart followed by real and imaginary fibre coordinates in interleaved order, assembling the total space into the manifold records `projection_total_manifold(M, E, r)` and `projection_oriented_manifold(M, E, r)`. Their smooth structure is independent of the chosen frames. Constant rank `r` fixes the total dimension `M.dim + 2 * r`; varying-rank statements apply separately to components.

## Members

| Member | Statement or role |
|---|---|
| `FrameDef` | Definition of `smooth_projection_frame` |
| `chartDef` | Definition of `projection_total_chart` |
| `TotalManifoldDef` | Definition of `projection_total_manifold` |
| `OrientedManifoldDef` | Definition of `projection_oriented_manifold` |
| `FiberProperSupportDef` | Definition of `projection_fiber_proper` |
| `hasFiberIntegralDef` | Definition of `projection_has_fiber_integral` |
| `FiberIntegralDef` | Definition of `projection_fiber_integral` |
| `LocalFrame` | Every point has a smooth unitary frame for the projection bundle — card |
| `TotalManifold` | The local frame charts define a smooth total space and projection — card |
| `TotalOrientation` | A base orientation and complex fibre orientation orient the total space — card |
| `FiberIntegralExistsUnique` | Fibre-proper forms have a unique fibre integral with the local coordinate formula — card |
| `FiberIntegralCompact` | Fibre integration preserves compact support — card |
| `FiberIntegralDifferential` | Fibre integration commutes with exterior differentiation — card |
| `FiberIntegralStokes` | The degree-zero fibre integral of an exact fibre-proper (2r−1)-form vanishes — card |
| `FiberIntegrandCompact` | In a framed chart the fibre integrand over a base point is smooth and compactly supported in the fibre coordinates — card |
