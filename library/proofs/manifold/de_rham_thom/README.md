# de_rham_thom — fibre-compact Thom forms and geometric pushforward

For a smooth manifold `M : manifold_ops(A)` and a smooth rank-`r` bundle `E : projection_bundle_ops(A)`, the Thom form is a closed fibre-proper `2r`-form on `projection_total_manifold(M, E, r)` whose actual fibre integral is one. It is not chosen by an inverse identity on cohomology. Wedging it with a pulled-back compact form defines the cohomological Thom map `compact_de_rham_thom(M, E, r, k)`. Fibre integration `compact_de_rham_fiber(M, E, r, k)` supplies its inverse as a theorem; the construction uses local compact radial forms and the relative de Rham gluing argument. Base vectors precede the complex-oriented fibre vectors.

## Members

| Member | Statement or role |
|---|---|
| `thomFormDef` | Definition of `projection_thom_form` |
| `ThomMapDef` | Definition of `compact_de_rham_thom` |
| `fiberMapDef` | Definition of `compact_de_rham_fiber` |
| `ThomForm` | The selected Thom form is closed, fibre-proper and has fibre integral one — card |
| `ThomHomomorphism` | Wedge with the Thom form defines a compact cohomology homomorphism — card |
| `FiberHomomorphism` | Fibre integration defines a compact cohomology homomorphism — card |
| `ThomLeftInverse` | Fibre integration is a left inverse of the Thom map — card |
| `ThomRightInverse` | Fibre integration is a right inverse of the Thom map — card |
| `LowerDegreeZero` | Compact cohomology vanishes below the real fibre dimension — card |
| `ThomFormIndependent` | Every normalized closed fibre-proper Thom form induces the same compact Thom map — card |
| `FiberProjectionFormula` | Fibre integration satisfies the horizontal-first projection formula — card |
