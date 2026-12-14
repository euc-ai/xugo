# chern_thom — Chern–Thom comparison with the fixed Koszul convention

For a smooth manifold `M : manifold_ops(A)` and a smooth rank-`r` bundle `E : projection_bundle_ops(A)`, the Koszul complex uses `Λ E`, even to odd, and on a line its map is `z`. With `ch = tr exp(-F/(2 pi i))`, its fibre character is `(-1)^r Td(E*)^{-1}`. The formula below is supported correctly: on a noncompact base it applies to the Thom image of a compact K class `a : set(relative_triple(A))`, not to the bare Koszul triple.

The line calculation uses the Euclidean angular transgression form, normalized angular volume, and smooth radial cutoff from [angular_form](../../vector/angular_form/README.md). Higher rank follows by projective pullback injection, the actual tautological splitting, multiplicativity and base change of fibre integration. This comparison is independent of both analytic and topological numerical indices.

## Members

| Member | Statement or role |
|---|---|
| `DualDef` | Definition of `projection_dual` |
| `InverseToddDef` | Definition of `inverse_todd_class` |
| `InverseTodd` | The inverse Todd class satisfies the graded convolution identity — card |
| `correctedCharacterDef` | Definition of `thom_corrected_character` |
| `LineKoszulCharacter` | The line Koszul character has the negative dual-Todd correction — card |
| `ChernThom` | The rank-r Koszul Thom character has correction (-1)^r Td(E*) inverse — card |
