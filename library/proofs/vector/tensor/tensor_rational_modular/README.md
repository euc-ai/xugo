# tensor_rational_modular — comparison between rational and modular tensor formats

Prescribe the two wire values to a new leg. If the constraints fail, separate them, eliminate that leg and track both errors in the unblocked preorder. Insert midpoints first and use dyadic density for general ratios.

Follow the [proof route for A35](../../../../erh_card_graph.md#a35) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ModularBaseDef` | `modular_base`: field_ops(complex) |
| `ModularPowerDef` | `modular_power`: site_tensor(complex, B) → num → site_tensor(complex, B) |
| `ModularDigitDef` | `modular_digit`: (num → num) → num → num → num |
| `ModularWindowDef` | `modular_window`: field_ops(complex) → num → complex → bool |
| `ModularErrorDef` | `modular_error`: field_ops(complex) → num → complex → bool |
| `ModularTermDef` | `modular_term`: set(B) → site_tensor(complex, B) → (B → (num → num) → (num → num) → complex) → (B → num → num) → complex |
| `ModularMapsDef` | `modular_maps`: field_ops(complex) → set(B) → num → (B → (num → num) → (num → num) → complex) → bool |
| `ModularApproxDef` | `modular_approx`: field_ops(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → num → num → num → real → ((B → (num → num) → (num → num) → complex) → bool) → bool |
| `ModularRationalDef` | `modular_rational`: set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool |
| `ModularCutDef` | `modular_cut`: set(B) → set(B) → site_tensor(complex, B) → num → bool |
| `ModularPointDef` | `modular_point`: set(B) → (site_tensor(complex, B) → real) → bool |
| `ModularLengthDef` | `modular_length`: (site_tensor(complex, B) → real) → B → B → real |

## Members

| Member | Statement |
|---|---|
| `TwoErrorCutRank` | [A26](../../../../erh_card_graph.md#a26) Every bipartite flattening rank is monotone under entrywise two-error tests of bounded map height. In particular the natural order on diagonals is preserved. — card |
| `RationalTwoErrors` | [A25](../../../../erh_card_graph.md#a25) The rational two-error preorder on at least two sites is characterized by comparison at every modular spectral point. — card |
| `TreeCrossingRule` | [A27](../../../../erh_card_graph.md#a27) If all rational modular wire distances satisfy the tree four-point condition, crossings of width w admit at most 2^(w/D) planar terms of accuracy Aw and height C(A,D)w for every positive A,D and sufficiently large w. The two side widths sum to at most w. — card |
| `RationalMidpoints` | [A35](../../../../erh_card_graph.md#a35) Rational modular wire distances are closed under pullback, positive rescaling and limits. Intermediate points can be inserted at any ratio while preserving all old distances. — card |
