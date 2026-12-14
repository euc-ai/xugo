# tensor_masks — pressure comparisons for masks

Propagate the read by Frobenius and take the common cutoff A = sup S+1. Remove the exponential tail at fixed t. Recover labels by Vandermonde interpolation in powers zero through q−1. The N-copy system has at most 1+N(q−1) total-degree classes and costs at most (q−1)A/t per copy. Sum this bound over finite lists.

Follow the [proof route for R16](../../../../erh_card_graph.md#r16) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `MaskLayoutDef` | `mask_layout`: set(num) → set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → real) → (num → real) → bool |
| `MaskProfileDef` | `mask_profile`: set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → real) → (num → real) → num → (num → real) → real |
| `MaskTapDef` | `mask_tap`: ring_ops(A) → set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → A) → num → num → ((num → num) → A) |
| `MaskCoefficientsDef` | `mask_coefficients`: ring_ops(A) → set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → A) → num → (num → num) → (num → num) → site_tensor(A, num) |
| `LabelWordDef` | `label_word`: set(num) → ((num → real) → num → num → num) → num → (num → num) → (num → real) → (num → num) |
| `MaskedSectorDef` | `masked_sector`: ring_ops(A) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → A) → (num → num → real) → num → (num → num) → site_tensor(A, num → real) |
| `MaskedScoresDef` | `masked_scores`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → set(num) → (num → num) → (num → num) → (num → num) → (num → num → A) → (num → num → real) → (num → real) → real → set(real) |
| `MaskBillDef` | `mask_bill`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → A) → (num → (num → real) → real) → real → real → bool |
| `DecompositionReadDef` | `decomposition_read`: ring_ops(A) → set(A) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → (num → num → (num → num) → A) → (num → num → real) → (num → real) → (num → (num → num) → A) → ((num → real) → real) → bool |
| `MaskLawDef` | `mask_law`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(A) → bool |

## Members

| Member | Statement |
|---|---|
| `BosePressure` | [R14](../../../../erh_card_graph.md#r14) For integral coefficients preserving the available bases under reduction, the local and dominating geometric pressures equal the same integral of maximum basis weight minus the row baseline. — card |
| `MaskBound` | [R15](../../../../erh_card_graph.md#r15) For a signal read by decompositions, a mask strictly below that read at zero costs between its dummy pressure and that pressure plus the Bose integral of the positive profile gap, including for marked systems and integral local data. — card |
| `EnvelopePrinciple` | [R29](../../../../erh_card_graph.md#r29) For two families of masks on the same signals, the difference of their normalized prices is at most the sum of the scaled Bose integrals of the positive envelope differences. Equal envelopes give equal prices. — card |
| `FrobeniusRead` | [R16](../../../../erh_card_graph.md#r16) In prime characteristic q, a mask covering a full multiplicative set of scales for a prime-field signal recovers its basis copy with cost at most (q−1)(sup S+1)/t in projected coordinates. — card |
