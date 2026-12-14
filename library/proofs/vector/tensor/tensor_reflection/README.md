# tensor_reflection — two reflected planes and their wire costs

Compare the savings on a further copy at the shared point (t−1,0). Drop the extra holding points only in the subtracted term. Compute both increments by width, reflect the strip and integrate the positive difference over slopes from one to t. Bound the discarded tail by integrating the inverse square.

Follow the [proof route for D08](../../../../erh_card_graph.md#d08) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `MirrorRateDef` | `mirror_rate`: (num → real) → real |
| `MirrorPagesDef` | `mirror_pages`: set(num) → set(num) → set(num) → (num → num → real) → bool |
| `LanePermutationDef` | `lane_permutation`: num → (num → num) → bool |
| `MirrorVectorDef` | `mirror_vector`: ring_ops(A) → set(num → real) → num → num → (num → num → A) → site_tensor(A, num → real) |
| `MirrorLabelsDef` | `mirror_labels`: set(num) → set(num) → set(num) → site_tensor(A, num) → num → num → set(num → num) |
| `MirrorTwistDef` | `mirror_twist`: ring_ops(A) → set(num) → set(num) → set(num) → site_tensor(A, num) → num → site_tensor(A, num) |
| `MirrorExpenseDef` | `mirror_expense`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → set(num) → set(num) → (num → num → real) → site_tensor(A, num) → num → real |
| `PermutedPriceDef` | `permuted_price`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → set(num) → set(num) → (num → num → real) → site_tensor(A, num) → real |

## Members

| Member | Statement |
|---|---|
| `PermutationLimit` | [D04](../../../../erh_card_graph.md#d04) Twisting tensor powers by a shared permutation gives a finite limiting price, monotone under restriction and subadditive under products — card |
| `ControlledVectors` | [D03](../../../../erh_card_graph.md#d03) The normalized price of vectors controlled from a lower half-plane has supremum one — card |
| `WireWitness` | [D05](../../../../erh_card_graph.md#d05) A wire between the two vertical unit points has limiting price 2 log d — card |
| `UnfoldPages` | [D06](../../../../erh_card_graph.md#d06) Realize both spectral planes with common controls and wire distance two, bounding the specified tensor by its twisted price — card |
| `ReflectedDiagonal` | [D07](../../../../erh_card_graph.md#d07) The limiting diagonal price in the common strip is the reflected width times log d — card |
| `MirrorBound` | [D08](../../../../erh_card_graph.md#d08) The normalized mirror increment converges and loses at most 1/(2t) from the infinite-arc lower bound — card |
