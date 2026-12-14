# truncated_witt — truncation and carries in Witt coordinates

Use the distinct roots of X^(qⁿ)−X and verify closure. Lift a basis modulo q, generate each successive layer and count elements. Use one packing map across coordinates so integer linear forms commute with it. Track interpolation degrees with a copy overhead independent of n. The two finite grids share an algebraic closure and need no nesting assumption.

Follow the [proof route for R20](../../../../erh_card_graph.md#r20) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `WittAdditionDef` | `witt_addition`: field_ops(A) → num → num → group_ops(num → A) → bool |

## Members

| Member | Statement |
|---|---|
| `TruncatedWittAddition` | [R19](../../../../erh_card_graph.md#r19) Truncated Witt addition of length e exists on the algebraic closure and restricts to each finite subfield. Multiplication by q shifts the Frobenius powers by one coordinate, and weighted scalar dilations are additive. — card |
| `WittPacking` | [R20](../../../../erh_card_graph.md#r20) For every n≥1 there is a field of qⁿ elements in the fixed algebraic closure and an additive isomorphism from (ℤ/qᵉ)ⁿ to its length-e Witt group. — card |
