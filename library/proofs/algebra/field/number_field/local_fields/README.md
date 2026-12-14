# local_fields — completions of number fields and their local invariants

Use the multiplication determinant on a local integral basis. A unit acts invertibly. The cokernel for multiplication by π_w has (N𝔭)^f elements. Diagonalize over the discrete valuation ring to read off the order, then take inverses for negative powers.

Follow the [proof route for H01](../../../../../erh_card_graph.md#h01) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `AdicBallDef` | `adic_ball`: field_ops(complex) → (complex → int) → num → set(complex) |
| `AdicModelDef` | `adic_model`: field_ops(complex) → set(complex) → field_ops(complex) → (complex → int) → (complex → complex) → bool |
| `AdicFieldDef` | `adic_field`: field_ops(complex) → set(complex) → field_ops(complex) |
| `AdicOrderDef` | `adic_order`: field_ops(complex) → set(complex) → (complex → int) |
| `AdicMapDef` | `adic_map`: field_ops(complex) → set(complex) → (complex → complex) |
| `AdicIdealDef` | `adic_ideal`: field_ops(complex) → set(complex) → num → set(complex) |
| `AdicUnitsDef` | `adic_units`: field_ops(complex) → set(complex) → set(complex) |
| `AdicLiftDef` | `adic_lift`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (complex → complex) |
| `AdicTraceDef` | `adic_trace`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicNormDef` | `adic_norm`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicBaseDef` | `adic_base`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → set(complex) |
| `AdicGroupDef` | `adic_group`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → group_ops(permutation(complex)) |

## Members

| Member | Statement |
|---|---|
| `AdicCompletion` | [H39](../../../../../erh_card_graph.md#h39) At each finite place the completion admits a dense field embedding, a complete discrete valuation and a uniformizer of order one. — card |
| `LocalResidueTower` | [H40](../../../../../erh_card_graph.md#h40) Reduction from the global integers gives compatible isomorphisms 𝒪_F/𝔭ʳ ≅ 𝒪ᵥ/𝔭ᵥʳ. The finite quotients yield the principal-unit filtration and compactness of the closed unit ball. — card |
| `CompletionDegree` | [H41](../../../../../erh_card_graph.md#h41) For w above v, the completion embedding gives degree ef and multiplies orders by e. The absolute value extends uniquely to the specified completed extension. — card |
| `LocalGlobalDecomposition` | [H42](../../../../../erh_card_graph.md#h42) Scalar extension to Fᵥ decomposes the upper field into the finite product of completions above v. The global norm becomes the product of local norms and the trace their sum. — card |
| `DecompositionAction` | [H43](../../../../../erh_card_graph.md#h43) The decomposition group of a finite Galois extension identifies with the local Galois group, compatibly with residue action, inertia and Frobenius. — card |
| `LocalNormOrder` | [H01](../../../../../erh_card_graph.md#h01) With each uniformizer of order one, the local norm of x ≠ 0 has order f(w/v) times the order of x. It sends units to units. — card |
