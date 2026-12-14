# tensor_local_price — local tensor prices and changes of labels

Use convexity from A02 and take the right limit of Pₐ/a at P₀ = 0. A nonzero difference of lifts has strictly negative origin price, giving folding error o(a). Width scales with a, so two copies of the unit give W(S) log 2. Check products, scaling and restrictions.

Follow the [proof route for A14](../../../../erh_card_graph.md#a14) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ModularIndicesDef` | `modular_indices`: set(B) → site_tensor(complex, B) → set(B → num → num) |
| `ModularScaleDef` | `modular_scale`: complex → site_tensor(complex, B) → site_tensor(complex, B) |
| `TensorPlaceNormDef` | `tensor_place_norm`: field_ops(complex) → set(complex) → set(num → real) → site_tensor(complex, num → real) → real |
| `TensorValuationRingDef` | `tensor_valuation_ring`: field_ops(complex) → set(complex) → ring_ops(complex) |
| `TensorResidueScalarDef` | `tensor_residue_scalar`: field_ops(complex) → set(complex) → complex → set(complex) |
| `TensorResidueDef` | `tensor_residue`: field_ops(complex) → set(complex) → site_tensor(complex, num → real) → site_tensor(set(complex), num → real) |
| `IntegralRestrictionDef` | `integral_restriction`: field_ops(complex) → set(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool |
| `LocalTensorSoftDef` | `local_tensor_soft`: real → real → real → real |
| `LocalPriceDef` | `local_price`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → bool |
| `LocalSlopeDef` | `local_slope`: field_ops(complex) → set(complex) → (site_tensor(complex, num → real) → real) → (site_tensor(set(complex), num → real) → real) → bool |
| `TensorLocalCostDef` | `tensor_local_cost`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → set(num → real) → site_tensor(complex, num → real) → real |
| `TensorPriceDomainDef` | `tensor_price_domain`: set(site_tensor(complex, num → real)) |
| `TensorArchNormDef` | `tensor_arch_norm`: set(num → real) → site_tensor(complex, num → real) → (complex → complex) → real |
| `TensorLocalBoundDef` | `tensor_local_bound`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → (site_tensor(complex, num → real) → real) → bool |
| `TensorPriceBoxDef` | `tensor_price_box`: set((site_tensor(complex, num → real) → real)) |
| `TensorArchCostDef` | `tensor_arch_cost`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → real |
| `TensorSampleScoreDef` | `tensor_sample_score`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → (site_tensor(complex, num → real) → real) → set(set(complex)) → real → (set(complex) → site_tensor(complex, num → real) → real) → bool |
| `TensorSampleDef` | `tensor_sample`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → (site_tensor(complex, num → real) → real) → set(set(complex)) → real → (set(complex) → site_tensor(complex, num → real) → real) → bool |
| `TensorComparisonAtDef` | `tensor_comparison_at`: field_ops(complex) → (site_tensor(complex, num → real) → real) → bool |
| `AdelicComparisonDef` | `adelic_comparison`: (site_tensor(complex, num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `IntegralRestriction` | [A01](../../../../erh_card_graph.md#a01) Restrictions by matrices integral at a finite place are closed under composition, products and grouping. — card |
| `LocalJointMotion` | [A02](../../../../erh_card_graph.md#a02) A finite-place functional satisfying the local scalar, product, direct-sum and integral monotonicity laws is jointly convex under motion. — card |
| `ResidueSlope` | [A14](../../../../erh_card_graph.md#a14) A local price with the integral, scalar, product, origin, folding, motion and exact width-dependent direct-sum laws induces a residue-field price Jᵥ with Jᵥ(T̄) ≤ Pᵥ(T) for every integral lift of a nonzero reduction. — card |
