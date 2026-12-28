# tensor_local_price — local tensor prices and changes of labels

A local price at a finite place of a number field is a functional on the nonzero tensors over the complex numbers placed at sites of the plane that vanishes at the unit, moves by t times the logarithmic absolute value under scaling by an element of the field, adds on products, does not increase under restrictions by matrices integral at the place, and at a direct sum is the soft maximum at the mean width of the sites (`local_price`). The chapter defines it with the integral restrictions, the residue tensors and the samples it is read with, and proves that integral restrictions compose and multiply (`IntegralRestriction`) and that the soft maximum at a width w ≥ 0 exceeds the maximum by at most w log 2 (`LocalTensorSoftUpper`). What a local price satisfies as a tensor functional of the field — joint convexity under motion and the price it induces over the residue field — is stated in `tensor_functional`, which reads this chapter.

## Definitions

| Member | Statement |
|---|---|
| `ModularIndicesDef` | `modular_indices`: set(B) → site_tensor(complex, B) → set(B → num → num) |
| `ModularIndexMembership` | A word on the sites is an index of a site tensor X on S exactly when it takes a label of X at every site. |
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
| `IntegralRestriction` | Restrictions by matrices integral at a finite place are closed under composition and products. |
| `LocalTensorSoftUpper` | At a width w ≥ 0 the soft maximum of x and y is at most their maximum plus w log 2. |
