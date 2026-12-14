# tensor_tag — local multiplicity certificates and marked row estimates

Cap each certificate by the requested profile and the lowered envelope plus its tag allowance. Write the cap as a maximum of affine minima and perturb to make the head and gap strict. Apply the tag comparison, then remove the perturbation on the region of bounded mass.

Follow the [proof route for U04](../../../../erh_card_graph.md#u04) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TagConvolutionDef` | `tag_convolution`: ((num → real) → real) → ((num → real) → real) → ((num → real) → real) → bool |
| `TagRulesDef` | `tag_rules`: ring_ops(A) → num → num → (A → ((num → real) → real) → bool) → (A → ((num → real) → real) → bool) → (A → num → ((num → real) → real) → bool) → bool |
| `TagCertificateDef` | `tag_certificate`: ring_ops(A) → num → num → (A → ((num → real) → real) → bool) → (A → ((num → real) → real) → bool) → A → num → ((num → real) → real) → bool |
| `VirtualProgramDef` | `virtual_program`: num → (num → ((num → real) → real)) → (num → ((num → real) → real)) → (num → ((num → real) → real) → bool) → bool |
| `TagCoeffDef` | `tag_coeff`: complex → num → complex |
| `TagSlopeDef` | `tag_slope`: field_ops(complex) → set(complex) → num → num → ((num → num) → complex) → bool |
| `TagPlaceDef` | `tag_place`: field_ops(complex) → set(complex) → num → complex → bool |
| `TagSignalsDef` | `tag_signals`: ring_ops(complex) → set(num) → set(num) → ring_ops((num → (num → num) → complex)) |
| `TagLabelDef` | `tag_label`: set(num) → (num → complex) → (num → (num → num) → complex) |
| `TagRowDef` | `tag_row`: set(num) → num → (num → (num → num) → complex) |
| `TagRowsDef` | `tag_rows`: prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → set(num) |
| `TagFormDef` | `tag_form`: (num → real) → (num → real) → real |
| `TagIncludedDef` | `tag_included`: prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → bool |
| `TagTableDef` | `tag_table`: prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → set(num) → set(num) → (num → (num → (num → num) → complex)) → (num → (num → real)) → bool |
| `TagCoefficientsDef` | `tag_coefficients`: set(num) → set(num) → (num → (num → (num → num) → complex)) → (num → ((num → num) → complex)) → num → (num → num) → (num → num) → site_tensor(complex, num) |
| `TagUnitDef` | `tag_unit`: num → real |
| `TagEnvelopeDef` | `tag_envelope`: num → (num → (num → (num → num) → complex)) → (num → ((num → real) → real)) → (num → (num → num) → complex) → (num → real) → real |
| `TagPhaseDef` | `tag_phase`: set(num) → complex → ((num → num) → complex) → (num → num) → complex |
| `TagDiagonalDef` | `tag_diagonal`: complex → num → site_tensor(complex, num → real) → (num → real) → site_tensor(complex, num → real) |
| `TagPairDef` | `tag_pair`: set(num) → set(num) → (num → (num → real)) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → bool |
| `TagSystemDef` | `tag_system`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → bool |
| `TagAtDef` | `tag_at`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → (num → (num → num) → complex) → (num → real) → bool |
| `TagMaskDef` | `tag_mask`: set(num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → (num → (num → num) → complex) → set(num) → set(num) → (num → num) → (num → (num → real)) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → ((num → real) → real) → bool |
| `TagSectorDef` | `tag_sector`: set(num) → ((num → real) → num → num → num) → set(num) → set(num) → (num → (num → (num → num) → complex)) → (num → (num → real)) → (num → ((num → num) → complex)) → num → (num → num) → site_tensor(complex, num → real) |
| `TagTapsDef` | `tag_taps`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → (num → (num → num) → complex) → ((num → real) → real) → bool |
| `TagScoresDef` | `tag_scores`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → (num → ((num → num) → complex)) → real → set(real) |
| `TagReadDef` | `tag_read`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → (num → (num → num) → complex) → ((num → real) → real) → bool |
| `TagFiniteDef` | `tag_finite`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → bool |
| `TagExtraDef` | `tag_extra`: (site_tensor(complex, num → real) → real) → ((num → real) → num → num → num) → set(num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → num → (num → (num → (num → num) → complex)) → (num → ((num → real) → real)) → (num → real) → bool |
| `TagModReadDef` | `tag_mod_read`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → num → (num → (num → num) → complex) → ((num → real) → real) → bool |
| `TagPathDef` | `tag_path`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → real → bool |
| `TagValidDef` | `tag_valid`: ring_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → num → num → (num → (num → num) → complex) → num → ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `DworkEstimate` | [U01](../../../../erh_card_graph.md#u01) The degree j coefficient of exp(u(Z − Zᵖ)) has p-adic valuation at least j(p−1)/p² for uᵖ⁻¹ = −p. — card |
| `FormalPhaseSeries` | [U31](../../../../erh_card_graph.md#u31) Formal phases on positive-degree arguments multiply under addition. Marker valuation bounds survive products, powers and extraction in the other rows. — card |
| `RowTapExchange` | [U32](../../../../erh_card_graph.md#u32) Row exchange multiplies coefficients by explicit invertible diagonal factors. Under a uniform reward bound each leg changes local price per copy by arbitrarily little in either direction and preserves geometric price. — card |
| `PairedRows` | [U03](../../../../erh_card_graph.md#u03) Two rows weighted by exp(−wuv) with strict top pieces and positive intercept sum have finite geometric pressure. Its excess over every admissible local pressure tends uniformly to zero. — card |
| `CertificateRules` | [U22](../../../../erh_card_graph.md#u22) The least certificate relation on integral signals admits the five introduction rules and induction. Extending the system and decreasing a positive tag preserve certification. — card |
| `ProgramJoin` | [U23](../../../../erh_card_graph.md#u23) Two virtual programs from a finite-pressure system admit a common extension of cost at most the sum. The second program uses fresh rows. Both reads and certificates survive. — card |
| `TagPressure` | [U02](../../../../erh_card_graph.md#u02) For finitely many simple masks with a strict certificate gap, lowering every new intercept by its tag times c(p−1) log p/p² gives a geometric upper bound for the initial local pressure up to a uniform vanishing error. — card |
| `Envelopes` | [U04](../../../../erh_card_graph.md#u04) The uncovered envelope integral bounds the excess of normalized local over geometric pressure, uniformly in the local functional. Each mask list pays its own dummy cost. — card |
