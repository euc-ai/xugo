# erh_comparison_defs — common scales, digit data, spectral tests and normalized gain

The field, prime ideal, generators and residue sections stay fixed in the upper and lower comparisons. A real coordinate x maps to x/(1+∣x∣), with the endpoints representing infinite directions. Use the same finite coordinate tests on both summands and their sum. A view records equality of labels at each site. The center distinguishes all labels. See the [comparison interfaces](../../../../erh_card_graph.md#join).

## Definitions

| Member | Statement |
|---|---|
| `PrimeBandDef` | `prime_band`: set(prod(real, real)) → bool |
| `BandPointsDef` | `band_points`: set(prod(real, real)) → set(real) |
| `BandLengthDef` | `band_length`: set(prod(real, real)) → real |
| `FundamentalBandDef` | `fundamental_band`: num → set(prod(real, real)) → bool |
| `RegularScaleDef` | `regular_scale`: num → num → real → num → num → set(prod(real, real)) → set(prod(real, real)) → set(prod(real, real)) → bool |
| `EventuallyScaleDef` | `eventually_scale`: num → num → real → (num → num → set(prod(real, real)) → set(prod(real, real)) → set(prod(real, real)) → bool) → bool |
| `DigitRingDef` | `digit_ring`: num → ring_ops(num) |
| `DigitCostDef` | `digit_cost`: field_ops(complex) → num → real |
| `IntegralWidthDef` | `integral_width`: field_ops(complex) → complex → real → bool |
| `DigitDataDef` | `digit_data`: field_ops(complex) → num → set(complex) → (num → complex) → (num → complex → num) → (num → num → complex) → real → bool |
| `BandMassDef` | `band_mass`: field_ops(complex) → permutation(complex) → set(prod(real, real)) → real → real |
| `PrimeDensityDef` | `prime_density`: field_ops(complex) → bool |
| `PrimeExcessAtDef` | `prime_excess_at`: field_ops(complex) → num → num → num → set(prod(real, real)) → set(prod(real, real)) → permutation(complex) → bool |
| `MomentumBoundDef` | `momentum_bound`: real → real |
| `MomentumOriginDef` | `momentum_origin`: ((num → real) → real) |
| `MomentumNearDef` | `momentum_near`: ((num → real) → real) → set(num → real) → real → real → real → bool |
| `MomentumDef` | `momentum`: ((num → real) → real) → bool |
| `MomentumSumDef` | `momentum_sum`: ((num → real) → real) → ((num → real) → real) → ((num → real) → real) → bool |
| `MomentumClosedDef` | `momentum_closed`: set((num → real) → real) → bool |
| `TagLinearDef` | `tag_linear`: field_ops(num → real) → ring_ops(num → real) → ((num → real) → num → real) → ((num → real) → num → real) → bool |
| `TagSplitDef` | `tag_split`: field_ops(num → real) → ring_ops(num → real) → ((num → real) → num → real) → (num → (num → real) → set((num → real) → real)) → (num → real) → real → ((num → real) → num → real) → ((num → real) → num → real) → bool |
| `TagFactorDef` | `tag_factor`: (num → (num → real) → set((num → real) → real)) → (num → real) → (num → real) → num → ((num → real) → real) → bool |
| `VirtualSpectralAlgebraDef` | `virtual_spectral_algebra`: num → field_ops(num → real) → ring_ops(num → real) → ((num → real) → num → real) → (num → (num → real) → set((num → real) → real)) → bool |
| `TestMapDef` | `test_map`: set(num) → field_ops(num → real) → ring_ops(num → real) → ((num → real) → num → real) → ((num → num → real) → num → real) → bool |
| `TagTestDef` | `tag_test`: field_ops(complex) → num → num → set(prod(real, real)) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → set(prod(real, real))) → field_ops(num → real) → ring_ops(num → real) → ((num → real) → num → real) → (num → (num → real) → set((num → real) → real)) → (complex → num → real) → ((num → num → real) → num → real) → real → bool |
| `LowChargeDef` | `low_charge`: num → set(num) → (num → real) → (num → set(num → real)) → real |
| `LowOkDef` | `low_ok`: field_ops(complex) → num → num → num → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → bool |
| `AdmissibleDef` | `admissible`: field_ops(complex) → num → num → num → set(prod(real, real)) → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → (num → num → complex) → bool |
| `GeomPricePairDef` | `geom_price_pair`: field_ops(complex) → num → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → bool |
| `OutputLabelsDef` | `output_labels`: set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → num → (num → num → complex) → (complex → num) → ((num → real) → num → num → num) → bool |
| `ExcessPerLaneDef` | `excess_per_lane`: field_ops(complex) → num → num → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → set(num) → ((num → real) → num → num → num) → ((num → real) → num → num → num) → set(num) → (num → real) → (num → set(num → real)) → real |
| `AdmissibleGainDef` | `admissible_gain`: field_ops(complex) → num → (num → complex → num) → num → num → set(prod(real, real)) → num → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → real → bool |
