# digit_defs — tagged and observable signals of a digit

A digit has two outputs. The integral signal undergoes the height and multiplicity tests. The observable signal enters the joint read across all lanes. Measure the cost of removing a correction over the same augmented labels. The position determines the precision before the read scale is chosen. See the [assembly argument](../../../../erh_card_graph.md#digits).

## Definitions

| Member | Statement |
|---|---|
| `ApertureProfileDef` | `aperture_profile`: ((num → real) → real) → bool |
| `ApertureMassDef` | `aperture_mass`: real |
| `DigitPrecisionDef` | `digit_precision`: num → num → num → real |
| `DigitTagDef` | `digit_tag`: field_ops(complex) → num → num → set(prod(real, real)) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → set(prod(real, real))) → (num → complex) → bool |
| `DigitSaturationDef` | `digit_saturation`: num → num → (site_tensor(num, num → real) → real) → set(num) → ((num → real) → num → num → num) → (num → complex → num) → (num → num → complex) → ((num → real) → real) → num → real → real → bool |
| `FullDigitDef` | `full_digit`: field_ops(complex) → num → (num → complex) → (num → complex → num) → num → num → set(prod(real, real)) → num → ((num → real) → real) → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → ((num → real) → num → num → num) → (num → num → complex) → (num → num → complex) → bool |
