# field_norm — determinants of multiplication in finite field extensions

The norm is the determinant of multiplication on the finite vector space of a field extension. Its basis formula, multiplicativity, scalar law and vanishing criterion use the general determinant interface; positive extension degree is explicit.

## Members

| Member | Statement |
|---|---|
| `FieldNormDef` | `field_norm`: ring_ops(A) → set(A) → A → A |
| `regularModuleRecords` | The regular module of L has L's carrier and multiplication, the restricted field keeps L's operations, and at L's whole carrier the extension is the regular module: finite when finite-dimensional, of degree its dimension |
| `FieldNormFromBasis` | The norm is the determinant of multiplication by a in any indexed finite basis and lies in K |
| `FieldNormMultiplicative` | The norm of a finite extension is multiplicative, and the norm of one is one |
| `FieldNormScalar` | The norm of a base scalar a is a to the power of the extension degree |
| `FieldNormZeroIffZero` | The norm of a member of L is zero exactly when the member is zero |
