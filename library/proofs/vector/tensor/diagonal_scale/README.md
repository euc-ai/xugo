# diagonal_scale — scales and sizes for diagonal constructions

The finite gate language of the diagonal construction and the common scale its sizes are measured in. A gate table on `m` inputs and `n` gates gives each gate two earlier indices and a Boolean operation; `diag_gates` says a trace evaluates the table, and `diag_program(m, w, n, f)` says some table of `n` gates computes the `w`-bit function `f` of an `m`-bit input. `DiagonalScale` proves that the gate graph of a table is acyclic, that each input has exactly one evaluation trace, and that every exponent `a` past `10^5000` admits the scales `diagonal_scale_at` at every large `T`: cutting `T` into blocks of size `2(a + 1)` bounds `T^a` below `2^T`. [Scale and evaluation](scale.go)

The two cards bound gate counts: `BitwiseArithmeticGates` for fixed-width addition, subtraction, comparison, equality, conjunction and selection, and `RecordArithmetic`, built on it, for field selection in a record and population counts.

## Definitions

| Member | Statement |
|---|---|
| `DiagBudgetDef` | `diag_budget`: num → num → num |
| `DiagGatesDef` | `diag_gates`: num → num → (num → num) → (num → num) → (num → bool → bool → bool) → (num → bool) → (num → bool) → bool |
| `DiagProgramDef` | `diag_program`: num → num → num → (num → num) → bool |
| `DiagonalScaleAtDef` | `diagonal_scale_at`: num → num → num → num → num → num → bool |

## Members

| Member | Statement |
|---|---|
| `DiagonalScale` | The diagonal construction has a common scale and well-founded finite gate evaluation. For fixed inputs the gate table has a unique output trace. |
| `BitwiseArithmeticGates` | Fixed-width addition, subtraction, comparison, equality, selection and conjunction each fit within 256(w+1) binary Boolean gates at width w. — card |
| `RecordArithmetic` | Fixed-width fields, array folds, population counts and indexed record selection have explicit evaluation and gate bounds in the finite gate language. — card |
