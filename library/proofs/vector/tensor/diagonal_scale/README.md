# diagonal_scale — scales and sizes for diagonal constructions

Slice consecutive fields by wiring. Induct on prefix length for folds and on address bits for selection. Combine the A80 costs. Verify the empty array, unused addresses and signed ranges separately.

Follow the [proof route for A90](../../../../erh_card_graph.md#a90) for prerequisites and sources.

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
| `DiagonalScale` | [A59](../../../../erh_card_graph.md#a59) The diagonal construction has a common scale and well-founded finite gate evaluation. For fixed inputs the gate table has a unique output trace. — card |
| `BitwiseArithmeticGates` | [A80](../../../../erh_card_graph.md#a80) Fixed-width addition, subtraction, comparison, equality, selection and conjunction each fit within 256(w+1) binary Boolean gates at width w. — card |
| `RecordArithmetic` | [A90](../../../../erh_card_graph.md#a90) Fixed-width fields, array folds, population counts and indexed record selection have explicit evaluation and gate bounds in the finite gate language. — card |
