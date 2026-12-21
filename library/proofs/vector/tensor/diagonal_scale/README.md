# diagonal_scale — scales and sizes for diagonal constructions

The finite gate language of the diagonal construction and the common scale its sizes are measured in. A gate table on `m` inputs and `n` gates gives each gate two earlier indices and a Boolean operation; `diag_gates` says a trace evaluates the table, and `diag_program(m, w, n, f)` says some table of `n` gates computes the `w`-bit function `f` of an `m`-bit input. `DiagonalScale` proves that the gate graph of a table is acyclic, that each input has exactly one evaluation trace, and that every exponent `a` past `10^5000` admits the scales `diagonal_scale_at` at every large `T`: cutting `T` into blocks of size `2(a + 1)` bounds `T^a` below `2^T`. [Scale and evaluation](scale.go)

Fixed-width arithmetic fits in the gate language at 256(w + 1) gates for width w. `BitwiseArithmeticGates` proves it for addition, subtraction, comparison, equality and conjunction of the two w-bit words of an input, and for selection between them by one more input bit. The card `RecordArithmetic`, built on it, bounds field selection in a record and population counts.

Every one of these programs is a ripple program. `RippleProgram` runs a one-bit state machine along the two words, from the low bits up: the state enters column j, which reads bit j of the low word and bit j of the high word, and the program outputs either the column values or the final state. Column j holds 256 gates, of which only gates 0–10 do work: gate 0 copies the incoming state, gates 1–5 compute the next state and gates 6–10 the column's output, each a three-input function evaluated as a multiplexer on the state. The rest of the column is false gates, so that the w + 1 columns fill the budget of 256(w + 1) gates. The values of every gate are written down in closed form and checked gate by gate, and `DiagProgramOfValues` turns them into a program. The six instances choose the state machine: the carry for `AdditionProgram`; the borrow for `BorrowProgram`, whose columns give `SubtractionProgram` and whose final state gives `ComparisonProgram`; agreement of the bits seen so far for `EqualityProgram`; no state for `AndProgram`; and the selector bit for `SelectionProgram`. The word lemmas of the words chapters (`bit_arith.FullAdder`, `bit_arith.BitComparator`, `bit_arith.DifferenceBit`, `bit_set.WordByBits` and the rest) read each instance's outputs as the word it computes, and `DiagProgramAgrees` moves the program to that function. [Arithmetic gates](arithmetic_gates.go)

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
| `DiagProgramOfValues` | A gate table and an assignment satisfying every gate equation and reading f off the outputs give a program for f. |
| `DiagProgramAgrees` | A program for f is a program for every function that agrees with f below 2^m. |
| `RippleProgram` | A one-bit state machine run along the two w-bit words of an input has a diagonal program of 256(w + 1) gates, for the column outputs or for the final state. |
| `BorrowProgram` | The ripple program carrying the borrow has diagonal programs of 256(w + 1) gates for its columns, the difference bits, and for its final state, the borrow of all w bits. |
| `AdditionProgram` | Addition of w-bit words has a diagonal program of 256(w + 1) gates. |
| `SubtractionProgram` | Subtraction of w-bit words has a diagonal program of 256(w + 1) gates. |
| `ComparisonProgram` | Comparison of w-bit words has a diagonal program of 256(w + 1) gates. |
| `EqualityProgram` | Equality of w-bit words has a diagonal program of 256(w + 1) gates. |
| `AndProgram` | Bitwise and of w-bit words has a diagonal program of 256(w + 1) gates. |
| `SelectionProgram` | Selecting one of two w-bit words by a bit has a diagonal program of 256(w + 1) gates. |
| `BitwiseArithmeticGates` | Fixed-width addition, subtraction, comparison, equality, selection and conjunction each fit within 256(w+1) binary Boolean gates at width w. |
| `RecordArithmetic` | Fixed-width fields, array folds, population counts and indexed record selection have explicit evaluation and gate bounds in the finite gate language. — card |
