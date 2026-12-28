# gate_program — programs of two-input Boolean gates on the bits of a word

The finite gate language of the diagonal construction. A gate table on `m` inputs and `n` gates gives each gate two earlier indices and a Boolean operation; `diag_gates` says a trace evaluates the table, and `diag_program(m, w, n, f)` says some table of `n` gates computes the `w`-bit function `f` of an `m`-bit input. `DiagGatesUniqueTrace` proves that each input has exactly one evaluation trace: the gate equations are a recursion on the index, and recursion on the naturals gives its one solution. [Evaluation](evaluation.go)

Fixed-width arithmetic fits in the gate language at 256(w + 1) gates for width w. `BitwiseArithmeticGates` proves it for addition, subtraction, comparison, equality and conjunction of the two w-bit words of an input, and for selection between them by one more input bit. `RecordArithmetic` bounds field selection in a record and population counts: selecting one of 2^b fields of width w takes (2^b − 1)·256(w + 1) gates, a tree of selections (`FieldSelectionProgram`), and counting the set bits among the first m bits of an input takes m·256(w + 1) gates, one increment per bit (`PrefixCountProgram`). [Record arithmetic](record_arithmetic.go)

The programs of `BitwiseArithmeticGates`, and `IncrementProgram`, are ripple programs. `RippleProgram` runs a one-bit state machine along the two words, from the low bits up: the state enters column j, which reads bit j of the low word and bit j of the high word, and the program outputs either the column values or the final state. Column j holds 256 gates, of which only gates 0–10 do work: gate 0 copies the incoming state, gates 1–5 compute the next state and gates 6–10 the column's output, each a three-input function evaluated as a multiplexer on the state. The rest of the column is false gates, so that the w + 1 columns fill the budget of 256(w + 1) gates. The values of every gate are written down in closed form and checked gate by gate, and `DiagProgramOfValues` turns them into a program. The seven instances choose the state machine: the carry for `AdditionProgram`, and for `IncrementProgram`, where it enters as one more input bit; the borrow for `BorrowProgram`, whose columns give `SubtractionProgram` and whose final state gives `ComparisonProgram`; agreement of the bits seen so far for `EqualityProgram`; no state for `AndProgram`; and the selector bit for `SelectionProgram`. The word lemmas of the words chapters (`bit_arith.FullAdder`, `bit_arith.BitComparator`, `bit_arith.DifferenceBit`, `bit_set.WordByBits` and the rest) read each instance's outputs as the word it computes, and `DiagProgramAgrees` moves the program to that function. [Arithmetic gates](arithmetic_gates.go)

The selection tree and the counts are not ripple programs: they are built from other programs. A table of no gates computes every function that reads its outputs off input wires (`WiringProgram`); two programs run one after the other are one program of the two gate counts together (`ProgramComposition`), so a program reads its inputs through any wiring at no cost (`RewiredProgram`); and choosing by an input bit between the values of two programs costs one selection more (`ConditionalProgram`). A table of false gates reads input wires onto some outputs and zero onto the rest (`MaskedWiringProgram`), so a field of the input and the word 0 have programs of any positive number of gates (`FieldProgram`, `ZeroProgram`), and any program can be padded to more gates (`GatePadding`). A program run on the outputs of another (`SequentialProgram`), and a program reading two values stacked, each computed by a program on the same input (`BinaryProgram`, `WordPairProgram`), cost the gate counts together. [Program algebra](program_algebra.go)

The programs read words through a few lemmas on bits: the bits of a word from an offset on are its field there (`WordOfBitsField`), a field of a field is a field (`NestedField`), and a word stacked above another is a word of the two widths together, read back by division and remainder (`StackedWordBound`, `StackedWordParts`). [Word fields](word_fields.go)

A test is a program of one output bit whose value is the truth of a condition, `bit_value`. Tests close under conjunction, negation and a conjunction over a bound (`AndTest`, `NotTest`, `ForallTest`) at the gates of a one-bit operation each, and the order and the equality of two words, their sum, a shift, a choice by a test and a constant multiple each cost one operation on words of their width more than the programs that compute their arguments. [Word programs](word_programs.go)

The same algebra is priced at two rates. A program of a·T + b·t gates is priced at a wide units, operations on wide words each within T gates, and b narrow units, operations on narrow words or single bits each within t gates; a unit that holds an operation on words of D bits holds its 256(D + 1) gates and the 514 of the test of truth. Every step charges one unit of the rate its operation runs at, so the price of a composite program is read off its shape. [Programs at two rates](rated_programs.go)

## Definitions

| Member | Statement |
|---|---|
| `DiagGatesDef` | `diag_gates`: num → num → (num → num) → (num → num) → (num → bool → bool → bool) → (num → bool) → (num → bool) → bool |
| `DiagProgramDef` | `diag_program`: num → num → num → (num → num) → bool |

## Members

### Evaluation ([evaluation.go](evaluation.go))

| Member | Statement |
|---|---|
| `DiagGatesUniqueTrace` | For fixed inputs a gate table whose gates read earlier wires has a unique output trace. |

### Arithmetic gates ([arithmetic_gates.go](arithmetic_gates.go))

| Member | Statement |
|---|---|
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
| `IncrementProgram` | Adding an input bit to a w-bit word has a diagonal program of 256(w + 1) gates. |

### Program algebra ([program_algebra.go](program_algebra.go))

| Member | Statement |
|---|---|
| `WiredWordBit` | Bit j of the n-bit word read off x through a wiring ψ is bit ψ(j) of x, for j below n. |
| `WiringProgram` | A table of no gates computes every function that reads its w output bits off input wires. |
| `MaskedWiringProgram` | A table of n > 0 false gates computes every function whose output bits read input wires at the positions of a set S and are 0 elsewhere. |
| `FieldProgram` | A field of k bits of the input, read as a word of w ≥ k bits, has a program of any positive number of gates. |
| `ZeroProgram` | The word 0, at any width, has a program of any positive number of gates. |
| `ProgramComposition` | Two programs run one after the other are one program of the two gate counts together, the second reading the bits of the input followed by the outputs of the first. |
| `RewiredProgram` | A program reads its inputs through any wiring into its input bits at no cost. |
| `SequentialProgram` | A program of k outputs followed by a program on k inputs is a program of the two gate counts together for the composite function. |
| `DiagProgramBound` | The value of a program on an input of its width is a word of its output width. |
| `BinaryProgram` | A program on the bits of two values stacked, each computed by a program on the same input, gives a program of the three gate counts together for its value on the stacked pair. |
| `WordPairProgram` | A program of two stacked words of D bits, run on two words that programs compute on the same input, gives a program of the three gate counts together for its value at the pair. |
| `ConditionalProgram` | Choosing by an input bit between the values of two programs on the same input has a program of their gate counts and one selection more. |
| `InputBitProgram` | A single input bit, as a w-bit word, has a diagonal program of any positive number of gates. |
| `GatePadding` | A program of n gates is a program of any larger number of gates. |

### Record arithmetic ([record_arithmetic.go](record_arithmetic.go))

| Member | Statement |
|---|---|
| `PrefixCountProgram` | Counting the set bits among the first k bits of an m-bit input, 0 < k ≤ m, has a diagonal program of k·256(w + 1) gates at any width w with m < 2^w. |
| `FieldSelectionProgram` | Choosing, by b address bits, one of the 2^b fields of w bits that follow them, the base-2^w digit of the rest of the input that the address names, has a diagonal program of (2^b − 1)·256(w + 1) gates. |
| `RecordArithmetic` | Selecting the field addressed by b address bits among 2^b fields of width w takes (2^b − 1)·256(w + 1) gates, and counting the set bits among the first m bits of an input, 0 < m < 2^w, takes m·256(w + 1) gates, in the finite gate language. |

### Word fields ([word_fields.go](word_fields.go))

| Member | Statement |
|---|---|
| `WordOfBitsField` | The word of the p bits of y from bit m on is the field of y at m. |
| `WordOfLowBits` | The word of the first p bits of y is y modulo 2^p. |
| `StackedWordBound` | A word of p bits with a word of q bits stacked above it is a word of p + q bits. |
| `StackedWordParts` | A word of m bits with another stacked above it divides by 2^m into the upper word, with the lower one as remainder. |
| `NestedField` | A field of a field is a field: the l₂ bits at offset o₂ of the l₁-bit field at offset o₁ are the l₂ bits at offset o₁ + o₂, when o₂ + l₂ ≤ l₁. |

### Word programs ([word_programs.go](word_programs.go))

| Member | Statement |
|---|---|
| `BitOfBitValue` | The word of a truth value has bit k exactly when k is 0 and the value is true. |
| `BitValueAnd` | The conjunction of the words of two truth values is the word of their conjunction. |
| `WordTestNarrow` | A program whose value on D bits is the word of a truth value gives a test of that truth value at one gate more. |
| `FalseTest` | Falsity has a test of any positive number of gates. |
| `AndTest` | Two tests on the same input give a test of both conditions at 512 gates more. |
| `NotTest` | A test gives a test of the opposite condition at 513 gates more. |
| `ForallTest` | K tests of c gates each give a test of all K conditions in K·(c + 512) + 514 gates. |
| `LessTest` | Two words of D bits computed by programs on the same input give a test of their order at one comparison and one gate more. |
| `EqualTest` | Two words of D bits computed by programs on the same input give a test of their equality at one equality and one gate more. |
| `SumProgram` | Two words of D bits computed by programs on the same input, whose sum stays below 2^D, give a program of their sum at one addition more. |
| `ShiftProgram` | A word of D bits computed by a program, scaled by a power of two without leaving D bits, has a program of two gates more. |
| `SelectProgram` | A test and two words of D bits computed by programs on the same input give a program choosing the first word where the condition holds and the second elsewhere, at one gate and one selection more. |
| `ConstantMultipleProgram` | A program's value times a constant below 2^t has a diagonal program of t·(n + 256(D + 1) + 2) + 1 gates, while the product stays below 2^D: the doubling expansion of the constant. |

### Programs at two rates ([rated_programs.go](rated_programs.go))

| Member | Statement |
|---|---|
| `RatedAndTest` | The conjunction of two tests costs one narrow unit more. |
| `RatedNotTest` | The negation of a test costs one narrow unit more. |
| `RatedImpliesTest` | An implication between two tests costs three narrow units more. |
| `RatedOrTest` | A disjunction of two tests costs four narrow units more. |
| `RatedForallTest` | K tests give the test of all K conditions at one narrow unit for each and one more. |
| `RatedExistsTest` | K tests give the test that one of the K conditions holds at two narrow units for each and two more. |
| `TestAgrees` | A test of a condition is a test of any condition equivalent to it on the inputs. |
| `RatedEqualTestWide` | The equality of two words of D bits, charged one wide unit. |
| `RatedEqualTestNarrow` | The equality of two words of D bits, charged one narrow unit. |
| `RatedLessTestWide` | The order of two words of D bits, charged one wide unit. |
| `RatedLessTestNarrow` | The order of two words of D bits, charged one narrow unit. |
| `RatedLessEqTestWide` | The order U(x) ≤ V(x) of two words of D bits, charged one wide unit and one narrow unit. |
| `RatedLessEqTestNarrow` | The order U(x) ≤ V(x) of two words of D bits, charged two narrow units. |
| `RatedSumProgram` | The sum of two words of D bits that stays below 2^D, charged one narrow unit. |
| `RatedSelectProgram` | The word a test selects between two words of D bits, charged one narrow unit. |
| `RatedShiftProgram` | A word of D bits shifted up by j places, while it stays below 2^D, charged one narrow unit. |
| `RatedConstantMultiple` | A multiple of a word by a constant of k bits, while it stays below 2^D, charged k copies of the word, a narrow unit for each bit and one more. |
| `RatedConstant` | A constant word of D bits costs two narrow units. |
| `RatedSumBelow` | The sum of K words of D bits that stays below 2^D, charged the K words, a narrow unit for each addition and two more. |
