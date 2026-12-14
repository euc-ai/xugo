# int_sum — integer sums

`int_sum` is the fold at integer addition. Its recursion laws are
`monoidal.Clauses` read at `int_ring.MonoidalAdd`; the neutral
is the integer zero. A finite sum in the integer additive module is this sum
(`IntModuleSum`), and the cast of a finite sum of naturals is the sum of
the casts (`IntOfNatSum`). Carrying the sum into the reals is
`real_int.IntSumBridge`, with the rest of the embedding of ℤ into ℝ.

| Member | Statement |
|---|---|
| `IntSumDef` | Integer summation is `iterated_op` at integer addition |
| `IntDegreeDef` | `int_degree(f)`: the degree of an integer function, the sum of its values over its support |
| `IntDegreeAdditive` | The degree of the sum of two integer functions with finite supports is the sum of their degrees. |
| `IntSumClauses` | The empty-set and insertion clauses |
| `IntModuleSum` | A finite sum in the integer additive module is the integer sum: `module_sum(int_add, &0, s, f) = sum(s, f)` for finite s |
| `IntOfNatSum` | The cast of a finite sum of natural numbers is the integer sum of the casts |
