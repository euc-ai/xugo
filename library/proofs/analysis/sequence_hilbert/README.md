# sequence_hilbert — enumeration-independent weighted square-summable sequences

A sequence is a function on a fixed index type, zero outside a specified index set. Weighted square summability bounds all finite subsums of the nonnegative squared modulus. Strict positivity of the weight on the index set is a hypothesis of the Hilbert-space instance, including at arbitrarily small weights.

Complex sums over arbitrary index sets are read from `complex/unordered_sum`: no enumeration enters the definition. The inner product is the weighted polarized unordered sum, the squared norm is the supremum of its finite weighted squared-modulus subsums, and finite-support truncations are dense. The empty index set is the zero Hilbert space.

## Members

| Member | Statement or role |
|---|---|
| `WeightedSquareSummableDef` | Definition of `weighted_square_summable` |
| `SequenceModuleDef` | Definition of `weighted_sequence_module` |
| `SequenceInnerDef` | Definition of `weighted_sequence_inner` |
| `SequenceTruncateDef` | Definition of `sequence_truncate` |
| `WeightedHilbert` | Strictly positive weights give a Hilbert space of normalized square-summable sequences — card |
| `InnerProductSum` | The weighted polarized finite-subset sums converge to the inner product — card |
| `NormSquaredFiniteSup` | The squared norm is the supremum of the finite weighted squared-modulus sums — card |
| `FiniteSupportDense` | Finite-support truncations approximate every weighted square-summable sequence — card |
