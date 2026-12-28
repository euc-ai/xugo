# word_bits — the reading face of the term-level word

Position `i` of a value `x` is `word_bit(i, x) ⇔ nat_odd(div(x, 2^i))`.
It is a fact about the number alone; a width enters when a statement
bounds the value or truncates the positions it reads.

The chapter develops the digit table (`bit_value` and its parity
reading), the bit tables of zero, one and powers of two (`BitPowTwo`),
bits of a remainder or quotient, the top-bit threshold, vanishing of
low and high windows, and bounded and unbounded bit extensionality.
`BitsEqAll` turns agreement at every position into equality of values.
The exponent bounds come from `nat_order.LessThanPowTwoSelf` and
`nat_order.PowTwoMonotone`.

The common finite-window construction is `word_of_bits`. Its range
law `WordOfBitsBound` and reading law `BitOfBitSet` are proved here.
The unary and binary bitwise windows are this construction at the
position predicates selected by their boolean operations
(`BitwiseUnaryAsBits`, `BitwiseBinaryAsBits`). Their range and
projection laws then follow from the common construction.

The operator interfaces are `BitOfAnd`, `BitOfOr` and `BitOfXor`,
which read the width-free binary operations, and `BitNot`, which reads
the complement inside its explicit width. Consumers of these operators
can work with their bit tables directly.

Bits of a residue or a quotient by a power of two read off the bits of
the number: below w the bits of rem(x, 2^w) are those of x
(`LowWordBit`), bit j of div(x, 2^w) is bit w + j of x (`HighWordBit`),
the low k + 1 bits of x are its low k bits plus bit k at weight 2^k
(`LowBitsSplit`), and for x below 2^m the bits of x + 2^m·z are the m bits
of x followed by the bits of z (`ConcatenationBit`).

The constants are minted in `words/machine_word`. The equational algebra
lives in `words/bitwise_algebra`, the arithmetic interpretation in
`words/bit_arith`, the finite-set and weighted-sum interpretation in
`words/bit_set`, and the signed interpretation in `words/signed_word`.
