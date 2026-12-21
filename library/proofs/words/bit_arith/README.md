# bit_arith — the boolean algebra against arithmetic

Where the two languages of a word meet on one value: a sum decomposed
as meet plus join (`AddAndOr`), the join as meet plus difference
(`OrAndXor`), the carry named (`AddAndXor`), disjoint sums needing no
reduction (`AddIsOr`/`AddIsXor` and the iff), the order laws of the
lattice (`AndLessEq`/`OrLessEq` and their sharp forms), the all-ones
mask's VALUE, the complement as arithmetic (`ValNot`, `NegOneIsNotZero`,
the complement-in-the-ring laws), and disjunction as the sum of
conjunction and difference (`OrXorGen`).

Place by place, the column laws of binary arithmetic: bit k of u + v is
the parity of the two bits and the carry into place k, and the carry out
is their majority (`FullAdder`); comparing the low k + 1 bits of two
numbers steps from bit k and the low k bits (`BitComparator`); and bit k
of the w-bit difference is the parity of the two bits and the borrow
(`DifferenceBit`).

Reads bits through `words/word_bits` and states values over
`words/machine_word`'s substrate.
