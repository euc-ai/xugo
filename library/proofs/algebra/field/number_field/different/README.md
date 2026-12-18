# different — codifferents and differents of number fields

The trace dual of the integer ring is a bounded invertible fractional ideal. Its inverse is the different, its quotient index is controlled by the discriminant, and the derivative formula is asserted only for an actual monogenic integer ring.

Trace pairing with the integral basis extracts coordinates in its dual basis. The resulting inclusion matrix is the trace Gram matrix. The lattice index formula gives the absolute discriminant. [Proof](discriminant.go)

## Members

| Member | Statement |
|---|---|
| `DifferentDef` | `number_different`: field_ops(A) → set(A) |
| `TraceDualInclusionAndBidual` | In a number field, trace duality reverses inclusion against a full integer lattice, and the trace dual of a full lattice's trace dual is the lattice. |
| `CodifferentStructure` | For a number field, the codifferent is a bounded invertible fractional ideal containing the ring of integers, and the different is a nonzero integral ideal. |
| `CodifferentIndexDiscriminant` | The codifferent modulo the ring of integers has order equal to the absolute field discriminant. |
| `CodifferentNorm` | The norm of the codifferent times the absolute discriminant of the number field is 1. |
| `CodifferentPrimeTorsion` | An element of the codifferent outside the ring of integers whose p-fold multiple is integral makes the prime p divide the discriminant. |
| `SquareZeroTraceDivisible` | An algebraic integer whose square lies in p𝒪 has trace divisible by p. |
| `RamifiedInverseElement` | If p lies in P² for a maximal ideal P of the integers, some element outside 𝒪 carries P into 𝒪 and has p times it in P. |
| `RamifiedDividesDiscriminant` | If p lies in P² for a maximal ideal P of the integers, p divides the discriminant. |
| `DifferentNormDiscriminant` | Twist R/D by the invertible codifferent — card |
| `MonogenicDifferent` | The monogenic integer-ring assumption and its fraction field make y a primitive field generator — card |
