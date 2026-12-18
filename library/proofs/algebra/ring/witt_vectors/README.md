# witt_vectors — the ring of Witt vectors of a commutative ring at a prime

A Witt vector over a commutative ring R at a prime p is a sequence of elements of R. Its n-th ghost component is the sum of p^i x(i)^(p^(n−i)) over i ≤ n (`witt_ghost`). The operations are those for which every ghost component is a ring homomorphism, and they are given by polynomials with integer coefficients in the coordinates. The chapter builds them over the integer polynomial ring in the coordinates of two generic vectors (`witt_polynomials`, with the variable (j, i) for coordinate i of vector j) and specializes along the integer map of R, so nothing is assumed of R beyond commutativity: it may have p-torsion and nilpotent elements.

The integrality of the polynomials is `WittGhostLift`: a sequence of integer polynomials is a ghost sequence as soon as each term is congruent, modulo the matching power of p, to the previous one with every variable raised to its p-th power, and `witt_lift` names the sequence of coordinates. `WittGhostCongruent` is the congruence that carries the recursion and `WittGhostInjective` the uniqueness on which every identity is proved. `witt_operation` evaluates a lifted sequence at the coordinates of two vectors, and `witt_ring` assembles the sum, negative, product and difference with zero (0, 0, …) and one (1, 0, …).

`WittRingCommutative`, `WittGhostHomomorphism` and `WittFunctorial` are the ring, its ghost maps and its functoriality. `WittTruncation` gives the rings of vectors of finite length and their compatibility. `WittShift`, `WittFrobenius` and `WittTeichmuller` state the shift, the Frobenius and the multiplicative representatives, and `WittCoordinateExpansion` writes a vector through its coordinates.

In characteristic p the Frobenius is the p-th power on coordinates and p is the shift after it (`WittFrobeniusCharacteristic`), so the digit b of an expansion in powers of p contributes the Witt coordinate b^(p^i) at index i (`WittDigitCoordinate`): digits and Witt coordinates are different sequences. Over a perfect ring (`ring_perfect`) the multiples of p^L are the vectors whose first L coordinates vanish and p is injective (`WittPerfectPowers`), and over a perfect domain the Witt vectors form a domain (`WittPerfectDomain`).

## Definitions

| Member | Statement |
|---|---|
| `WittGhostDef` | `witt_ghost`: ring_ops(A) → num → num → (num → A) → A |
| `WittPolynomialsDef` | `witt_polynomials`: ring_ops((prod(num, num) → num) → int) |
| `WittGenericDef` | `witt_generic`: num → num → num → (prod(num, num) → num) → int |
| `WittLiftDef` | `witt_lift`: num → (num → (prod(num, num) → num) → int) → (num → (prod(num, num) → num) → int) |
| `WittOperationDef` | `witt_operation`: ring_ops(A) → num → (num → (prod(num, num) → num) → int) → (num → A) → (num → A) → (num → A) |
| `WittRingDef` | `witt_ring`: ring_ops(A) → num → ring_ops(num → A) |
| `WittTruncateDef` | `witt_truncate`: ring_ops(A) → num → (num → A) → (num → A) |
| `WittTruncatedRingDef` | `witt_truncated_ring`: ring_ops(A) → num → num → ring_ops(num → A) |
| `WittShiftDef` | `witt_shift`: ring_ops(A) → (num → A) → (num → A) |
| `WittFrobeniusDef` | `witt_frobenius`: ring_ops(A) → num → (num → A) → (num → A) |
| `WittTeichmullerDef` | `witt_teichmuller`: ring_ops(A) → A → (num → A) |
| `RingPerfectDef` | `ring_perfect`: ring_ops(A) → num → bool |

## Members

| Member | Statement |
|---|---|
| `WittGhostCongruent` | Two sequences of a commutative ring whose first n+1 coordinates agree modulo p have n-th ghost components that agree modulo p^(n+1). Only the coordinates of index at most n are read. — card |
| `WittGhostInjective` | Over a commutative ring on which multiplication by p is injective, a sequence is determined by its ghost components. — card |
| `WittGhostLift` | A sequence a of integer polynomials in which a(n+1) is congruent modulo p^(n+1) to a(n) with every variable raised to its p-th power is the ghost sequence of a sequence of integer polynomials, and witt_lift names it. Its n-th term involves only the variables that a(0), …, a(n) involve. — card |
| `WittRingCommutative` | The Witt vectors of a commutative ring at a prime form a commutative ring: all sequences in the ring, with zero (0, 0, …), one (1, 0, …) and the operations the universal polynomials give. — card |
| `WittGhostHomomorphism` | Every ghost component is a ring homomorphism from the Witt vectors to the ring. — card |
| `WittFunctorial` | A ring homomorphism applied to every coordinate is a ring homomorphism of Witt vectors, and it commutes with the ghost components. — card |
| `WittTruncation` | The vectors of length L form a commutative ring under the truncated operations. Cutting a vector after its first L coordinates is a surjective ring homomorphism onto it, from the whole ring and from length L+1. Coordinate n of a sum or a product therefore reads only coordinates 0, …, n. Length zero is the zero ring. — card |
| `WittShift` | The shift (x₀, x₁, …) ↦ (0, x₀, x₁, …) is additive, and the ghost component of index n+1 of a shifted vector is p times the n-th ghost component of the vector. — card |
| `WittFrobenius` | The Frobenius of the Witt vectors is the ring endomorphism whose n-th ghost component is the ghost component of index n+1. Applied after the shift it is multiplication by p. — card |
| `WittFrobeniusCharacteristic` | Over a ring of characteristic p the Frobenius raises every coordinate to its p-th power, and multiplication by p raises every coordinate to its p-th power and shifts. — card |
| `WittTeichmuller` | The Teichmüller representative [a] = (a, 0, 0, …) is multiplicative, multiplies coordinate i of a vector by a^(p^i), and has n-th ghost component a^(p^n). — card |
| `WittCoordinateExpansion` | A vector cut after L coordinates is the Witt sum of the vectors that carry one of its first L coordinates in place and zero elsewhere. — card |
| `WittDigitCoordinate` | In characteristic p the product of p^i and the Teichmüller representative of b is the vector with the single coordinate b^(p^i) at index i. So the digit b of an expansion in powers of p and the Witt coordinate it contributes differ by the p^i-th power. — card |
| `WittPerfectPowers` | Over a perfect ring of characteristic p a Witt vector is divisible by p^L exactly when its first L coordinates vanish, so the vectors of length L are the quotient by p^L. Multiplication by p is injective. — card |
| `WittPerfectDomain` | The Witt vectors of a perfect integral domain of characteristic p form an integral domain. — card |
