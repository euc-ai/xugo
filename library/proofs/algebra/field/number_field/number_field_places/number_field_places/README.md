# number_field_places — number fields inside the complex numbers, embeddings and prime ideals

A number field here is a subfield K of ℂ with the inherited operations, a host (`nf_host`). Its elements are algebraic numbers (`algebraic_numbers`, the complex numbers algebraic over ℚ, a countable set). The chapter mints the vocabulary of the number fields in ℂ: the degree, the ring of integers and its ideals, the sets that generate a principal ideal of the integers (`nf_principal_in`, which for an ideal of a subfield says that it becomes principal in the field), the embeddings, the primes with their orders, ramification indices, residue degrees and weights, and for an extension the relative indices, the decomposition and inertia groups and the Frobenius elements. It proves what one number field holds, reading the ring of integers, the integral basis and the ideal norm from `ring_of_integers`, `ideal_norm` and `number_ideals`, and the signed exponent calculus of fractional ideals from `ideal_factorization`. Two chapters build on it: `relative_primes` carries the primes into an extension and proves the product formula, and `galois_primes` gives the Galois action on the primes and the Frobenius weights.

The chapter's main theorem, `Places`, is the conjunction of four theorems, each its own member. `EmbeddingCount`: a host of degree d has d complex embeddings, the extensions of the inclusion of its rational image to ℂ. `PrimeDegreeSum`: above a rational prime p, Σ e·f = d, by comparing the norm p^d of the principal ideal (p) with the norm of its factorization into the primes above p. `CoordinateBox`: in an integral basis, the trace-dual basis writes each coordinate as a trace, the trace is the sum of the embedded values, and the triangle inequality bounds coordinates by embeddings and back with one constant; the coordinates then inject the embedding box into a finite integer box. `FinitePlaceData`: a nonzero prime lies above one rational prime p, has positive e and f and norm p^f, and its order is a discrete valuation, read off the exponent vectors of principal fractional ideals.

Beneath these the chapter proves what they rest on: the host's operations and integers, the embeddings and the trace, coordinates in an integral basis, residue fields and the factorization of (p), the multiplicativity of the ideal norm, and that the integers are a Dedekind subring of the host, where the signed exponent calculus of `ideal_factorization` gives the exponents of every principal fractional ideal. It also proves how a nonzero prime behaves: its powers and principal ideals are read off orders.

The coordinate expansion recovers an algebraic integer from its integer coordinates in the chosen basis. Labelling each coordinate by an injective natural-number code preserves this recovery and the cardinality of every finite subset.

## Definitions

| Member | Statement |
|---|---|
| `NfHostDef` | `nf_host`: field_ops(complex) → bool |
| `AlgebraicNumbersDef` | `algebraic_numbers`: set(complex) |
| `NfDegreeDef` | `nf_degree`: field_ops(A) → num |
| `NfIntegersDef` | `nf_integers`: field_ops(A) → ring_ops(A) |
| `NfIdealsDef` | `nf_ideals`: field_ops(A) → num → set(set(A)) |
| `NfPrincipalInDef` | `nf_principal_in`: field_ops(A) → set(A) → bool |
| `NfEmbeddingsDef` | `nf_embeddings`: field_ops(A) → set(A → complex) |
| `NfGaloisDef` | `nf_galois`: field_ops(complex) → bool |
| `NfGroupDef` | `nf_group`: field_ops(complex) → group_ops(permutation(complex)) |
| `NfExtensionDef` | `nf_extension`: field_ops(complex) → field_ops(complex) → bool |
| `NfRelativeGroupDef` | `nf_relative_group`: field_ops(complex) → field_ops(complex) → group_ops(permutation(complex)) |
| `NfRestrictionFibreDef` | `nf_restriction_fibre`: field_ops(complex) → field_ops(complex) → permutation(complex) → set(permutation(complex)) |
| `NfGaloisTowerDef` | `nf_galois_tower`: field_ops(complex) → field_ops(complex) → bool |
| `NfCyclicDef` | `nf_cyclic`: field_ops(complex) → field_ops(complex) → bool |
| `NfPrimeDef` | `nf_prime`: field_ops(complex) → set(complex) → bool |
| `NfAboveDef` | `nf_above`: field_ops(complex) → num → set(set(complex)) |
| `NfBelowDef` | `nf_below`: field_ops(complex) → set(complex) → num |
| `NfOrderDef` | `nf_order`: field_ops(complex) → set(complex) → complex → int |
| `NfSupportDef` | `nf_support`: field_ops(complex) → complex → set(set(complex)) |
| `NfEDef` | `nf_e`: field_ops(complex) → set(complex) → num |
| `NfFDef` | `nf_f`: field_ops(complex) → set(complex) → num |
| `NfWeightDef` | `nf_weight`: field_ops(complex) → set(complex) → real |
| `NfLogAbsDef` | `nf_log_abs`: field_ops(complex) → set(complex) → complex → real |
| `NfUnramifiedDef` | `nf_unramified`: field_ops(complex) → num → bool |
| `NfSplitDef` | `nf_split`: field_ops(complex) → num → bool |
| `NfFibreDef` | `nf_fibre`: field_ops(complex) → field_ops(complex) → set(complex) → set(set(complex)) |
| `NfRelEDef` | `nf_rel_e`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num |
| `NfRelFDef` | `nf_rel_f`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num |
| `NfStabilizerDef` | `nf_stabilizer`: field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex)) |
| `NfInertiaDef` | `nf_inertia`: field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex)) |
| `NfFrobeniusDef` | `nf_frobenius`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → permutation(complex) → bool |
| `NfFrobWeightDef` | `nf_frob_weight`: field_ops(complex) → permutation(complex) → num → real |
| `NfBoxDef` | `nf_box`: field_ops(complex) → real → set(complex) |
| `NfCoordinatesDef` | `nf_coordinates`: field_ops(complex) → (num → complex) → complex → (num → int) |
| `NfCombinationDef` | `nf_combination`: (num → complex) → num → (num → int) → complex |
| `NfLocalizedDef` | `nf_localized`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) |
| `NfConjugatesDef` | `nf_conjugates`: field_ops(complex) → permutation(complex) → set(permutation(complex)) |

## Members

| Member | Statement |
|---|---|
| `Places` | A degree-d number field has d embeddings and Σ ef = d above each prime. Finite places have norm p^f and discrete order. An integral basis gives two-sided coordinate bounds and at most (2n+1)^d elements in the embedding box when Cr < n+1. |
| `IntegralLabelCode` | A fixed integral basis gives an injection of 𝒪_K into natural-number sequences preserving the cardinality of finite subsets. |
| `AlgebraicNumbersCountable` | The algebraic numbers form a countable set |

### The host

| Member | Statement |
|---|---|
| `HostInclusion` | The inclusion of a host into ℂ is a ring homomorphism |
| `IntegerRingProjections` | The ring of integers of a field, over any carrier type, computes with the field's addition, zero, multiplication and one, on the carrier of the integral elements |
| `HostIntegerMap` | In a host the integer z is the complex number z |
| `IntegersCommRing` | The integers of a host form a commutative ring on their carrier |
| `HostComplexArithmetic` | A host, its field ring and its ring of integers all compute with ℂ's operations: each is ℂ's field or ring restricted to its carrier, so each adds, multiplies, negates and has the zero and the one of ℂ, the host also subtracting and inverting as ℂ does; the integers lie in the host, and the integer z of the host is the complex number z |
| `HostRingOperations` | The field ring of a host computes as ℂ does: ℂ's addition, multiplication and negation, the host's one and its zero, which is 0, and the host's carrier, which holds the integers |
| `IntegersSubring` | The integers of a host are a subring of its field ring and are that ring restricted to their carrier |
| `NaturalScalarInIntegers` | A natural number lies in the integers and in the rational image of a host |
| `RationalMapNatural` | The rational map of a host sends a natural number to itself |
| `IntegerInRationalScalars` | An integer lies in the rational image of a host |
| `HostOperations` | A host number field computes with ℂ's arithmetic: its operations are those of ℂ, and the integer z of the field is the complex number z |
| `HostElementsAlgebraic` | Every element of a number field inside ℂ is an algebraic number |
| `HostIntegralBasis` | A number field inside ℂ has an integral basis of [K:ℚ] elements |
| `DegreePositive` | A host has positive degree |
| `HostRestriction` | A host is ℂ restricted to its carrier: it inverts and subtracts as ℂ does, and its field ring and its ring of integers are ℂ's ring restricted to their carriers |
| `IntegersFractionField` | A host is the fraction field of its integers |

### Galois levels ([galois_levels.go](galois_levels.go))

The finite Galois extensions of ℚ inside ℂ are the levels the hosts sit in: a host is algebraic, its finitely many generators lie in one finite Galois extension, such an extension read with ℂ's operations is a Galois host, and the finite Galois extensions being directed, finitely many hosts lie in one.

| Member | Statement |
|---|---|
| `HostAlgebraic` | A host number field has the rationals of ℂ and is a subfield of ℂ of finite degree over ℚ, inside the algebraic numbers |
| `HostGaloisClosure` | Every host number field lies in a finite Galois extension of ℚ inside ℂ |
| `GaloisLevelHost` | A finite Galois extension of ℚ inside ℂ, read with the operations of ℂ, is a Galois host number field |
| `CommonGaloisLevel` | A host number field and finitely many others lie in one Galois host number field |

### Embeddings

| Member | Statement |
|---|---|
| `EmbeddingsFixRationals` | A ring homomorphism from a host into ℂ fixes every rational scalar |
| `NormalizedEmbeddings` | The embeddings of a host are its separable embeddings into ℂ over the rational image, extending the identity |
| `RationalImageInclusion` | The inclusion of the rational image of a host into ℂ is a ring homomorphism |
| `EmbeddingCount` | A host of degree d has exactly d complex embeddings |
| `EmbeddingsFixIntegers` | An embedding of a host is a ring homomorphism into ℂ fixing every integer |
| `TraceEmbeddingSum` | The trace of a host element over the rationals is the sum of its images under the embeddings |
| `NormOverEmbeddings` | The norm of a host element over the rationals is the product of its images under the embeddings |
| `ConjugateEmbedding` | The complex conjugate of an embedding is an embedding |
| `EmbeddingMultiplicative` | An embedding of a host into ℂ carries the product of two elements of the host to the product of their images |
| `EmbeddingMultiplicativeLaws` | An embedding of the host into ℂ keeps 1, products and powers |
| `EmbeddingAbsPositive` | An embedding does not vanish at a nonzero element of the host |
| `EmbeddingLogMul` | At an embedding u, log∣u(xy)∣ = log∣u(x)∣ + log∣u(y)∣ for nonzero x, y of the host |
| `PrincipalNormLogOverEmbeddings` | The logarithm of the norm of the principal ideal of a nonzero algebraic integer x is the sum over the embeddings: log N(x𝒪) = Σ_u log∣u(x)∣ |

### Coordinates

`nf_combination(b, n, c)` is the combination of the first n of the complex numbers b with the integer coefficients c. With b an integral basis of a number field and n its degree, the combinations are the algebraic integers of the field, each with one sequence of coefficients below the degree, its coordinates.

| Member | Statement |
|---|---|
| `CoordinateExpansion` | An algebraic integer is the integer combination `nf_combination` of an integral basis with its coordinates as coefficients, and its coordinates vanish past the degree |
| `CoordinateInjective` | Distinct algebraic integers have distinct coordinate sequences |
| `BasisInField` | The members of an integral basis lie in the host |
| `EmbedBasisExpansion` | An embedding sends an algebraic integer to the integer combination of the embedded basis with its coordinates as coefficients |
| `IntegerCombinationLinear` | An integer combination of complex numbers is linear in its coefficients |
| `IntegerCombinationIntegral` | An integer combination of an integral basis is an algebraic integer |
| `IntegerCombinationUnique` | Two integer combinations of an integral basis that are equal have the same coefficient at every index below the degree |

### The coordinate box

| Member | Statement |
|---|---|
| `BoxCountFromCoordinates` | Coordinates bounded by Cr on the embedding box of radius r leave at most (2n+1)^d points in the box when Cr < n+1 |
| `IntegralBasisTraceDual` | An integral basis of a host has a trace-dual family in the host |
| `CoordinateToEmbeddingBound` | Coordinates bounded by r bound each embedded value by r times the sum of the embedded basis sizes |
| `CoordinateAsTrace` | The i-th coordinate of an algebraic integer is the trace of its product with the i-th trace-dual element |
| `EmbeddingToCoordinateBound` | On the embedding box of radius r the i-th coordinate is bounded by r times the sum of the embedded sizes of the i-th dual element |
| `CoordinateBox` | One constant C ≥ 1 bounds coordinates by embeddings and embeddings by coordinates, and counts the embedding box of radius r by (2n+1)^d when Cr < n+1 |

### The integers modulo an integer ([integers_modulo.go](integers_modulo.go))

A ring onto which a homomorphism carries the integers of a number field, with kernel the multiples of a positive integer m, is the integers modulo m.

| Member | Statement |
|---|---|
| `IntegersModuloCard` | The integers of a number field E modulo a positive integer m have m^d elements, d the degree of E |

### Primes above p

| Member | Statement |
|---|---|
| `ResidueField` | The residue ring at a nonzero prime is a finite field whose size is the norm of the prime |
| `NumeralInPrime` | A natural number lies in a nonzero prime exactly when it is zero in the residue field |
| `ResidueDegree` | A nonzero prime lies above exactly one rational prime p, its residue degree f is positive and its norm is p^f |
| `PrimeScalarNorm` | The principal ideal of a rational prime p in a host of degree d has norm p^d |
| `IntegralPrincipalIdeal` | The multiples of an algebraic integer x form the principal ideal of x, which contains x |
| `NonzeroPrimeMaximal` | A nonzero prime of the integers is maximal |
| `ExponentProductInPrime` | A nonzero prime contains a finite product of nonzero primes exactly when it occurs in the product |
| `PrimeScalarFactorization` | The principal ideal of a rational prime p factors into nonzero primes, the primes occurring being those above p |
| `RamificationExponent` | In the factorization of the principal ideal of p the exponent of each prime above p is its ramification index, which is positive |
| `PositiveRamification` | A nonzero prime has positive ramification index |
| `RationalPrimeOrder` | The order at a nonzero prime of the rational prime below it is the ramification index |
| `IntegralIdealMonoid` | The nonzero ideals of the integers form a commutative monoid under ideal multiplication, and the norm is multiplicative on it with the unit ideal of norm 1 |
| `IdealProductNorm` | The norm of a finite product of nonzero ideals is the product of their norms |
| `IdealPowerNorm` | A power of a nonzero ideal is a nonzero ideal whose norm is the power of the norm |
| `IdealFactorizationNorm` | The norm of a finite exponent product of nonzero ideals is the product of the norms raised to the exponents |
| `PrimeDegreeSum` | Above a rational prime p there are finitely many primes and Σ e·f over them is the degree |
| `PrimesAboveNonempty` | Some prime lies above every rational prime |

### Exponent vectors

| Member | Statement |
|---|---|
| `NonzeroIdealInvertible` | A nonzero ideal of the integers is an invertible fractional ideal |
| `IntegersDedekind` | The integers of a host form a Dedekind subring of it: the setting of the signed exponent calculus |
| `ClearDenominator` | A nonzero element of a host is a quotient a/d of nonzero algebraic integers |
| `PrincipalFractionalSubmodule` | The multiples of a host element by the integers form a submodule of the host over its integers |
| `PrincipalIdealMembership` | A submodule of the host over its integers contains the principal fractional ideal of x exactly when it contains x |

### Finite places

| Member | Statement |
|---|---|
| `PrincipalOrderVector` | The orders of a nonzero host element at the primes are the exponents of its principal fractional ideal |
| `OrderSumLowerBound` | The order of a nonzero sum is at least the smaller order of the summands |
| `OrderProduct` | The order of a product of nonzero elements is the sum of their orders |
| `OrderNegation` | Negation keeps a nonzero element nonzero and keeps its order |
| `OrderInverse` | Inversion keeps a nonzero element nonzero and negates its order |
| `OrderPower` | A power xⁿ of a nonzero element is nonzero, of n times the order of x |
| `OrderUnequalSum` | Two nonzero elements of unequal order have a nonzero sum whose order is the smaller one |
| `FinitePlaceValuation` | The order at a prime is a discrete valuation order of the host |
| `FinitePlaceData` | A nonzero prime lies above a rational prime p, has positive ramification index and residue degree, norm p^f, and a discrete order |
| `NfLogAbsUltrametric` | At a nonzero prime P, the logarithm of the absolute value at P is the logarithm of a non-archimedean absolute value on the host ([log_abs.go](log_abs.go)) |

### Prime ideals and their factorization

| Member | Statement |
|---|---|
| `NonzeroPrimeIdeal` | A nonzero prime of the integers of a host is a maximal and invertible ideal of them, other than the zero ideal |
| `PrimeProductExponents` | An ideal that is a finite product of nonzero primes has the exponents of the product as its fractional exponents |
| `IntegralIdealFactorization` | A nonzero ideal of the integers is a finite product of nonzero primes, whose exponents are its fractional exponents |
| `IntegralPrincipalFactorization` | The principal ideal of a nonzero algebraic integer x is a finite product of nonzero primes whose exponents are the orders of x |
| `IdealContainmentExponents` | A nonzero ideal I of the integers lies in a nonzero ideal J exactly when the exponent of I at every prime is at least that of J |
| `IdealMembershipByOrders` | A nonzero algebraic integer x lies in a nonzero ideal I exactly when its order at each prime is at least the exponent of I there |
| `PrimePowerExponents` | The power Pⁿ of a nonzero prime is a nonzero ideal of the integers whose exponent is n at P and zero at every other prime |
| `PrimePowerMembership` | An algebraic integer x lies in the power Pⁿ of a nonzero prime exactly when x is zero or its order at P is at least n |
| `PrimeFirstPowers` | The first power of a nonzero prime is the prime itself, and its square lies inside it |
| `IntegralOrder` | A nonzero algebraic integer has nonnegative order at a nonzero prime, and order zero there when the prime does not contain it |
| `PrimeUniformizer` | A nonzero prime contains an element of order one at it |
| `RationalPrimeUnique` | A nonzero prime contains at most one rational prime |
| `PrimePowersComaximal` | Powers of two distinct primes are comaximal: together they generate the whole ring of integers |

### Residue representatives and order levels ([residue_representatives.go](residue_representatives.go), [prime_order_levels.go](prime_order_levels.go))

An integer x of the host is at level k in degree i at a nonzero prime P, for a block length N, when x = 0 or k ≤ N·ord_P(x) + i. These levels are read off prime powers and carried through sums, products and convolutions.

| Member | Statement |
|---|---|
| `ResidueRepresentatives` | A nonzero prime admits a finite set of integers, of size the norm of the prime, holding exactly one representative of each class of the integers modulo the prime |
| `ResidueFieldCoding` | The residue field at a nonzero prime has a copy on the natural numbers of size the norm, with a reduction map from the integers onto it that preserves sums and products and identifies two integers exactly when they are congruent modulo the prime |
| `OrderThresholdPrimePower` | For i < N, s < N and k = tN + s, an integer is zero or meets k ≤ N·ord_P(x) + i exactly when it lies in Pᵗ⁺¹ for i < s and in Pᵗ otherwise |
| `PrimePowerLayerRepresentatives` | Multiplying the integers by a nonzero element of order at most t at P represents every class of Pᵗ modulo Pᵗ⁺¹ |
| `OrderLevelMonoid` | The integers at a level in a degree form an additive monoid |
| `OrderLevelProduct` | The product of an integer at level a in degree i and one at level b in degree j is at level m in degree r whenever m + i + j ≤ a + b + r |
| `OrderLevelConvolution` | With δ at level N in degree 0, every coefficient of the convolution modulo Tᴺ − δ of a sequence at level a and one at level b is at level a + b in its degree |
| `UniformizerPowerLevel` | For a uniformizer δ at P and an integer c, cδᵗ is at level tN + s in degree s, and at level tN + s + 1 exactly when c lies in P |

### Transport along an isomorphism ([field_host.go](field_host.go), [ideal_transport.go](ideal_transport.go))

`FieldHost` moves a number field into the complex host along an isomorphism, and these members carry its integers and ideals across: the integers correspond, nonzero ideals go to nonzero ideals with the same cosets, so the same norm, and the ideals of each norm are finitely many and correspond one to one.

| Member | Statement |
|---|---|
| `FieldHost` | Any number field embeds in ℂ inside a finite Galois overfield. The isomorphism onto its image transports integers, embeddings, ideal norms and counts at each norm. |
| `IntegerRingTransport` | A number-field isomorphism restricts to an isomorphism of the rings of integers |
| `IdealNormTransport` | A number-field isomorphism carries nonzero integral ideals to nonzero integral ideals of the same norm |
| `FixedNormIdealsFinite` | A number field has finitely many nonzero integral ideals of each norm |
| `NormIdealCount` | At any fixed norm the image of the source ideal collection is the full target collection, with the same cardinality |
