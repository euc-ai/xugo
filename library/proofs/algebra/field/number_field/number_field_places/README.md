# number_field_places — number fields inside the complex numbers, embeddings and prime ideals

Embed a number field in the complex field and give the image the inherited operations. A finite Galois extension of the rationals contains that image. The image isomorphism transports the ring of integers, each ideal norm, and the embeddings, so the two fields have the same ideal count at each norm.

The chapter's main theorem, `Places`, is the conjunction of four theorems, each its own member. `EmbeddingCount`: a host of degree d has d complex embeddings, the extensions of the inclusion of its rational image to ℂ. `PrimeDegreeSum`: above a rational prime p, Σ e·f = d, by comparing the norm p^d of the principal ideal (p) with the norm of its factorization into the primes above p. `CoordinateBox`: in an integral basis, the trace-dual basis writes each coordinate as a trace, the trace is the sum of the embedded values, and the triangle inequality bounds coordinates by embeddings and back with one constant; the coordinates then inject the embedding box into a finite integer box. `FinitePlaceData`: a nonzero prime lies above one rational prime p, has positive e and f and norm p^f, and its order is a discrete valuation, read off the exponent vectors of principal fractional ideals.

Beneath these the chapter proves what they rest on: the host's operations and integers, the embeddings and the trace, coordinates in an integral basis, residue fields and the factorization of (p), the multiplicativity of the ideal norm, and that the integers are a Dedekind subring of the host, where the signed exponent calculus of `ideal_factorization` gives the exponents of every principal fractional ideal. It also proves how a nonzero prime behaves: its powers and principal ideals are read off orders, the integers localized at it are the elements of nonnegative order, and in an extension the orders and the extended ideal P𝒪_E are governed by the relative ramification index.

The coordinate expansion recovers an algebraic integer from its integer coordinates in the chosen basis. Labelling each coordinate by an injective natural-number code preserves this recovery and the cardinality of every finite subset.

`ProductFormula` is proved first for a nonzero algebraic integer x. The norm of the principal ideal x𝒪 is the absolute value of the rational norm of x, the product of its images under the embeddings, so its logarithm is the sum of the archimedean logarithms log ∣u(x)∣. Factoring x𝒪 into powers of the primes, the orders of x as exponents, writes the same norm as the product of the prime norms p^f raised to those orders, so the weighted finite logarithms sum to the negative of its logarithm divided by the degree, and the two cancel. A nonzero element x clears its denominator as x·b = y with nonzero algebraic integers y and b, and both sums add over a product, so the formula for y and b gives it for x. Under an extension the weights of the primes above P sum to the weight of P, since Σ e·f = [E : F] and the indices multiply along the tower, and the finite logarithm at a prime W above P is the one at P, the order and the absolute ramification index both scaling by e(W/P).

The Galois action on primes, `GaloisPrimeAction`, reads general commutative algebra from `algebra/ring/decomposition_group`, a finite group of ring automorphisms acting on the maximal ideals over one prime: transitivity from norms and an element separating finitely many maximal ideals, surjectivity onto the residue Galois group from the polynomial of a lift's conjugates, and inertia of order e with a Frobenius lift from counting the reduction's kernel. The decomposition order follows here from orbit–stabilizer and Σ e·f = [E : F].

`FrobeniusWeight` is proved over the rational subfield F of the host: the primes above p are the primes over the one prime Q of F of norm p (`RationalPrimeFibre`), which the Galois group permutes transitively. Each carries one Frobenius element, and moving a prime by h conjugates its Frobenius element by h. The weights of the primes are equal and sum to one (`PrimeWeightSum`), so the Frobenius elements spread the mass evenly over one conjugacy class (`EquivariantFibreMass`).

## Definitions

| Member | Statement |
|---|---|
| `NfHostDef` | `nf_host`: field_ops(complex) → bool |
| `NfDegreeDef` | `nf_degree`: field_ops(A) → num |
| `NfIntegersDef` | `nf_integers`: field_ops(A) → ring_ops(A) |
| `NfIdealsDef` | `nf_ideals`: field_ops(A) → num → set(set(A)) |
| `NfEmbeddingsDef` | `nf_embeddings`: field_ops(A) → set(A → complex) |
| `NfGaloisDef` | `nf_galois`: field_ops(complex) → bool |
| `NfGroupDef` | `nf_group`: field_ops(complex) → group_ops(permutation(complex)) |
| `NfExtensionDef` | `nf_extension`: field_ops(complex) → field_ops(complex) → bool |
| `NfRelativeGroupDef` | `nf_relative_group`: field_ops(complex) → field_ops(complex) → group_ops(permutation(complex)) |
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
| `NfLocalizedDef` | `nf_localized`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) |
| `NfConjugatesDef` | `nf_conjugates`: field_ops(complex) → permutation(complex) → set(permutation(complex)) |

## Members

| Member | Statement |
|---|---|
| `FieldHost` | Any number field embeds in ℂ inside a finite Galois overfield. The isomorphism onto its image transports integers, embeddings, ideal norms and counts at each norm. |
| `Places` | A degree-d number field has d embeddings and Σ ef = d above each prime. Finite places have norm p^f and discrete order. An integral basis gives two-sided coordinate bounds and at most (2n+1)^d elements in the embedding box when Cr < n+1. |
| `IntegralLabelCode` | A fixed integral basis gives an injection of 𝒪_K into natural-number sequences preserving the cardinality of finite subsets. |
| `LocalizedIntegerModule` | At a nonzero prime P of F, below an extension E, P has a uniformizer, and the localization of the integers of F at P, the elements of nonnegative order, is a discrete valuation ring. Over it the integers of E localized at P are free of rank [E:F], and integers of E approximate them to any order at the primes above P. Membership in the powers of P𝒪_E is read off the orders at those primes. |
| `RelativePrimeSplitting` | Above a nonzero prime P of F an extension E has finitely many primes W, and Σ e(W/P)·f(W/P) = [E:F] over them. The absolute indices at W are those at P times the relative ones, orders at W restrict to e(W/P) times orders at P, and the relative indices multiply along a further extension. It gathers `RelativeDegreeSum`, `RamificationProduct`, `ResidueExtension`, `OrderRestriction` and `RelativeIndicesTower`. |
| `DegreePositive` | A number field has positive degree. |
| `ExtensionFinite` | In a tower ℚ ⊆ F ⊆ E of number fields, E is finite over F and F over the rationals. |
| `ProductFormula` | For a nonzero element x of a host, the archimedean logarithms log ∣u(x)∣ averaged over the embeddings and the weighted finite logarithms, over the finitely many primes where x has nonzero order, sum to zero. Under an extension the weights of the primes above P sum to the weight of P, and the finite logarithm of x at a prime above P is the one at P. |
| `DecompositionSubgroup` | The decomposition group of W is a subgroup of the relative group and a group under composition of permutations. |
| `GaloisPrimeAction` | In a finite Galois extension the primes above P form one orbit of the Galois group. The decomposition group has order ef and maps onto the residue Galois group, with inertia kernel of order e. An arithmetic Frobenius exists, unique when e = 1. |
| `FrobeniusWeight` | At an unramified prime the local weight assigned to g is the indicator of its Frobenius conjugacy class divided by the class size. |

### The host

| Member | Statement |
|---|---|
| `HostRationalExtension` | A number field, over any carrier type, is a field of characteristic zero whose rational image is a subfield over which it is finite |
| `HostInclusion` | The inclusion of a host into ℂ is a ring homomorphism |
| `IntegerRingProjections` | The ring of integers of a field, over any carrier type, computes with the field's addition, zero, multiplication and one, on the carrier of the integral elements |
| `HostComplexOperations` | The operations of a host are ℂ's |
| `HostIntegerMap` | In a host the integer z is the complex number z |
| `IntegersCommRing` | The integers of a host form a commutative ring on their carrier |
| `FieldRingProjections` | The field ring of a host adds and multiplies as ℂ does, has zero 0 and the host's carrier, and contains the integers |
| `HostRingOperations` | The field ring of a host has ℂ's addition, multiplication and negation and the host's one, zero and carrier |
| `IntegersSubring` | The integers of a host are a subring of its field ring and are that ring restricted to their carrier |
| `NaturalScalarInIntegers` | A natural number lies in the integers and in the rational image of a host |
| `RationalMapNatural` | The rational map of a host sends a natural number to itself |
| `IntegerInRationalScalars` | An integer lies in the rational image of a host |
| `HostOperations` | A host number field computes with ℂ's arithmetic: its operations are those of ℂ, and the integer z of the field is the complex number z |
| `HostIntegralBasis` | A number field inside ℂ has an integral basis of [K:ℚ] elements |
| `HostRestriction` | A host is ℂ restricted to its carrier: it inverts and subtracts as ℂ does, and its field ring and its ring of integers are ℂ's ring restricted to their carriers |
| `IntegersFractionField` | A host is the fraction field of its integers |

### Embeddings

| Member | Statement |
|---|---|
| `EmbeddingsFixRationals` | A ring homomorphism from a host into ℂ fixes every rational scalar |
| `NormalizedEmbeddings` | The embeddings of a host are its separable embeddings into ℂ over the rational image, extending the identity |
| `RationalImageInclusion` | The inclusion of the rational image of a host into ℂ is a ring homomorphism |
| `EmbeddingCount` | A host of degree d has exactly d complex embeddings |
| `EmbeddingsFixIntegers` | An embedding of a host is a ring homomorphism into ℂ fixing every integer |
| `TraceEmbeddingSum` | The trace of a host element over the rationals is the sum of its images under the embeddings |
| `ConjugateEmbedding` | The complex conjugate of an embedding is an embedding |
| `EmbeddingMultiplicative` | An embedding of a host into ℂ carries the product of two elements of the host to the product of their images |
| `EmbeddingMultiplicativeLaws` | An embedding of the host into ℂ keeps 1, products and powers |

### Coordinates

| Member | Statement |
|---|---|
| `CoordinateExpansion` | An algebraic integer is the integer combination of an integral basis with its coordinates as coefficients, and its coordinates vanish past the degree |
| `CoordinateInjective` | Distinct algebraic integers have distinct coordinate sequences |
| `BasisInField` | The members of an integral basis lie in the host |
| `EmbedBasisExpansion` | An embedding sends an algebraic integer to the integer combination of the embedded basis with its coordinates as coefficients |
| `ScaledBasisDiscriminant` | Scaling a family by a rational c multiplies its discriminant by c²ⁿ |
| `EmbeddingDeterminant` | For elements b of the host field and a list u of its n embeddings, the squared determinant of the embedding matrix (u_i(b_j)) is the discriminant of b |

### The coordinate box

| Member | Statement |
|---|---|
| `BoxCountFromCoordinates` | Coordinates bounded by Cr on the embedding box of radius r leave at most (2n+1)^d points in the box when Cr < n+1 |
| `IntegralBasisTraceDual` | An integral basis of a host has a trace-dual family in the host |
| `CoordinateToEmbeddingBound` | Coordinates bounded by r bound each embedded value by r times the sum of the embedded basis sizes |
| `CoordinateAsTrace` | The i-th coordinate of an algebraic integer is the trace of its product with the i-th trace-dual element |
| `EmbeddingToCoordinateBound` | On the embedding box of radius r the i-th coordinate is bounded by r times the sum of the embedded sizes of the i-th dual element |
| `CoordinateBox` | One constant C ≥ 1 bounds coordinates by embeddings and embeddings by coordinates, and counts the embedding box of radius r by (2n+1)^d when Cr < n+1 |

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
| `IntegralIdealMonoid` | The nonzero ideals of the integers form a commutative monoid under ideal multiplication, and the norm is multiplicative on it with the unit ideal of norm 1 |
| `IdealProductNorm` | The norm of a finite product of nonzero ideals is the product of their norms |
| `IdealPowerNorm` | A power of a nonzero ideal is a nonzero ideal whose norm is the power of the norm |
| `IdealFactorizationNorm` | The norm of a finite exponent product of nonzero ideals is the product of the norms raised to the exponents |
| `PrimeDegreeSum` | Above a rational prime p there are finitely many primes and Σ e·f over them is the degree |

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
| `OrderUnequalSum` | Two nonzero elements of unequal order have a nonzero sum whose order is the smaller one |
| `FinitePlaceValuation` | The order at a prime is a discrete valuation order of the host |
| `FinitePlaceData` | A nonzero prime lies above a rational prime p, has positive ramification index and residue degree, norm p^f, and a discrete order |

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

### Localization at a prime

| Member | Statement |
|---|---|
| `LocalizationAtPrime` | The integers of a host localized at P are the subring localization of the integers at P |
| `LocalizationSubring` | The integers of a host localized at a nonzero prime P form a subring of the host holding the integers and the inverse of every integer off P |
| `LocalizationByOrder` | An element of a host lies in the localization of its integers at a nonzero prime P exactly when it is zero or has nonnegative order at P |
| `LocalizationDomain` | The localization of the integers of a host at a nonzero prime is an integral domain inside the host, with the host's zero, one, addition and multiplication |
| `LocalizationUnits` | An element of the localization at a nonzero prime is a unit of it exactly when it is nonzero of order zero |
| `LocalizationLocalRing` | The localization of the integers of a host at a nonzero prime is a local ring |
| `LocalizationPrincipalIdealDomain` | The localization of the integers of a host at a nonzero prime is a principal ideal domain |
| `LocalizationNotField` | The localization of the integers of a host at a nonzero prime is not a field |
| `LocalizationFractionField` | The host is the fraction field of the localization of its integers at a nonzero prime |
| `LocalizedIntegersFree` | The integers of E localized at a nonzero prime P of F form a free module of rank [E:F] over the localization of the integers of F at P |
| `LocalizedApproximation` | An element of the integers of E localized at a nonzero prime P of F is approximated by an integer of E to any order at all the primes of E above P |

### Extensions

| Member | Statement |
|---|---|
| `ExtensionSubfield` | In an extension of hosts F ⊆ E, F is a subfield of E with the restricted ring and the same integer image, and the integers of F are a subring of E inside the integers of E |
| `IntegersInclusion` | In an extension of hosts F ⊆ E, the integers of F are the ring of E restricted to them and include into the integers of E as a ring homomorphism |
| `PrimeAboveContraction` | A prime W of E above a nonzero prime P of F is a nonzero prime containing P whose contraction to the integers of F is P |
| `UnitOrderInExtension` | An element of F of order zero at a nonzero prime P has order zero at every prime of E above P |
| `OrderInExtension` | For a uniformizer t at a nonzero prime P of F, an element x of F of nonnegative order at P has order ord_P(x)·ord_W(t) at every prime W of E above P |
| `ExtendedPrimeIdeal` | A nonzero prime P of F generates a nonzero ideal P𝒪_E of the integers of E, which contains P |
| `ExtendedPrimeUniformizerExponent` | The exponent of P𝒪_E at a prime W above P is the order at W of a uniformizer at P |
| `ExtendedPrimeExponent` | The exponent of P𝒪_E at a prime W above P is the relative ramification index e(W/P) |
| `PrimePowerInExtension` | For a prime W of E above a nonzero prime P of F, each power Pⁿ in the integers of F lies in Wⁿ in the integers of E |
| `IdealPowerExponents` | The power Jⁿ of a nonzero ideal J of the integers of a host is a nonzero ideal whose exponent at each prime is n times that of J |
| `ExtendedPrimeExponentOffFibre` | The ideal P𝒪_E has exponent zero at each prime of E not above P |
| `ExtendedPrimePowerMembership` | An integer x of E lies in the r-th power of P𝒪_E exactly when it is zero or its order at each prime W of E above P is at least r·e(W/P) |

### Primes in an extension

| Member | Statement |
|---|---|
| `CommonRationalPrime` | A prime W of E above a nonzero prime P of F lies over the same rational prime as P |
| `OrderRestriction` | The order at a prime W of E above P of a nonzero element of F is e(W/P) times its order at P |
| `RamificationProduct` | For a prime W of E above P, e(W) = e(P)·e(W/P) |
| `ResidueExtension` | The residue field at a prime W of E above P is a finite field containing the image of the residue field at P, of degree f(W/P) over it, and f(W) = f(P)·f(W/P) |
| `RelativeIndicesTower` | Relative ramification indices and residue degrees multiply along a tower F ⊆ E ⊆ L |
| `PrimeContraction` | A prime W of E above the rational prime below a prime P of F contracts to a prime of F above that rational prime, and W lies over P exactly when the contraction is P |
| `IsolatedUniformizer` | A nonzero prime P has an integral uniformizer lying in no other prime above the same rational prime |
| `RelativeDegreeSum` | Above a nonzero prime P of F there are finitely many primes Q of E, and Σ e(Q/P)·f(Q/P) = [E : F] over them |

### Principal norms

| Member | Statement |
|---|---|
| `ExtensionRationals` | An extension of hosts F ⊆ E has one field of rationals: the rational maps of F and E agree on every rational |
| `PrincipalNormTower` | In an extension E of F, the principal ideal of a nonzero integer x of F has the norm of its principal ideal in F raised to [E : F] |
| `PrincipalNormMultiplicity` | The multiplicity of a rational prime p in the norm of the principal ideal of a nonzero integer x is Σ f(Q)·ord_Q(x) over the primes Q above p |
| `MapPowOn` | A map that keeps the identity and is multiplicative on a set closed under the operation keeps the powers of the set's elements |
| `MultiplicityPow` | The multiplicity of a prime p in mⁿ is n times its multiplicity in m, for m nonzero |

### The Galois action on primes

| Member | Statement |
|---|---|
| `RelativeGaloisGroup` | The relative group of a finite Galois extension E of F is its Galois group over F, a finite group of [E : F] permutations of ℂ composed as maps, whose fixed field is F |
| `AutomorphismOfIntegers` | An automorphism of a number field E fixing a set that holds the rational integers is a ring automorphism of E fixing that set, and it restricts to a ring automorphism of the integers of E |
| `AutomorphismRestrictsToIntegers` | Every automorphism of a number field over a set restricts to a ring automorphism of its integers |

### Frobenius weights

| Member | Statement |
|---|---|
| `PrimeWeightSum` | The normalized weights of the primes above a rational prime p, e·f divided by the degree [K : ℚ], sum to one |
| `RationalPrimeFibre` | The primes of a host K above a rational prime p are the primes of K over the one prime of the rational subfield above p, which is unramified and has norm p |
| `EquivariantFibreMass` | When a group G acts transitively on a finite set X, w is a weight on X of total mass one kept by the action, and F : X → G moves with the action as conjugation does, the fibre of F over g has mass one over the size of the conjugacy class of g when F(P) lies in that class, and none otherwise |

### Transport along an isomorphism ([ideal_transport.go](ideal_transport.go))

`FieldHost` moves a number field into the complex host along an isomorphism, and these members carry its integers and ideals across: the integers correspond, nonzero ideals go to nonzero ideals with the same cosets, so the same norm, and the ideals of each norm are finitely many and correspond one to one.

| Member | Statement |
|---|---|
| `NumberFieldRationalExtension` | A number field is a field of characteristic zero, finite over its rational image |
| `IntegerRingTransport` | A number-field isomorphism restricts to an isomorphism of the rings of integers |
| `IdealNormTransport` | A number-field isomorphism carries nonzero integral ideals to nonzero integral ideals of the same norm |
| `FixedNormIdealsFinite` | A number field has finitely many nonzero integral ideals of each norm |
| `NormIdealCount` | At any fixed norm the image of the source ideal collection is the full target collection, with the same cardinality |
| `AlgebraicNumbersCountable` | The complex numbers that lie in some number field form a countable set. — card |
