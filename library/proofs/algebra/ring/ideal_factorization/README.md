# ideal_factorization — finite-height ideal factorization and exponent arithmetic

A finite index or a finite vector-space colength bounds the chains of ideals above an ideal. When every nonzero ideal has finite index, every nonzero ideal contains a product of nonzero primes — in any commutative ring, as are the laws of the exponent products of ideals (`ideal_exponent_product`) — and, inside a field, nonzero primes are maximal (`quotient_ring.FiniteIndexPrimeMaximal`) and an element with a common denominator for its powers is integral; the prime product makes the inverse of a nonzero maximal ideal strictly larger than S and, S being integrally closed, makes the maximal ideal invertible. Dividing by an invertible maximal ideal moves strictly upward, giving factorization by height induction; uniqueness uses cancellation. Integer exponents describe the bounded fractional ideals: the fractional product of an integer exponent vector is a finite product of signed powers of invertible maximal ideals, so exponents add under products and change sign under inversion, and the product is injective, since adding |v| + |w| to two vectors makes them natural, where factorization is unique. A bounded ideal I has exponents: a denominator d makes d · I and d · S nonzero integral ideals, and cancelling d · S leaves I as the product at the difference of their exponents. Conversely, a subring with L as its field of fractions whose nonzero ideals are all invertible is integrally closed: an element integral over it multiplies the bounded, hence invertible, fractional ideal S[z] into itself, and only S does that.

Localization is handled by denominator saturation. An element outside a maximal ideal is a unit modulo every power, so a denominator power cannot add elements of S to the power; leastness of ideal span then gives extension and contraction.

## Members

| Member | Statement |
|---|---|
| `idealChainDef` | `ideal_chain`: ring_ops(A) → set(A) → (num → set(A)) → num → bool |
| `FiniteIdealHeightDef` | `finite_ideal_height`: ring_ops(A) → set(A) → bool |
| `IdealHeightDef` | `ideal_height`: ring_ops(A) → set(A) → num — the greatest length of a strictly ascending chain of ideals above the ideal, meaningful where the lengths are bounded |
| `IdealExponentProductDef` | `ideal_exponent_product`: ring_ops(A) → (set(A) → num) → set(A) |
| `IdealExponentProductIntegral` | In a commutative ring, a finite exponent product of ideals is an ideal |
| `IdealExponentProductZero` | The zero exponent vector has product R.carrier for arbitrary ring operations |
| `IdealExponentProductSplit` | In a commutative ring, one full power splits from a finite exponent product of ideals, leaving its exponent zero |
| `IdealPowExponentProduct` | In a commutative ring, the r-th power of an ideal P is the exponent product with exponent r at P and zero elsewhere |
| `IdealExponentProductPower` | In a commutative ring, the n-th power of a finite exponent product of ideals multiplies every exponent by n |
| `IdealExponentProductInFactor` | In a commutative ring, a finite exponent product of ideals lies in each ideal it raises to a positive power |
| `IdealExponentProductIncrement` | In a commutative ring, raising one exponent by one multiplies a finite exponent product of ideals by that ideal |
| `IdealExponentProductAdd` | In a commutative ring, adding finite natural exponent vectors multiplies their exponent products of ideals |
| `IdealProductSubsetPrime` | In a commutative ring, a prime ideal containing a finite exponent product of ideals contains one of its supported factors |
| `IdealExponentProductInvertible` | Finite exponent products of integral invertible ideals are invertible |
| `IdealInductionByFiniteQuotient` | In a commutative ring whose nonzero ideals have finite quotient, strong induction on the index gives induction from larger nonzero ideals |
| `AlmostIntegralIsIntegral` | A common nonzero denominator for all powers forces integrality when nonzero ideals have finite quotient |
| `IdealContainsNonzeroPrimeProduct` | In a commutative ring whose nonzero ideals have finite quotient, every nonzero ideal contains a finite product of nonzero prime ideals, by induction on the index |
| `MaximalInverseStrict` | The inverse of a nonzero maximal ideal strictly contains the subring |
| `NonzeroIdealStabilizer` | An ambient scalar stabilizing a nonzero ideal belongs to the integrally closed subring |
| `NonzeroMaximalInvertible` | Every nonzero maximal ideal is invertible |
| `DivideByInvertibleIdeal` | Dividing I⊆M by an invertible integral ideal M gives a nonzero integral ideal J⊇I with I=MJ |
| `IntegralMulAsFractional` | Integral and fractional ideal multiplication agree for integral ideals |
| `IntegralPowAsFractional` | Natural powers of an integral ideal agree under integral and fractional ideal multiplication |
| `IdealExponentProductAsFractional` | A finite exponent product of integral ideals at natural exponents is the fractional exponent product at the same exponents read as integers |
| `InvertibleMulCancel` | An invertible fractional factor cancels from a product equation |
| `InvertibleMulCancelSubset` | An invertible fractional factor cancels from a containment of products |
| `IntegralFractionalProduct` | Products of integral ideals stay integral and lie in either factor |
| `InvertibleStableChainStep` | A proper invertible ideal fixing I extends every ideal chain above I |
| `DivideByMaximalStrict` | Dividing by an invertible maximal ideal strictly enlarges a nonzero ideal of finite height |
| `IdealFactorizationExists` | A nonzero ideal of finite height factors into invertible nonzero maximal ideals when the maximal ideals containing it are invertible |
| `IdealFactorizationUnique` | Two finite exponent vectors of invertible maximal ideals with equal products are equal |
| `NonzeroIdealInvertible` | Every nonzero ideal is invertible when nonzero ideals have finite height and nonzero maximal ideals are invertible |
| `FractionalIdealInvertibleIffBounded` | When every nonzero integral ideal of S is invertible, the invertible fractional ideals are exactly the bounded ones. |
| `InvertibleIdealsIntegrallyClosed` | A subring with L as its field of fractions whose nonzero ideals are all invertible is integrally closed in L |
| `IdealContainmentByExponents` | For finite exponent vectors v, w of invertible maximal ideals, the product of v lies in the product of w exactly when w ≤ v at every ideal |
| `FiniteQuotientIdealHeight` | An ideal I of a commutative ring R with finite quotient R/I has finite height: every strict step of a chain above I lowers its index |
| `FiniteColengthIdealHeight` | An ideal of finite colength has finite height, bounded by its quotient dimension over the scalar subfield |
| `GeneratedModuloFiniteColength` | an ideal I above an ideal H whose quotient is finite-dimensional over a subfield k is generated by finitely many of its members modulo H |
| `FiniteColengthFinitelyGenerated` | When every nonzero ideal of S has finite colength over a subfield inside S, every nonzero ideal of S is finitely generated |
| `IdealHeightMaximum` | Bounded ideal height is attained by a chain and bounds every chain length |
| `IdealHeightStrict` | Strict ideal inclusion lowers finite ideal height |
| `QuotientByMaximalStep` | For I ⊆ m with m an invertible maximal ideal, the index of I is the index of m times the index of I·m⁻¹ |
| `FractionalExponentProductDef` | `fractional_exponent_product`: ring_ops(A) → set(A) → (set(A) → int) → set(A) |
| `MaximalExponentVectorsDef` | `maximal_exponent_vectors`: ring_ops(A) → set(set(A) → int) |
| `FractionalExponentsDef` | `fractional_exponents`: ring_ops(A) → set(A) → set(A) → (set(A) → int) |
| `DedekindSubringDef` | `dedekind_subring`: field_ops(A) → set(A) → bool — S is a subring of L with L its field of fractions, its nonzero ideals of finite height and its nonzero maximal ideals invertible |
| `FractionalExponentArithmetic` | Over a Dedekind subring, the fractional product of an integer exponent vector is a bounded fractional ideal; exponents add under products and change sign under inversion, and the product is integral exactly when the exponents are nonnegative. |
| `FractionalExponentsUnique` | The exponents of a bounded fractional ideal are the one exponent vector whose fractional product is the ideal. |
| `PrincipalFractionalBounded` | Inside the field of fractions of a subring, the principal fractional ideal of a nonzero element is bounded |
| `ExponentVectorMembership` | An integer exponent vector is a maximal exponent vector exactly when it has finite support on nonzero maximal ideals |
| `SignedFactorSubmodule` | Each signed power of an ideal at a maximal exponent vector is a fractional ideal |
| `FractionalExponentProductOnSupport` | The fractional product of a maximal exponent vector is the product of its signed powers over any finite set holding its support |
| `ExponentVectorOnSupport` | An integer exponent vector supported in a finite set of nonzero maximal ideals is a maximal exponent vector |
| `FractionalExponentProductMul` | The sum of two maximal exponent vectors is one, and its fractional product is the product of theirs |
| `FractionalExponentProductZero` | The zero exponent vector has fractional product S |
| `FractionalExponentProductOpposite` | The fractional product at −v inverts the fractional product at v |
| `FractionalExponentProductSubmodule` | The fractional product of a maximal exponent vector is a fractional ideal |
| `NaturalExponentLift` | A finite natural exponent vector on nonzero maximal ideals, read as integers, is a maximal exponent vector whose fractional product is its ideal product |
| `NonnegativeExponentLift` | A nonnegative maximal exponent vector is a natural one read as integers, its fractional product its ideal product |
| `NonnegativeExponentsUnique` | Two nonnegative maximal exponent vectors with the same fractional product are equal |
| `ExponentVectorAbs` | The absolute value of a maximal exponent vector is one |
| `ExponentVectorMin` | The pointwise minimum of two maximal exponent vectors is one |
| `FractionalExponentProductInjective` | Two maximal exponent vectors with the same fractional product are equal |
| `IntegralIdealExponents` | A nonzero ideal is the fractional product of a nonnegative maximal exponent vector |
| `FractionalExponentsRead` | A fractional ideal that is the product of a maximal exponent vector has that vector as its exponents |
| `FractionalExponentProductIntegral` | The fractional product of a maximal exponent vector is an ideal exactly when every exponent is nonnegative |
| `FractionalExponentProductContainment` | One fractional exponent product lies in another exactly when its exponents are at least the other's at every maximal ideal |
| `FractionalIdealsFreeAbelian` | Over a Dedekind subring, taking exponents is an isomorphism from the invertible fractional ideals onto the integer exponent vectors on the nonzero maximal ideals: a free abelian group. |
| `ComaximalDecomposition` | Comaximal ideals write one as a member of each |
| `ComaximalIntersectionIsProduct` | Comaximal ideals meet in their product: `I ∩ J = ideal_mul(c, I, J)` |
| `ChineseRemainder` | The Chinese remainder theorem: finitely many pairwise comaximal ideals of a commutative ring take any residues at once |
| `MaximalPowerLocalization` | Inverting an element outside a maximal ideal leaves every power unchanged after contraction |
| `DivisionShrinksColength` | Dividing an invertible ideal by an invertible ideal above it does not raise the colength, and lowers it unless the divisor is the ring |
| `InvertibleIdealsIntegrallyClosedInFractions` | a ring whose nonzero ideals are all invertible is integrally closed in its fraction field |
| `IntegralProductExponents` | Over a Dedekind subring, the fractional exponents of a finite product of nonzero maximal ideals are the exponents it was built with. |
