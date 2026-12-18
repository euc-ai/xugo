# formal_series — finite coefficient calculus for formal power series

A formal power series is its sequence of coefficients, and its product is the polynomial chapter's convolution `polynomial_mul`, whose laws hold for every sequence with values in the carrier; a power of a series is the polynomial chapter's `polynomial_pow`. Over any commutative ring the chapter adds the substitution T ↦ Tᵈ, with what it does to products, polynomials and the value at one, and the recurrence `series_recurrence(R, a, m)`: a(0) = 1, m(0) = 0 and $n \cdot a(n) = \sum_{0 < i \le n} m(i) \cdot a(n-i)$, that is T·a′ = m·a, where m is the counting sequence. Written with the derivative, for a series with constant term one, the condition that the k-th coefficient of a′ be minus the sum of a(h)·t(k + 1 − h) over h ≤ k is that recurrence with the counts −t(n) at n > 0, the form in which Newton's identities arrive from a determinant. The recurrence determines m from a over any commutative ring and a from m over a characteristic-zero integral domain, and the formal exponential solves it over a characteristic-zero field, where a series with a counting sequence is therefore the formal exponential of its counts over their indices. The linear factor 1 − c·T, which the geometric series of c inverts, has the counts −cⁿ. Counting sequences add over products, subtract over an invertible factor, multiply by r over r-th powers, go to their images under a ring homomorphism, and go to d times their substitution under T ↦ Tᵈ. The powers of a series g with no constant term start at their own degree, the Euler derivative of a power follows the power rule, and the alternating sum of the powers of g inverts 1 + g.

The chapter has two more stories, both written for the zeta function of a curve over a finite field and read there at ℤ, c being the number q of constants, h the class number and g the genus. Over an integral domain, a series has a simple pole at one when $a = \frac{P}{(1-T) \cdot Q}$ with P and Q polynomials not vanishing at one and Q(0) ≠ 0, `series_simple_pole_one(R, a)`: in characteristic zero substitution keeps it, and a substitution b(Tᵈ) = a(T)ᵈ between two such series forces d = 1. Over an integral domain, the zeta numerator (1 − T)(1 − cT)·a of a series whose tail is that of a Riemann–Roch count, (c − 1)·a(n) = h·(c^{n+1−g} − 1) past degree 2g − 2, vanishes past degree 2g, starts at one and takes the value h at one; a series supported on the multiples of d with such a tail there is cleared to a polynomial by (1 − Tᵈ)(1 − cᵈTᵈ) and has a simple pole at one; and when the class sums σ(n) = (c − 1)·a(n − 1) + h, σ(0) = h — for a curve, the sum of q^ℓ over the divisor classes of degree n − 1 — pair across 2g as $c^g \cdot \sigma(n) = c^n \cdot \sigma(2g-n)$, the numerator's coefficients pair in the same way. Nothing here is stated over a particular ring: every member binds its ring as a record, and the chapter needs neither ℤ nor ℝ.

## Members

| Member | Statement |
|---|---|
| `SeriesRecurrenceDef` | `series_recurrence`: ring_ops(A) → (num → A) → (num → A) → bool |
| `SeriesSubstituteDef` | `series_substitute`: ring_ops(A) → (num → A) → num → num → A |
| `FormalExpDef` | `formal_exp_zero`: ring_ops(A) → (num → A) → num → A |
| `SeriesSimplePoleDef` | `series_simple_pole_one(R, a)`: a = P/((1 − T)·Q) for polynomials P, Q over R with Q(0), P(1), Q(1) nonzero, stated cleared of its denominator |
| `RecurrenceSumCongruence` | The recurrence sum at n reads only the coefficients below n: sequences agreeing below n give the same sum of m(i)·a(n − i) over 0 < i ≤ n |
| `RecurrenceDeterminesCounts` | A recurrence determines its counting sequence over any commutative ring |
| `RecurrenceDeterminesCoefficients` | Over a characteristic-zero integral domain, the recurrence determines the coefficient sequence |
| `FormalExpCoefficients` | Over a characteristic-zero field, the formal exponential satisfies its coefficient recurrence |
| `FormalExpOfCounts` | Over a characteristic-zero field, a series with counting sequence m is the formal exponential of m(n)/n, with zero at index zero |
| `EulerDerivativeProduct` | The Euler derivative, weighting the n-th coefficient by n, is a derivation for convolution |
| `PowerLowTermsVanish` | When g has no constant term, its j-th power has no terms below degree j |
| `PowerEulerDerivative` | The Euler derivative of the (j + 1)-th power of g is j + 1 times the Euler derivative of g times its j-th power |
| `AlternatingPowersInverse` | When g has no constant term, the alternating sum of its powers, each coefficient a finite sum, inverts 1 + g |
| `RecurrenceEuler` | A recurrence is the Euler equation E(a) = m·a with a(0) = 1, m(0) = 0 and carrier-valued a and m |
| `RecurrenceDerivative` | A series with constant term one whose derivative's k-th coefficient is minus the sum of a(h)·t(k + 1 − h) over h ≤ k satisfies the recurrence with counts 0 at 0 and −t(n) at n > 0 |
| `RecurrenceProduct` | The counting sequence of a product of series is the sum of their counting sequences |
| `RecurrenceQuotient` | Removing an invertible factor from a product subtracts its counting sequence |
| `RecurrenceRingMap` | A ring homomorphism carries a recurrence to the recurrence of the images of a and m |
| `RecurrenceUnit` | The unit series has the zero counting sequence |
| `GeometricSeriesInverse` | Over a commutative ring the geometric series of c inverts the linear factor 1 − c·T |
| `RecurrenceLinearFactor` | The linear factor 1 − c·T has the counting sequence −cⁿ, zero at n = 0 |
| `RecurrencePower` | The r-th power of a series has r times its counting sequence |
| `SeriesSubstituteAtMultiple` | Substituting Tᵈ (d > 0) puts the coefficient of Tʲ at the index d·j |
| `SeriesSubstituteOffMultiples` | After substituting Tᵈ, an index that is not a multiple of d has coefficient zero |
| `SeriesSubstituteBinomial` | Substituting Tᵈ (d > 0) into the binomial 1 − c·T gives 1 − c·Tᵈ |
| `SeriesSubstituteLinearFactor` | Substituting Tᵈ (d > 0) into 1 − T gives 1 − Tᵈ |
| `SeriesSubstituteIn` | Substituting Tᵈ keeps every coefficient of a carrier-valued sequence in the carrier |
| `SeriesSubstituteMul` | Substituting Tᵈ (d > 0) is multiplicative on carrier-valued sequences |
| `SeriesSubstitutePolynomial` | Substituting Tᵈ (d > 0) into a polynomial gives a polynomial with the same value at one |
| `RecurrenceSubstitute` | Substituting Tᵈ (d > 0) takes a counting sequence m to d times the substituted m |
| `EvalSeriesSubstitute` | Substituting T ^ d for the variable and evaluating at x is evaluating at x ^ d |
| `SimplePoleSubstitute` | Over a characteristic-zero integral domain, substituting Tᵈ (d > 0) into a series with a simple pole at one gives a series with a simple pole at one |
| `SimplePolePowerSubstitution` | Over a characteristic-zero integral domain, if a and b have simple poles at one and b(Tᵈ) = a(T)ᵈ with d > 0, then d = 1 |
| `EventuallyConstantDifference` | Over a commutative ring, a series equal to C from M on, times 1 − T, vanishes from M + 1 on, is a polynomial, and takes the value C at one |
| `RiemannRochNumerator` | Over an integral domain with c ≠ 1, a series starting at one with the Riemann–Roch tail past 2g − 2 has numerator (1 − T)(1 − cT)·a vanishing past 2g, with constant coefficient one and value h at one |
| `PeriodicTailRationality` | Over a characteristic-zero integral domain, a series on the multiples of d with a Riemann–Roch tail there, h ≠ 0 and cᵈ ≠ 1, is cleared to a polynomial by (1 − Tᵈ)(1 − cᵈTᵈ) and has a simple pole at one |
| `NumeratorClassSums` | Over a commutative ring, c − 1 times the n-th coefficient of the numerator (1 − T)(1 − cT)·a is the class sums at n + 1, n and n − 1 weighted 1, −(c + 1) and c, the class sum at 0 being h |
| `RiemannRochReciprocity` | Over an integral domain with c ≠ 0, 1, class sums pairing as $c^g \cdot \sigma(n) = c^n \cdot \sigma(2g-n)$ make the numerator's coefficients pair as $c^g \cdot P(n) = c^n \cdot P(2g-n)$ for n ≤ 2g |
