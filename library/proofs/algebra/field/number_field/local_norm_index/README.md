# local_norm_index — norm subgroups of local fields

The exponential and the logarithm of a completion of a number field, on the ideals deep enough for them to converge, and the inverse compositions they make there. It opens with a series whose terms tend to zero converging in the completion; the series of a valued field it reads are valued_series'. Legendre's bound (p − 1)·v_p(k!) < k and the orders of integers in the completion then give the orders of the terms: a power of x in the n-th ideal divided by an integer d has (p − 1)-scaled order at least that of the term, which bounds the terms of exp(x) and of log(1 + x). On the n-th ideal of a deep n, n(p − 1) > e with e the order of p, both series converge, exp taking the ideal into the principal units of depth n and log taking them back. The Cauchy product of two exponential series gives the addition law exp(x + y) = exp(x)·exp(y), and substituting one series into the other, rearranged as a triangular double series, gives log(exp(x)) = x and exp(log(a)) = a — together UltrametricSubstitution.

The open cards: DeepPrincipalUnits, exp and log as inverse equivariant isomorphisms between the n-th ideal and the principal units of depth n, follows from the ultrametric substitution and the leading-term bounds, the automorphisms fixing the rational coefficients; LocalHerbrand, the Herbrand quotients of a cyclic local extension, from a normal-basis lattice (galois_correspondence's CyclicNormalBasis) the logarithm sees inside the deep units, the valuation sequence and Hilbert 90; LocalNorm, the norm image of a cyclic local extension open of index e·f, from the norm of exp(x) being exp of the trace on a deep ideal and the local Herbrand quotient.

## Definitions

| Member | Statement |
|---|---|
| `AdicDeepDef` | `adic_deep`: field_ops(complex) → set(complex) → num → bool |
| `AdicPrincipalDef` | `adic_principal`: field_ops(complex) → set(complex) → num → set(complex) |

## Series in the completion

| Member | Statement |
|---|---|
| `NullSeriesConverges` | In the completion a series whose terms tend to zero converges, within the m-th ideal of its first term when its later terms lie there. |

## The orders of integers

| Member | Statement |
|---|---|
| `AdicIntegerOrder` | In the completion at P a positive integer m is nonzero of order e·v_p(m), p below P. |

## The orders of the terms

| Member | Statement |
|---|---|
| `QuotientTermOrder` | xⁱ/d for x in the n-th ideal and (p − 1)·v_p(d) < i is zero or has (p − 1)-scaled order at least (p − 1)·i·n − e(i − 1). |
| `DeepQuotientOrder` | On the n-th ideal of a deep n, x^(j+1)/d lies at depth n + ⌊j/(p−1)⌋ whenever (p − 1)·v_p(d) ≤ j. |
| `IntegerInverseOrder` | 1/d is nonzero of order −e·v_p(d) in the completion. |
| `ExponentialCoefficientOrder` | The image of 1/i! is zero or has (p − 1)·v ≥ −e(i − 1). |
| `LogarithmCoefficientOrder` | The image of (−1)^(i+1)/i is zero or has (p − 1)·v ≥ −e(i − 1). |
| `ExponentialTermOrder` | The exponential term xⁱ/i! (0 at i = 0) is zero or has (p − 1)·v ≥ (p − 1)·i·n − e(i − 1). |
| `LogarithmTermOrder` | The logarithm term at 1 + w is zero or has (p − 1)·v ≥ (p − 1)·i·n − e(i − 1). |

## Convergence on a deep ideal

| Member | Statement |
|---|---|
| `DeepPrimeBelow` | A deep depth is taken at a nonzero prime over a rational prime p with p − 1 > 0. |
| `DeepSeriesConverges` | A series whose degree-(j+1) term lies at depth n + ⌊j/q⌋ converges, within the n-th ideal of its first term. |
| `DeepExponentialTerms` | On a deep ideal the exponential's term x^(j+1)/(j+1)! lies at depth n + ⌊j/(p−1)⌋. |
| `DeepExponentialConverges` | On the n-th ideal of a deep n the exponential converges to a principal unit of depth n. |
| `DeepLogarithmTerms` | On a deep ideal the logarithm's term at 1 + x of degree j + 1 lies at depth n + ⌊j/(p−1)⌋. |
| `DeepLogarithmConverges` | At a principal unit of a deep depth n the logarithm converges to an element of the n-th ideal. |

## The addition law

| Member | Statement |
|---|---|
| `AdicCharacteristicZero` | The completion of a number field at a nonzero prime has characteristic zero. |
| `DeepExponentialIntegral` | On the n-th ideal of a deep n every term of the exponential has order at least 0. |
| `AdicExponentialAddition` | On a deep ideal, if exp(x) sums to a and exp(y) to b, then exp(x + y) sums to ab. |

## The inverse compositions

| Member | Statement |
|---|---|
| `SubstitutionOrders` | Inner terms with order bounds are integral, and the substitution's entries tend to zero uniformly when e < q·n. |
| `AdicLogarithmOfExponential` | On a deep ideal, if exp(x) sums to a then log(a) sums to x. |
| `AdicExponentialOfLogarithm` | At a deep principal unit a, if log(a) sums to z then exp(z) sums to a. |
| `UltrametricSubstitution` | In a complete discretely valued field with v(p) = e, the exponential addition law and both inverse compositions can be evaluated at depth m > e/(p−1). |

## Norm subgroups

| Member | Statement |
|---|---|
| `DeepPrincipalUnits` | With v(p) = e and n > e/(p−1), exponential and logarithm are inverse equivariant group isomorphisms between 𝔭ⁿ and 1 + 𝔭ⁿ in the completion. — card |
| `LocalHerbrand` | For a finite cyclic local extension the Herbrand quotient is one on units and the extension degree on the multiplicative group. The norm kernel is the image of σ−1. — card |
| `LocalNorm` | In a cyclic local extension the norm image is open, has index ef and contains all base units as unit norms in the unramified case. — card |
