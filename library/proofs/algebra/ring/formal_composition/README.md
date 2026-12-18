# formal_composition — coefficientwise substitution and inversion of formal series

Compose zero-constant series degree by degree. Identify factorial and alternating coefficients, then apply the binomial formula, the formal chain rule and comparison of constants.

## Definitions

| Member | Statement |
|---|---|
| `FormalLagrangeTermDef` | `formal_lagrange_term`: (num → real) → (num → real) → num → real |
| `SeriesExpTailDef` | `series_exp_tail`: num → real |
| `SeriesLogTailDef` | `series_log_tail`: num → real |
| `RationalSeriesLiftDef` | `rational_series_lift`: (num → real) → (num → num) → real — lifts any real sequence, rational or not, to a series in the one variable 0 |
| `FormalSeriesRingDef` | `formal_series_ring`: ring_ops(A) → set(num) → ring_ops((num → num) → A) |
| `FormalTruncationDef` | `formal_truncation`: ring_ops(A) → set(num) → num → ((num → num) → A) → (num → num) → A |
| `FormalComposeDef` | `formal_compose`: ring_ops(A) → set(num) → set(num) → ((num → num) → A) → (num → (num → num) → A) → (num → num) → A |

## Members

| Member | Statement |
|---|---|
| `FormalSeriesPolynomials` | A polynomial in the variables of I is a formal series in them. |
| `FormalSeriesMember` | A coefficient function is a formal series of I exactly when its coefficients lie in the carrier and vanish off the monomials of I. |
| `FormalSeriesMulIn` | The product of two formal series of I is one. |
| `FormalSeriesMulOne` | The one polynomial is a unit for the product of formal series. |
| `FormalSeriesCommRingOn` | The formal series of I over a commutative ring are a commutative ring. |
| `FormalSeriesInclusionHom` | For I ⊆ J the series of I sit among those of J, the inclusion a ring homomorphism. |
| `FormalSeriesConstHom` | The constants are a ring homomorphism into the series of J. |
| `FormalTruncationAgrees` | Up to its degree a truncation keeps the coefficients of a series. |
| `FormalTruncationTwice` | Truncating at d and then at a lower degree e is truncating at e. |
| `FormalTruncationAdd` | Truncation keeps sums. |
| `FormalTruncationConst` | Every truncation keeps a constant. |
| `FormalTruncationPolynomial` | Over finitely many variables the truncation of a series is a polynomial. |
| `FormalTruncationIn` | The truncation of a series is a series. |
| `FormalTruncationVar` | A truncation at a positive degree keeps a variable. |
| `FormalTruncationMul` | Up to degree d a product depends only on the factors' terms of degree at most d. |
| `FormalTruncationShift` | The terms of degree at most d of a variable times q are the variable times the terms of q below degree d. |
| `FormalSubstitutionTruncation` | Substituting series with zero constant term into a polynomial, the value agrees up to degree d with that of the polynomial's truncation at d. |
| `FormalComposeStable` | The composite's coefficient at a monomial is read off the truncation at any degree at least the monomial's. |
| `FormalComposeVar` | A variable composes to its series. |
| `FormalComposeTruncation` | Up to degree d the composite depends only on the terms of degree at most d. |
| `FormalComposeHom` | Substitution of series with zero constant term is a ring homomorphism from the series of I to those of J. |
| `FiniteVariableSeries` | Formal series in finitely many variables over a commutative ring admit coefficient convolution, variable extension, truncation and substitution by series with zero constant term. |
| `LagrangeTermPowers` | When g has no constant term, the Lagrange term of f and g at n is the n-th coefficient of Σ f(j)·gʲ. |
| `PowerEulerDerivative` | Over ℝ, n times the n-th coefficient of gʲ⁺¹ is j + 1 times the n-th coefficient of (i·g(i))·gʲ: the power rule for the Euler derivative read in ℝ's ring. |
| `SubstitutionEulerDerivative` | When g has no constant term, n times the n-th coefficient of Σ c(j)·gʲ is the n-th coefficient of (i·g(i))·Σ (j + 1)·c(j + 1)·gʲ. |
| `AlternatingPowersInverse` | Over ℝ, when g has no constant term, Σ (−1)ʲ·gʲ is the inverse of 1 + g, coefficient by coefficient: the ring inverse read in ℝ's ring. |
| `ExpTailEulerDerivative` | (j + 1) times the (j + 1)-th coefficient of exp(X) − 1 is 1/j!. |
| `ExpOfLogCoefficients` | The Lagrange term of exp(X) − 1 at log(1 + X) is 1 at degree 1 and 0 elsewhere. |
| `LogOfExpCoefficients` | The Lagrange term of log(1 + X) at exp(X) − 1 is 1 at degree 1 and 0 elsewhere. |
| `monomialOfOneVariable` | A monomial in the variable 0 alone is X₀ʲ, j its exponent at 0. |
| `liftMul` | The product of the lifts of two sequences is the lift of their convolution. |
| `liftIn` | The lift of a sequence valued in a subring S of ℝ is a series over S in the variable 0. |
| `liftAdd` | The sum of the lifts of two sequences is the lift of their sum. |
| `liftScale` | The constant c times the lift of a sequence is the lift of c times the sequence. |
| `liftVar` | The variable X₀ is the lift of the sequence that is 1 at degree 1 and 0 elsewhere. |
| `powerLift` | Substituting the lift of g for the variable 0 sends X₀ʲ to the lift of gʲ. |
| `termEval` | Substituting the lift of g for the variable 0 sends the term c·X₀ʲ to the lift of c·gʲ. |
| `truncationEval` | Substituting the lift of g into the lift of f truncated at degree d gives the lift of Σ_{j ≤ d} f(j)·gʲ. |
| `ComposeLiftLagrange` | Over a subring of ℝ, the lift of f composed with the lift of g, g without constant term, is the lift of the Lagrange terms of f and g. |
| `FormalExpLog` | Over rational formal series exp(X)−1 and log(1+X) are inverse under composition in both orders. |
| `SeriesTailsRational` | The coefficients 1/i! of exp(X) − 1 and (−1)ⁱ⁺¹/i of log(1 + X) are rational. |
| `RationalPowerLowTerms` | In a field of characteristic zero, for rational g with g(0) = 0, the k-th convolution power of g(i)·xⁱ vanishes below degree k. |
| `RationalLagrangeColumn` | In a field of characteristic zero, for rational f and g with g(0) = 0, the sum over k ≤ m of f(k) times the k-th convolution power of g(i)·xⁱ at degree m is the image of the Lagrange term of f and g at m, times xᵐ. |
