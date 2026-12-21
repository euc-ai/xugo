# local_field_extension — the completion at a prime above, over the completion below

The completion of an extension E of a number field F at a prime W above a prime P, over the completion of F at P. It opens with the lift: the completion at P maps into the completion at W by a ring homomorphism extending F → E and multiplying orders by the ramification index e, built as limits of sequences of F, and the chosen lift is one. The residue degree comes next: the residue field at P is finite with N(P) elements, the residue field at W has degree f over it, and f integers of E lift a basis of the one over the other. The lifted residue representatives times the powers of a uniformizer then form a basis, every element of the completion at W being a unique series in them with coefficients in the completion at P, so the completion at W has degree e·f over the lift, and its valuation is the only one extending e times the order at P. It reads the completion of a number field at a prime from local_fields and field_completion, and the primes above P and their ramification and residue degrees from number_field_places; completion_product and local_decomposition_group build on it.

## Definitions

| Member | Statement |
|---|---|
| `AdicLiftDef` | `adic_lift`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (complex → complex) |
| `AdicTraceDef` | `adic_trace`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicNormDef` | `adic_norm`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicBaseDef` | `adic_base`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → set(complex) |
| `AdicGroupDef` | `adic_group`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → group_ops(permutation(complex)) |
| `AdicResidueBasisDef` | `adic_residue_basis`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (num → complex) → bool — u₀, …, u_{f−1} lie in 𝒪_W and lift a basis of the residue field at W over the one at P |
| `AdicDigitSeriesDef` | `adic_digit_series`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (num → complex) → complex → (num → num → complex) → complex — Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ |

## Members

| Member | Statement |
|---|---|
| `RelativeRamificationPositive` | [Proof](completion_lift.go) The relative ramification index of a prime W above P is positive. |
| `AdicMapIdeal` | An element of K maps into the n-th ideal of the completion exactly when it is zero or of order at least n. |
| `AdicMapOrder` | A nonzero element of K has a nonzero image in the completion, of its own order. |
| `AdicLiftBall` | An element of F whose image at P lies in the n-th ideal has its image at W in the n-th ideal. |
| `AdicLiftBallDifference` | Images at P differing by an element of the n-th ideal have images at W that do too. |
| `AdicLiftLimit` | Every point of the completion at P is a limit of a sequence of F whose images converge at W. |
| `AdicLiftLimitUnique` | Sequences of F with one limit at P have images with one limit at W. |
| `MappedAdicLimits` | Sums, differences and products pass to the limit through a ring homomorphism into a field with a valuation. |
| `AdicLiftExists` | The completion at P maps to the completion at W by a ring homomorphism extending F → E and multiplying orders by e(W/P). |
| `AdicLiftChosen` | The chosen lift is such a homomorphism. |
| `AdicLiftUnit` | The lift of a unit of the completion at P is a nonzero element of the completion at W whose order is e times the unit's. |
| `PrimeNormPower` | [Proof](completion_degree.go) A nonzero prime lies above a rational prime p, and its norm is p^f(P) with f(P) > 0. |
| `AdicResidueField` | The valuation ring of the completion is a commutative ring, its first ideal is maximal, and the residue field is finite with N(P) elements. |
| `AdicLiftIdeal` | The lift sends x into the n-th ideal at W exactly when x = 0 or n ≤ e·ord(x). |
| `AdicResidueDegree` | The residue field at W is finite of degree f(W/P) over the image of the residue field at P. |
| `AdicLiftIntegers` | The lift carries 𝒪_P into 𝒪_W and reads 𝔪_P off 𝔪_W. |
| `AdicResidueBasis` | f(W/P) integers of E whose images form a basis of the residue field at W over that at P, read in 𝒪_W. |
| `AdicResidueOrder` | A combination of the residue-basis lifts lies in the n-th ideal exactly when every lifted coefficient does. |
| `CompletionDegree` | For w above v, the completion embedding gives degree ef and multiplies orders by e. The absolute value extends uniquely to the specified completed extension. |
| `AdicResidueLeastOrder` | [Proof](completion_span.go) A residue combination with a nonzero lifted coefficient is nonzero, of order e times the least order of its coefficients. |
| `AdicDigitOrder` | A series Σⱼ(Σᵢλ(c(i,j))uᵢ)πʲ lies in the n-th ideal at W exactly when e·ord(c(i,j)) + j ≥ n for every nonzero coefficient. |
| `AdicSeriesLinear` | Series are linear in their coefficients, a single digit gives its term, and series lie in the completion at W. |
| `AdicSeriesScale` | The series of x·c is λ(x) times the series of c. |
| `AdicFiniteApproximation` | Every element of 𝒪_W is, to any precision, a series with coefficients in 𝒪_P. |
| `AdicSeriesDifference` | The series of c₁ − c₂ is the difference of the series. |
| `AdicIntegralSpan` | Every element of 𝒪_W is a series with coefficients in 𝒪_P. |
| `AdicSeriesUnique` | Two series agree only when their coefficients do. |
| `AdicSeriesSpan` | Every element of the completion at W is a series with coefficients in the completion at P. |
| `AdicSeriesPairs` | A series is the sum over digit–residue pairs of lifted coefficients times uᵢπʲ. |
| `AdicSeriesBasis` | The products uᵢπʲ are distinct and form a basis of the completion at W over the lift of the completion at P. |
| `AdicExtensionDegree` | The completion at W has degree e·f over the lift of the completion at P. |
| `AdicValuationNonnegative` | A valuation of the completion at W extending e·ord is nonnegative on 𝒪_W. |
| `AdicValuationUnique` | A valuation of the completion at W extending e·ord is the order at W. |
