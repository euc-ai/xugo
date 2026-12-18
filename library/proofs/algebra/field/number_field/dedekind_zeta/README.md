# dedekind_zeta — Dedekind zeta functions and reflection across the critical line

The chapter proves what the functional equation of the Dedekind zeta
function asks of the theta series of an ideal. For an invertible
fractional ideal I of a number field, Minkowski coordinates carry I and
its trace dual one-to-one onto the lattices of a real matrix M and of
its dual matrix, so the theta series of I at widths t is a Gaussian
series over a lattice. Poisson summation over that lattice and its dual
lattice inverts the widths and passes to the dual ideal, the covolume of
I and the product of the widths standing as the factor; multiplication
by a unit permutes I, so scaling the widths by the unit's absolute
values leaves the series unchanged; and with the widths bounded below
and scaled by a ≥ 1, the series exceeds 1 by at most C·exp(−d a²). The
gamma factors are the chapter complex/gamma_factors.

The lattice side is stated for a real matrix. The ideal side reads the
ideal in coordinates and assembles `IdealTheta`. The Mellin unfolding
identifies the theta integral with the completed Dirichlet series.
The functional equation splits the theta integral at normalized
radius one. Poisson summation converts the small-radius contribution into
a second tail at 1 − s. The two zero modes give a pole term whose residue
at one is positive. The resulting reflection is used by
`DedekindContinuation`: the completion factors have entire reciprocals
(`CompletionFactorReciprocal`), so removing them and multiplying by s − 1
gives an entire regularization (`HostZetaRegularization`), and transport of
ideal norms identifies the series across isomorphic complex hosts.

## Definitions

| Member | Statement |
|---|---|
| `NfThetaDef` | `nf_theta`: field_ops(complex) → set(complex) → ((complex → complex) → real) → complex |
| `NfCompletionFactorDef` | `nf_completion_factor`: field_ops(complex) → complex → complex |
| `NfDirichletDef` | `nf_dirichlet`: field_ops(A) → complex → complex |
| `NfContinuationDef` | `nf_continuation`: field_ops(A) → (complex → complex) → bool |
| `DedekindRegularDef` | `dedekind_regular`: field_ops(A) → (complex → complex) |
| `DedekindZetaDef` | `dedekind_zeta`: field_ops(A) → complex → complex |
| `NfOrbitMellinDef` | `nf_orbit_mellin`: field_ops(complex) → complex → complex → complex |
| `NfClassSectionDef` | `nf_class_section`: field_ops(complex) → set(set(complex)) → bool |
| `NfThetaIntegrandDef` | `nf_theta_integrand`: field_ops(complex) → num → (num → complex → complex) → set(num → real) → complex → set(complex) → (num → real) → complex |

## The theta series of an ideal (ideal_theta.go)

A theta series reindexed by coordinates is a Gaussian series; an ideal with an integer basis and a dual basis is, in coordinates whose dot product is the trace, the lattice of its basis; applied to an ideal and to its dual, this gives the ideal's coordinates; and with the unit invariance these assemble IdealTheta.

| Member | Statement |
|---|---|
| `ThetaLatticeSum` | A theta series reindexed by coordinates onto a set of vectors is the series of exp(−πE) there. |
| `IdealBasisLattice` | Coordinates whose dot product is the trace carry an ideal with an integer basis and a dual basis one-to-one onto the lattice of the basis, and its theta series is the Gaussian series there. |
| `IdealCoordinates` | An ideal and its trace dual as the lattice of a matrix and of its dual matrix, with weights, volume, and theta series as the lattice theta series of the two matrices. |
| `ThetaUnitInvariant` | Scaling each width of an ideal's theta series by ∣u(a)∣ for a unit a leaves the series unchanged. |
| `IdealTheta` | The theta series of an ideal, times its covolume and the product of its widths, is the trace dual's series at the inverse widths; scaling the widths by a unit leaves it unchanged, and scaled by a ≥ 1 from widths at least δ it exceeds 1 by at most C·exp(−d a²). |
| `ThetaScaledIdeal` | The theta series of aI, for a nonzero a in K, is the series of I with each width scaled by ∣u(a)∣. |
| `ThetaDependsOnArchWidths` | The theta series of an ideal depends on its widths only at the archimedean places. |
| `ThetaInversionAtLogWidths` | At widths e^x the normalized scales of an ideal and its dual are reciprocal, and theta inversion passes to the dual at e^(−x). |

## The functional equation (functional_equation.go)

Choose an archimedean chart, a unit strip and an ideal-class section. The
unit strip meets each orbit of the unit log lattice once
(`UnitStripOrbitRepresentative`) and fixes a transverse section of positive
finite measure (`UnitStripTransverseSection`), whose volume gives the
coefficient of the integrated zero modes (`ZeroModeLineIntegral`,
`RadialProductIntegral`). Each Mellin integral splits at normalized radius
one. The large-radius theta tail is entire by exponential domination
(`HolomorphicMellinIntegral`, `HalfWeightedTailEntire`); below one, Poisson
summation and theta inversion (`ThetaInversionAtLogWidths`) turn the tail
into the dual ideal's tail at 1 − s, and summing it over a class section
gives the same class sum because trace duality permutes the ideal classes
(`TraceDualClassSection`, `ClassSectionSum`). Unfolding on Re s > 1
identifies the completed Dirichlet series (`ZetaUnfold`).

| Member | Statement |
|---|---|
| `ZetaFunctionalEquation` | Multiplying the completed Dedekind zeta function by s(s − 1) extends it to an entire function invariant under s ↦ 1 − s and nonzero at zero and one. |

## Continuation of the ideal series (continuation.go)

| Member | Statement |
|---|---|
| `EntireHalfPlaneAgreement` | Two entire functions that agree on Re s > 1 agree everywhere. |
| `GammaModelReciprocals` | A gamma factor with a nonzero scale, and its product with s, have entire reciprocal extensions from Re s > 0. |
| `EntireProductReciprocals` | Entire reciprocals for finitely many factors give an entire reciprocal for their product. |
| `ArchimedeanReciprocals` | The scaled gamma formulas give both reciprocal extensions for each real or complex archimedean factor. |
| `CompletionFactorReciprocal` | The product of s and the Dedekind completion factor has an entire reciprocal extension from Re s > 0. |
| `HostZetaRegularization` | Removing the completion factors gives an entire regularization on a complex host that is nonzero at one and reflects zeros from Re s > 0. |
| `IdealNormFibres` | Nonzero integral ideals have positive norm, and each norm fibre is the finite set of ideals of that norm. |
| `DedekindContinuation` | The unique entire regularization is nonzero at one. It gives both series expressions to the right of one, reflects zeros in the open strip, and yields the same zeta function on isomorphic complex hosts. |

## Ideal classes and the unit log lattice ([ideal_classes.go](ideal_classes.go), [unit_log_lattice.go](unit_log_lattice.go))

| Member | Statement |
|---|---|
| `IdealClassMemberIff` | An invertible ideal lies in the class of another exactly when their classes are equal. |
| `IdealClassEqIffUnitMultiple` | Two invertible ideals have one class exactly when one is a unit multiple of the other. |
| `ClassSectionBijection` | A class section meets each ideal class exactly once: the class map is one to one on it and onto the classes of the invertible ideals. |
| `ClassSectionSum` | Sums over two class sections agree when the summands agree on members of one class. |
| `TraceDualIdealClass` | The trace dual sends ideals of one class to ideals of one class. |
| `TraceDualClassSection` | The trace duals of a class section form a class section. |
| `TraceDualInjectiveOnSection` | The trace dual is one-to-one on a class section. |
| `TraceDualOfMultiple` | For a nonzero a in K, a times the trace dual of aI is the trace dual of I. |
| `ArchChartWeightedSum` | An archimedean chart enumerates the places one to one, and a weighted sum over the places is the sum over the chart's indices. |
| `ArchChartTransition` | Two archimedean charts differ by a permutation of the indices, with inverses composing as expected. |
| `ArchChartPositive` | An archimedean chart lists at least one place, and the weights of the places it lists have a positive sum. |
| `UnitStripReflection` | The reflection of a unit strip is a unit strip for the same chart. |
| `UnitLogShiftsCountable` | The logarithmic shifts of the units are countably many. |
| `UnitLogShiftQuotient` | For units a and b, a·b⁻¹ is a unit whose logarithmic shift is that of a minus that of b. |
| `UnitLogShiftNegative` | A logarithmic unit shift is padded, and its negative is the shift of the inverse unit. |
| `UnitStripOrbitRepresentative` | A unit strip meets the orbit of each point of ℝⁿ under the unit shifts exactly once. |
| `UnitStripTransverseSection` | [Proof](transverse_section.go) The transverse section of a unit strip is Borel of finite positive measure and detects membership in the strip. |

## Integrals over ℝⁿ ([euclidean_integrals.go](euclidean_integrals.go), [radial_coordinates.go](radial_coordinates.go), [complex_measurable.go](complex_measurable.go))

| Member | Statement |
|---|---|
| `CountablePartitionIntegral` | Over a countable measurable partition of where an integrable h is nonzero, the pieces' integrals sum to the integral of h. |
| `TranslatedFundamentalDomainIntegral` | Two fundamental domains of ℝⁿ for countably many translations carry the same integral of a periodic function. |
| `FundamentalDomainPullback` | An equivariant map pulls a set meeting every orbit of one translation set exactly once back to such a set for another. |
| `PeriodicMeasurableFromDomain` | A function on ℝⁿ periodic under countably many translations is measurable once its cut to a Borel set meeting every orbit is. |
| `AffinePreimageBorel` | The coordinatewise affine map x ↦ k·x + a pulls Borel sets of ℝⁿ back to Borel sets. |
| `PermutedAffineMeasurable` | Permuting the coordinates of ℝⁿ, scaling them and translating by a padded vector is a Borel measurable map of ℝⁿ. |
| `TranslatePreimagesBorel` | Translating ℝⁿ by a padded vector, either way, pulls Borel sets back to Borel sets. |
| `AffineFormMeasurable` | An affine form b + Σ m(j)·x(j) on ℝⁿ is Borel measurable, and the region where it is nonnegative is a Borel set. |
| `GaussianIntegrableEuclidean` | The Gaussian exp(−π∣x∣²) is integrable on ℝⁿ. |
| `OrthogonalChangeOfVariables` | An orthogonal affine change of variables of ℝⁿ preserves complex integrability and the integral. |
| `SignedPermutationOrthogonal` | The matrix with entry k at (p(j), j), for p one-to-one from the first n indices into themselves and k² = 1, is orthogonal. |
| `SignedPermutationChangeOfVariables` | A signed coordinate permutation followed by a translation preserves complex integrability and the integral on ℝⁿ. |
| `NegationChangeOfVariables` | The reflection x ↦ −x of ℝⁿ preserves complex integrability and the integral. |
| `CoveringTranslatesPositiveMeasure` | A Borel set of finite measure whose countably many translates cover ℝᵏ has positive measure. |
| `FirstRowMatrixDeterminant` | The matrix with first row m and identity rows below, and its transpose, have determinant m(0). |
| `FirstRowMatrixAction` | That matrix sends x to the weighted sum in coordinate 0 and keeps the other coordinates; its transpose spreads x(0) by the weights. |
| `RadialProductIntegral` | Integrating g at the radial coordinate times h at the transverse coordinates over ℝ^{k+1} gives ∫g·∫h over the total weight. |
| `ComplexMeasurableRealCompose` | A Borel measurable complex function of the line composed with a real measurable function is complex measurable. |
| `ComplexMeasurableAfterMap` | A complex measurable function after a measurable map is complex measurable. |
| `ComplexMeasurableExponentialOfReal` | A real measurable r is complex measurable, and so is exp(r·s) for every complex s. |
| `ComplexMeasurableOnEvent` | Cutting a complex measurable function down to a measurable set, zero off it, keeps it measurable. |
| `CountableCoverMeasurable` | A map agreeing with a measurable map on each set of a countable measurable cover is measurable. |
| `ComplexMeasurableCoverPullback` | A function equal on each set of a countable measurable cover to a complex measurable function read through a measurable map is complex measurable. |

## Mellin integrals, line integrals and estimates ([mellin_integral.go](mellin_integral.go), [line_integrals.go](line_integrals.go), [estimates.go](estimates.go), [complex_algebra.go](complex_algebra.go))

| Member | Statement |
|---|---|
| `MellinKernelDerivative` | The Mellin kernel a·q^s has derivative a·q^s·log q, with the moduli summing to ∣a∣·exp(Re s·log q)·(1 + ∣log q∣). |
| `HolomorphicMellinIntegral` | A Mellin integral of a(x)·q(x)^s with integrable majorants for every exponent is entire. |
| `EntireExponentialMellinIntegral` | If r ≥ 0 wherever a ≠ 0 and every exponential weight of a has an integrable majorant, the integral of a(x)·exp(r(x)·s) is defined for every s and is entire. |
| `HalfWeightedTailEntire` | Halving the radial tail's weight where the radius vanishes keeps it integrable with an entire Mellin integral. |
| `ComplexIntegralSub` | The integral over [a, b] of a difference of complex functions with continuous parts is the difference of the integrals. |
| `ComplexExpIntervalIntegral` | For c ≠ 0, the integral of exp(t·c) over [a, b] is (exp(b·c) − exp(a·c))/c. |
| `ExpNegativeMultiplesTendToZero` | For re z > 0, exp(−n·z) tends to 0. |
| `ZeroModeLineIntegral` | For re z, re w > 0, the difference of the zero modes exp(t⁻z) − exp(t⁻w) is integrable on the line with integral 1/z − 1/w. |
| `WeightedSumUpperBound` | A nonnegatively weighted sum of values within R of x(v) is at most the total weight times x(v) + R. |
| `PolynomialMinusExponentialBounded` | A polynomial minus a positive multiple of exp(c r) is bounded above on r ≥ 0. |
| `DoubleExponentialDecayBound` | exp(−d·exp(c r))·exp(A r)·(1 + r) decays faster than any Gaussian on r ≥ 0. |
| `ExponentialDecayCauchyBound` | For a > 0, exp(−a·∣t∣) is at most (1 + 4/a²)/(1 + t²). |
| `ComplexAddPow` | The n-th power of x in the additive monoid of ℂ is n·x. |

## Cards (cards.go)

| Member | Statement |
|---|---|
| `ZetaUnfold` | For Re s > 1 the theta Mellin integral over ideal classes and a unit fundamental domain equals the ideal Dirichlet series times its discriminant and archimedean factors. — card |
