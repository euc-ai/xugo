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
gamma factors are the chapter complex/gamma_factors. The integrals over
ℝⁿ are the chapter measure/euclidean_integral, the Mellin and line
integrals and their estimates complex/mellin_integral, and the unit
strip with its orbit representatives and transverse section the chapter
unit_theorem.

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

Choose an archimedean chart, a unit strip and an ideal-class section.
The unit strip meets each orbit of the unit log lattice once
(`unit_theorem.UnitStripOrbitRepresentative`) and fixes a transverse
section of positive finite measure
(`unit_theorem.UnitStripTransverseSection`), whose volume gives the
coefficient of the integrated zero modes
(`mellin_integral.ZeroModeLineIntegral`,
`euclidean_integral.RadialProductIntegral`). Each Mellin integral splits
at normalized radius one. The large-radius theta tail is entire by
exponential domination (`mellin_integral.HolomorphicMellinIntegral`,
`mellin_integral.HalfWeightedTailEntire`); below one, Poisson summation
and theta inversion (`ThetaInversionAtLogWidths`) turn the tail into the
dual ideal's tail at 1 − s, and summing it over a class section gives
the same class sum because trace duality permutes the ideal classes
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

## Ideal classes ([ideal_classes.go](ideal_classes.go))

| Member | Statement |
|---|---|
| `IdealClassMemberIff` | An invertible ideal lies in the class of another exactly when their classes are equal. |
| `IdealClassEqIffUnitMultiple` | Two invertible ideals have one class exactly when one is a unit multiple of the other. |
| `ClassSectionFiniteInvertible` | A class section is a finite set of invertible ideals. |
| `ClassSectionBijection` | A class section meets each ideal class exactly once: the class map is one to one on it and onto the classes of the invertible ideals. |
| `ClassSectionSum` | Sums over two class sections agree when the summands agree on members of one class. |
| `TraceDualIdealClass` | The trace dual sends ideals of one class to ideals of one class. |
| `TraceDualClassSection` | The trace duals of a class section form a class section. |
| `TraceDualInjectiveOnSection` | The trace dual is one-to-one on a class section. |
| `TraceDualOfMultiple` | For a nonzero a in K, a times the trace dual of aI is the trace dual of I. |

## Cards (cards.go)

| Member | Statement |
|---|---|
| `ZetaUnfold` | For Re s > 1 the theta Mellin integral over ideal classes and any unit fundamental domain equals the ideal Dirichlet series times its discriminant and archimedean factors. — card |
