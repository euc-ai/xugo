# ring_formula_combinators — definable predicates over a field, and the formulas that build them

A predicate on the environments over a field is definable above a slot n, on a class V of environments, when for every slot c from n on one ring formula, its parameters fixed in a block starting at c, tests the predicate on every field-valued environment of V that carries those parameters (`ring_definable(F, n, V, P)`; the class of all environments is `λρ. ⊤`). Letting the parameter block start anywhere above n is what lets two definitions be conjoined: the second formula's block follows the first's. Definable predicates are closed under agreement on the class, under conjunction — the second conjunct need only be tested where the first holds — and under finite conjunction; where a finite polynomial system vanishes is definable, and so is the projection of a definable predicate along its coordinate block with some coordinates pinned to earlier slots. Below the laws stand the two derived formulas everything is built from, the true formula and the equation of two polynomials, and beside them the bounded polynomial rows: one formula saying that a row equation of polynomials has witnesses of bounded degree.

## The derived formulas

| Member | Statement |
|---|---|
| `ringTrueFormulaDef` | The true formula is the atom of the zero polynomial. |
| `ringEqualityFormulaDef` | Equality of two polynomial expressions is one difference atom. |
| `RingTrueFormulaSupport` | The true formula is a well-formed atom with no free variables. |
| `RingTrueFormulaHolds` | The true formula holds in every field at every environment. |
| `RingEqualityFormulaSupport` | The equation between two integer polynomials is a well-formed atom whose variables are among theirs. |
| `RingEqualityFormulaEval` | Over a field, the equation of two integer polynomials holds exactly when they take one value. |

## Definable predicates

| Member | Statement |
|---|---|
| `RingDefinableDef` | A predicate is definable above slot n on a class V when, for every slot from n on, one formula with its parameters in a block there tests it on V. |
| `DefinableCongruence` | A predicate that agrees on V with a definable one is definable on V. |
| `DefinableGuardedConjunction` | If P is definable on V and Q is definable where P holds, P ∧ Q is definable on V. |
| `DefinableFiniteConjunction` | The conjunction of finitely many predicates definable on V is definable on V. |
| `DefinableConjunction` | The conjunction of two predicates definable on V is definable on V. |
| `DefinableNegation` | The negation of a predicate definable on V is definable on V. |
| `DefinableNonzeroCoordinate` | That some coordinate of the decoded block at a slot of a finite set is nonzero is definable above the block. |
| `DefinableZeroSet` | Where a finite polynomial system vanishes at the coordinate block is definable above that block. |
| `DefinablePinnedProjection` | Projecting the coordinate block out of a definable predicate, some coordinates pinned to earlier slots, leaves it definable. |
| `GuardedPinnedProjection` | The legal tuples of a finite system meeting a condition definable on them, projected with pinned coordinates, are definable above the coordinates. |

`DefinablePinnedProjection` stands on three private steps: `pinnedCoordinateFormula` conjoins a formula with equations between named coordinates, `pinnedCoordinateProjection` quantifies a block of a formula keeping the pinned entries, and `decodedWitnessProjection` reads a witness of the quantified block as a field-valued tuple meeting the condition.

## Bounded polynomial rows

`QuantifiedPolynomialRows` turns a finite system of univariate polynomial rows wᵢ = Σ uⱼTⱼᵢ + qvᵢ into a well-formed field formula; each coefficient is an integer polynomial in the free or quantified variables, and a common cutoff for the finitely many row differences gives the finite list of coefficient tests. `ParametricBoundedRows` gives a field formula for a finite polynomial matrix with scalar parameter-polynomial coefficients and arbitrary finite row and column index sets; its one fixed assignment supplies every coefficient and its uniform bound controls the unknown column weights and residuals.

Between them stand private steps: `quantifiedCoefficientEquations` (a rectangular family of integer polynomial equations under one existential block), `polynomialWitnessSlots` (quantified variables as the coefficients of a bounded polynomial), `packPolynomialWitnesses` (two bounded families of polynomials read from one tuple), `boundedPolynomialRowFormula` (solvability of the rows with bounded witnesses) and `reindexWitnessRows` (rows enumerated by an initial segment).
