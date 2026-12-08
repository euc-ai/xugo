// forms_common_zero.go — r ≤ n forms of positive degree in the variables up
// to n have a common nontrivial zero over an algebraically closed field: the
// ideal they generate lies in a prime missing a variable, whose generic point
// is a common zero, and the zero descends to the field.

package quasi_closed_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_system_descent"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/scheme/projective_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/projective_generic_point"
	"github.com/euc-ai/xugo/library/registry"
)

// FormsCommonZero — over an algebraically closed field M, r ≤ n forms of
// positive degree in the variables up to n have a common zero with a nonzero
// coordinate. The ideal of the forms lies in a prime p missing a variable Xᵢ
// (projective_curve.FormsPrimeMissingVariable), the generic point of p
// normalized at i is a common zero in the fraction field of the quotient
// (projective_generic_point.PrimeIdealGenericPoint), and that zero descends
// to M (polynomial_system_descent.NonzeroSolutionDescent).
var FormsCommonZero = formsCommonZeroThm{family.Add(registry.ProofEntry{
	Name: "FormsCommonZero",
	Key:  "prop_8a52db04a1fc8d9",
	Reading: "The variables are 0, …, n, one more than n, so r ≤ n says there are more " +
		"variables than forms. Each degree is positive: a nonzero constant is a form of " +
		"degree zero with no zero at all. With no forms, r = 0, any nonzero point serves. " +
		"The coordinates of x beyond n are not read. With as many forms as variables the " +
		"statement fails, the variables themselves having only the trivial common zero.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀n r:num. ∀P:(num → (num → num) → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"r ≤ n",
			"∀j:num. j < r ⇒ (∃d:num. 0 < d ∧ homogeneous_polynomial(field_ring(M), n, d, P(j)))",
		},
		Conclusion: "∃x:(num → A). " +
			"    (∀i:num. i ≤ n ⇒ x(i) ∈ M.carrier) ∧ " +
			"    (∃i:num. i ≤ n ∧ x(i) ≠ M.zero) ∧ " +
			"    (∀j:num. j < r ⇒ polynomial_value(field_ring(M), P(j), x) = M.zero)",
		Abbrev: Abbrev{
			{Name: "polynomials", Text: "polynomial_algebra_ring(field_ring(M), {v:num | v ≤ n})"},
			{Name: "fractions", Text: "fraction_field_record(ideal_quotient_ring(«polynomials», p))"},
		},
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			n, r *Expr[Nat],
			P *Arrow2[Nat, Fun[Nat, Nat], A],
			closed, fewer, forms Fact,
		) {
			type polynomial = Fun[Fun[Nat, Nat], A]
			type fraction = Set[Prod[Set[polynomial], Set[polynomial]]]
			ring := a.TermAs[RingOps[A]]("field_ring(M)")
			commutative := a.Have(
				"M's ring is commutative",
				"comm_ring_on(field_ring(M))",
				By(field.RingOn.Read(M)))
			i, p, prime := a.Unpack2As[Nat, Set[polynomial]](
				GroupPremises(fewer, forms, projective_curve.FormsPrimeMissingVariable.Read(M).At(n, r, P)),
				"i", "p")
			parts := a.Conjuncts(
				prime,
				"i is at most n",
				"p is a prime ideal of the polynomials",
				"which holds the forms",
				"and misses Xᵢ")
			generic := a.Conjuncts(
				GroupPremises(
					parts[1], parts[0], parts[3],
					projective_generic_point.PrimeIdealGenericPoint.Read(commutative).At(n, i, p)),
				"the fractions of the quotient by p form a field",
				"in which p has a generic point normalized at i")
			σ, y, point := a.Unpack2As[Fun[A, fraction], Fun[Nat, fraction]](generic[1], "σ", "y")
			pointParts := a.Conjuncts(
				point,
				"σ maps M into the fractions",
				"y is a point of the fractions",
				"one at i",
				"a variable vanishes there exactly when p holds it",
				"zero past n",
				"and a form vanishes there exactly when p holds it")
			polynomialForms := a.Have(
				"the forms are polynomials in the variables up to n",
				"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(M), {v:num | v ≤ n})",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					d, form := b.ObtainAs[Nat](
						"P(j) is a form of some positive degree d",
						"∃d:num. 0 < d ∧ homogeneous_polynomial(field_ring(M), n, d, P(j))",
						By(forms.At(j), below))
					b.Show(
						"a form is a polynomial",
						By(
							commutative,
							form,
							homogeneous_polynomial.FormPolynomial.At(ring, n, d, b.TermAs[polynomial]("P(j)"))))
				}))
			inPrime := a.Have(
				"p holds the forms",
				"∀j:num. j < r ⇒ P(j) ∈ p",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"p holds the image of P",
						BySets(below, parts[2]))
				}))
			zeros := a.Have(
				"the forms vanish at y, p holding them",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < r",
					},
					Conclusion: "polynomial_algebra_eval(field_ring(M), field_ring(«fractions»), σ, y, P(j)) = " +
						"«fractions».zero",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"a form in p vanishes at the generic point",
						By(forms.At(j), below, inPrime.At(j), pointParts[5].At(b.TermAs[polynomial]("P(j)"))))
				}))
			closedOn := a.Have(
				"M is an algebraically closed field",
				"algebraically_closed_field_on(M)",
				By(M, closed, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(a.TermAs[FieldOps[A]]("M"))))
			a.Show(
				"so the zero y descends to a common zero in M with a nonzero coordinate",
				By(
					closedOn,
					generic[0],
					pointParts[0],
					parts[0],
					pointParts[1],
					pointParts[2],
					pointParts[4],
					polynomialForms,
					zeros,
					polynomial_system_descent.NonzeroSolutionDescent.At(
						a.TermAs[FieldOps[A]]("M"), a.TermAs[FieldOps[fraction]]("«fractions»"), σ, n, r, i, P, y)))
		}),
})}
