package algebraically_closed_quantifier_elimination

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// FormulaOnRationalPoints — equations in the values of coordinate functions
// are zero sets of single ring elements. Quantifier elimination transfers their
// finite-or-cofinite dichotomy to arbitrary formulas in the same coordinates.
var FormulaOnRationalPoints = formulaOnRationalPointsThm{family.Add(registry.ProofEntry{
	Name: "FormulaOnRationalPoints",
	Key:  "prop_fdf945f7e64552b2",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "env", Text: "λu:C. λn:num. π(u,ξ(n))"},
		},
		Binders: "∀F:field_ops(A). " +
			"∀S:ring_ops(B). " +
			"∀T:set(C). " +
			"∀π:(C → B → A). " +
			"∀ξ:(num → B). " +
			"∀φ:fo_formula((num → num) → int).",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"comm_ring_on(S)",
			"polynomial_formula_wf(φ)",
			"∀u:C. u ∈ T ⇒ ring_homomorphism(S,field_ring(F),π(u))",
			"∀n:num. ξ(n) ∈ S.carrier",
			"∀b:B. b ∈ S.carrier ⇒ finite_or_cofinite_in(T, λu:C. π(u,b)=F.zero)",
		},
		Conclusion: "finite_or_cofinite_in(T, λu:C. ring_formula_eval(F,«env»(u),φ))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		S *Expr[module_record.RingOps[B]],
		T *Expr[Set[C]],
		π *Arrow[C, Fun[B, A]],
		ξ *Arrow[Nat, B],
		φ *Expr[Formula[IntegerPolynomial]],
		closed, ring, wf, points, coords, zeros Fact,
	) {
		fr := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
		env := a.TermAs[Fun[C, Fun[Nat, A]]]("«env»")
		legal := a.Have(
			"all coordinate values lie in the closed field",
			"∀u:C. ∀n:num. u ∈ T ⇒ «env»(u,n) ∈ F.carrier",
			Derive(func(b *Argument) {
				u := b.FixAs[C]("u")
				n := b.FixAs[Nat]("n")
				pu := b.Assume()
				b.Show(
					"a point sends the coordinate to the target carrier",
					By(
						pu,
						points.At(u),
						coords.At(n),
						ring_homomorphism.MapIn.At(S, fr, b.TermAs[Fun[B, A]]("π(u)"), b.TermAs[B]("ξ(n)"))))
			}))
		atoms := a.Have(
			"each polynomial atom is the zero set of one ring element",
			Statement{
				Binders: "∀p:((num → num) → int).",
				Hypotheses: []string{
					"integer_polynomial(p)",
				},
				Conclusion: "finite_or_cofinite_in(T, λu:C. ring_formula_atom(F, p, «env»(u)))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[IntegerPolynomial]("p")
				poly := b.Assume()
				value := b.TermAs[B]("integer_polynomial_eval(S,ξ,p)")
				vars := b.TermAs[Set[Nat]]("integer_polynomial_vars(p)")
				allowed := b.Have(
					"the coordinates are valid on the variables of p",
					"fo_env_ok(S.carrier,integer_polynomial_vars(p),ξ)",
					By(coords, first_order.EnvOKDef.At(b.TermAs[Set[B]]("S.carrier"), vars, ξ)))
				inside := b.Have(
					"the polynomial is a chart function",
					"integer_polynomial_eval(S,ξ,p) ∈ S.carrier",
					By(poly, ring, allowed, polynomial_formula.EvaluationInCarrier.At(S, ξ, p)))
				same := b.Have(
					"the atom holds at a point exactly when the chart function vanishes",
					"∀u:C. u ∈ T ⇒ (ring_formula_atom(F,p,«env»(u)) ⇔ π(u,integer_polynomial_eval(S,ξ,p))=F.zero)",
					Derive(func(d *Argument) {
						u := d.FixAs[C]("u")
						h := d.Assume()
						atU := d.TermAs[Fun[B, A]]("π(u)")
						natural := d.Have(
							"evaluation commutes with the point homomorphism",
							"π(u,integer_polynomial_eval(S,ξ,p))=integer_polynomial_eval(field_ring(F),«env»(u),p)",
							By(h, points.At(u), poly, allowed, polynomial_formula.EvaluationNatural.At(S, fr, atU, ξ, p)))
						d.Show(
							"the atom tests precisely this field value",
							By(natural, ring_formula.RingFormulaAtomDef.At(F, p, d.TermAs[Fun[Nat, A]]("«env»(u)"))))
					}))
				b.Show(
					"the zero set has the asserted dichotomy, and the atom agrees with it on T",
					By(
						inside,
						same,
						zeros.At(value),
						finite_set.FiniteOrCofiniteCongruence.At(
							T,
							b.TermAs[Fun[C, Bool]]("λu:C. ring_formula_atom(F,p,«env»(u))"),
							b.TermAs[Fun[C, Bool]]("λu:C. π(u,integer_polynomial_eval(S,ξ,p))=F.zero"))))
			}))
		a.Show(
			"quantifier elimination gives the dichotomy for the formula",
			By(closed, wf, legal, atoms, At(FormulaFiniteOrCofinite, F, T, env, φ)))
	}),
})}
