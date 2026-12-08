package algebraic_element

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialImageSpecializations — one polynomial in the coefficients of
// the base represents the given element under every specialization of t.
var PolynomialImageSpecializations = polynomialImageSpecializationsThm{family.Add(registry.ProofEntry{
	Name: "PolynomialImageSpecializations",
	Key:  "prop_c4d2d52ca459d46f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "B", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "K", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "eval", Text: "polynomial_eval(L.add,L.zero,L.mul,L.one)"},
		},
		Binders:    "∀L:field_on(A). ∀k:set(A). ∀t b:A.",
		Hypotheses: []string{"subfield(L,k)", "t ∈ L.carrier", "b ∈ «line»"},
		Conclusion: "∃p:(num → A). " +
			"    polynomial_over(L.zero,k,p) ∧ " +
			"    «eval»(p,t)=b ∧ " +
			"    (∀c:A. ∀v:(A → A). " +
			"        c ∈ k ∧ ring_homomorphism(«B»,«K»,v) ∧ (∀x:A. x ∈ k ⇒ v(x)=x) ∧ v(t)=c ⇒ " +
			"        v(b)=«eval»(p,c))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k *Expr[Set[A]],
		t, b *Expr[A],
		sub, inside, value Fact,
	) {
		l := a.TermAs[FieldOps[A]]("L")
		B := a.TermAs[module_record.RingOps[A]]("«B»")
		K := a.TermAs[module_record.RingOps[A]]("«K»")
		line := a.TermAs[Set[A]]("«line»")
		poly := a.Have(
			"the scalars and t belong to the line",
			"k ⊆ «line» ∧ t ∈ «line»",
			By(L, sub, inside, PolynomialImageRing.At(l, k, t)))
		p, rep := a.ObtainAs[Fun[Nat, A]](
			"choose a polynomial representing b on the line",
			"∃p:(num → A). polynomial_over(L.zero,k,p) ∧ «eval»(p,t)=b",
			BySets(value, PolynomialImageDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"), k, t)),
			Named("p"))
		over := a.Have(
			"the representing polynomial is over the coordinate ring",
			"polynomial_over(L.zero,«line»,p)",
			By(poly, rep, polynomial.PolynomialOverMono.At(a.TermAs[A]("L.zero"), k, line, p)))
		a.Take(p)
		test := a.Have(
			"every specialization evaluates the same polynomial at c",
			Statement{
				Binders: "∀c:A. ∀v:(A → A).",
				Hypotheses: []string{
					"c ∈ k",
					"ring_homomorphism(«B», «K», v)",
					"∀x:A. x ∈ k ⇒ v(x) = x",
					"v(t) = c",
				},
				Conclusion: "v(b) = «eval»(p, c)",
			},
			Derive(func(d *Argument) {
				d.FixAs[A]("c")
				v := d.FixAs[Fun[A, A]]("v")
				data := d.Assume()
				coeff := d.Have(
					"the coefficients lie in the base field",
					"∀j:num. p(j) ∈ k",
					By(rep, polynomial.PolynomialOverDef.At(a.TermAs[A]("L.zero"), k, p)))
				same := d.Have(
					"the specialization fixes every coefficient",
					"(λj:num. v(p(j)))=p",
					Derive(func(e *Argument) {
						e.Do(Funext())
						j := e.FixAs[Nat]("j")
						e.Show(
							"the coefficient is fixed",
							By(data, coeff.At(j)))
					}))
				natural := d.Have(
					"the specialization commutes with polynomial evaluation",
					"v(«eval»(p,t))=«eval»(λj:num. v(p(j)),v(t))",
					By(data, over, poly, polynomial_evaluation.EvalAlongHomomorphism.At(B, K, v, p, t)))
				d.Show(
					"substitute the specialized coordinate",
					By(data, rep, same, natural))
			}))
		a.Show(
			"the chosen expression presents b throughout the affine line",
			By(rep, test))
	}),
})}
