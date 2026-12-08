package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineParameterEnvironment — regular functions at the free coordinates
// and a fixed scalar assignment at all later coordinates form one sequence
// of chart functions. At any regular point of chart zero the later
// evaluations are those scalars and the whole environment is residue-field
// valued.
var AffineParameterEnvironment = affineParameterEnvironmentThm{family.Add(registry.ProofEntry{
	Name: "AffineParameterEnvironment",
	Key:  "prop_b7536e4dce520e97",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "chartRing", Text: "restrict_ring(field_ring(L),A₀)"},
	}, Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀r:num. ∀ξ σ:(num→A).",
		Hypotheses: []string{"curve_over_line(L,k,t,A₀,A₁,A₀₁)", "∀j:num. j<r ⇒ ξ(j)∈A₀", "∀j:num. σ(j)∈k"},
		Conclusion: "∃η:(num→A). " +
			"    (∀j:num. η(j)∈A₀) ∧ " +
			"    (∀P:prod(set(A),set(A)). " +
			"        biaffine_regular_point(field_ring(L),k,A₀,A₁,A₀₁,P) ∧ fst(P)≠A₀ ⇒ " +
			"        (∀j:num. «rpEvaluation»(P,η(j))∈k) ∧ " +
			"        (∀j:num. j<r ⇒ «rpEvaluation»(P,η(j))=«rpEvaluation»(P,ξ(j))) ∧ " +
			"        (∀j:num. r≤j ⇒ «rpEvaluation»(P,η(j))=σ(j)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		r *Expr[Nat],
		ξ, σ *Arrow[Nat, A],
		curve, coords, values Fact,
	) {
		type pt = Prod[Set[A], Set[A]]
		l := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[mr.RingOps[A]]("field_ring(L)")
		T := a.TermAs[mr.RingOps[A]]("«chartRing»")
		K := a.TermAs[mr.RingOps[A]]("«rpScalars»")
		def := a.Let("η", a.Term("λj:num. COND(j<r,ξ(j),σ(j))"))
		eta := a.TermAs[Fun[Nat, A]]("η")
		sub := a.Have(
			"constants are elements of the first chart",
			"k⊆A₀",
			BySets(L, curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		where := a.Have(
			"the prefix consists of the chart functions and the rest are the chosen scalars",
			"(∀j:num. j<r ⇒ η(j)=ξ(j)) ∧ (∀j:num. r≤j ⇒ η(j)=σ(j))",
			Derive(func(b *Argument) {
				pre := b.Have(
					"read a chart function in the prefix",
					"∀j:num. j<r ⇒ η(j)=ξ(j)",
					By(def))
				tail := b.Have(
					"read a constant at a later address",
					"∀j:num. r≤j ⇒ η(j)=σ(j)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						late := c.Assume()
						out := c.Have(
							"the address lies beyond the prefix",
							"¬(j<r)",
							ByArith(late))
						c.Show(
							"the assignment selects the constant",
							By(def, out))
					}))
				b.Show(
					"record both ranges",
					By(pre, tail))
			}))
		rows := a.Conjuncts(
			where,
			"prefix entries are the specified functions",
			"later entries are the chosen constants")
		inside := a.Have(
			"every selected entry belongs to the first chart",
			"∀j:num. η(j)∈A₀",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j<r"))
				b.When(
					"the prefix entry is a chart function",
					func(c *Argument, early Fact) {
						c.Show(
							"use the given chart coordinate",
							By(early, coords.At(j), rows[0].At(j)))
					})
				b.Otherwise(
					"the other entry is a scalar",
					func(c *Argument, out Fact) {
						late := c.Have(
							"the prefix is exhausted",
							"r≤j",
							ByArith(out))
						c.Show(
							"a constant lies in the chart",
							BySets(late, sub, values.At(j), rows[1].At(j)))
					})
			}))
		sampled := a.Have(
			"the evaluation at a regular first-chart point realizes the prescribed assignment",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)",
					"fst(P) ≠ A₀",
				},
				Conclusion: "(∀j:num. «rpEvaluation»(P, η(j)) ∈ k) ∧ " +
					"(∀j:num. j < r ⇒ «rpEvaluation»(P, η(j)) = «rpEvaluation»(P, ξ(j))) ∧ " +
					"(∀j:num. r ≤ j ⇒ «rpEvaluation»(P, η(j)) = σ(j))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[pt]("P")
				point := b.Assume()
				ev := b.TermAs[Fun[A, A]]("«rpEvaluation»(P)")
				action := b.Have(
					"the point evaluation maps the chart to the constants and fixes them",
					"ring_homomorphism(«chartRing»,«rpScalars»,«rpEvaluation»(P)) ∧ "+
						"(∀c:A. c∈k ⇒ «rpEvaluation»(P,c)=c)",
					By(L, curve, point, At(AffineChartResidue, l, k, A0, A1, A01, t, P)))
				total := b.Have(
					"the evaluated chart elements all lie in the residue field",
					"∀j:num. «rpEvaluation»(P,η(j))∈k",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"apply the residue homomorphism to this entry",
							By(
								action,
								inside.At(j),
								mr.RestrictRingDef.At(R, A0),
								mr.RestrictRingDef.At(R, k),
								rh.MapIn.At(T, K, ev, c.TermAs[A]("η(j)"))))
					}))
				free := b.Have(
					"the free addresses keep the chart evaluations",
					"∀j:num. j<r ⇒ «rpEvaluation»(P,η(j))=«rpEvaluation»(P,ξ(j))",
					b.ForEach(func(j *Expr[Nat]) Action { return By(rows[0].At(j)) }))
				fixed := b.Have(
					"the other addresses evaluate to the original scalar",
					"∀j:num. r≤j ⇒ «rpEvaluation»(P,η(j))=σ(j)",
					b.ForEach(func(j *Expr[Nat]) Action { return By(action, rows[1].At(j), values.At(j)) }))
				b.Show(
					"these statements describe the full evaluation environment",
					By(total, free, fixed))
			}))
		a.Take(eta)
		a.Show(
			"use the same sequence of chart functions at every point",
			By(inside, sampled))
	}),
})}
