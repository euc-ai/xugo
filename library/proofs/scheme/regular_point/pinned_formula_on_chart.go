package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	ns "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PinnedFormulaOnChart — a projected tuple condition whose free entries
// are evaluations of regular functions is represented on the first chart
// by a ring formula in regular coordinates, with its scalar parameters
// supplied by constant functions.
var PinnedFormulaOnChart = pinnedFormulaOnChartThm{family.Add(registry.ProofEntry{
	Name: "PinnedFormulaOnChart",
	Key:  "prop_2c620eeba4786af2",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "ev", Text: "regular_point_evaluation(field_ring(L),k,U,V)"},
		{Name: "aff", Text: "λp:prod(set(A),set(A)). " +
			"    biaffine_regular_point(field_ring(L),k,U,V,O,p) ∧ fst(p)≠U"},
		{Name: "allK", Text: "λu:(num→A). ∀j:num. u(j)∈k"},
		{Name: "agree", Text: "λu:(num→A). λv:(num→A). ∀j:num. j<n ⇒ u(j)=v(j)"},
		{Name: "env", Text: "λz:(num→A). λp:prod(set(A),set(A)). λi:num. «ev»(p,z(i))"},
		{Name: "pin", Text: "λu:(num→A). λρ:(num→A). ∀j:num. j∈J ⇒ u(j)=ρ(j)"},
		{Name: "cond", Text: "λp:prod(set(A),set(A)). ∃u:(num→A). " +
			"    «allK»(u) ∧ W(u) ∧ «pin»(u,«env»(ξ,p)) ∧ T₀(u)"},
	}, Binders: "∀L:field_on(A). " +
		"∀k U V O:set(A). " +
		"∀t:A. " +
		"∀n b:num. " +
		"∀J:set(num). " +
		"∀ξ σ:(num→A). " +
		"∀ψ:fo_formula((num→num)→int). " +
		"∀W T₀ D:((num→A)→bool).",
		Hypotheses: []string{
			"curve_over_line(L,k,t,U,V,O)",
			"∀j:num. j<n ⇒ ξ(j)∈U",
			"«allK»(σ)",
			"∀j:num. j∈J ⇒ j<n",
			"∀u v:(num→A). «allK»(u) ∧ «allK»(v) ∧ «agree»(v,u) ⇒ (W(u) ⇔ W(v))",
			"∀u:(num→A). «allK»(u) ∧ W(u) ⇒ (T₀(u) ⇔ ∃v:(num→A). «allK»(v) ∧ «agree»(v,u) ∧ D(v))",
			"∀η:(num→A). " +
				"    «allK»(η) ∧ (∀i:num. n≤i ∧ i<b ⇒ η(i)=σ(i)) ⇒ " +
				"    (ring_formula_eval(restrict_field(L,k),η,ψ) ⇔ " +
				"        ∃u:(num→A). «allK»(u) ∧ «pin»(u,η) ∧ (W(u) ∧ D(u)))",
		},
		Conclusion: "∃ζ:(num→A). " +
			"    (∀j:num. ζ(j)∈U) ∧ " +
			"    (∀p:prod(set(A),set(A)). " +
			"        «aff»(p) ⇒ («cond»(p) ⇔ ring_formula_eval(restrict_field(L,k),«env»(ζ,p),ψ)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, U, V, O *Expr[Set[A]],
		t *Expr[A],
		n, b *Expr[Nat],
		J *Expr[Set[Nat]],
		ξ, σ *Arrow[Nat, A],
		ψ *Expr[fo.Formula[IntegerPolynomial]],
		W, T0, D *Arrow[Fun[Nat, A], Bool],
		curve, coords, scalar, slots, loc, criterion, sem Fact,
	) {
		type env = Fun[Nat, A]
		type pt = Prod[Set[A], Set[A]]
		fieldOps := a.TermAs[FieldOps[A]]("L")
		zeta, row := a.ObtainAs[env](
			"extend the free chart functions by scalar parameters",
			"∃ζ:(num→A). "+
				"    (∀j:num. ζ(j)∈U) ∧ "+
				"    (∀p:prod(set(A),set(A)). "+
				"        «aff»(p) ⇒ "+
				"        «allK»(«env»(ζ,p)) ∧ "+
				"        (∀j:num. j<n ⇒ «env»(ζ,p,j)=«env»(ξ,p,j)) ∧ "+
				"        (∀j:num. n≤j ⇒ «env»(ζ,p,j)=σ(j)))",
			By(L, curve, coords, scalar, At(AffineParameterEnvironment, fieldOps, k, U, V, O, t, n, ξ, σ)),
			Named("ζ"))
		test := a.Have(
			"the chart evaluations supply both the parameters and the free values",
			Statement{
				Binders: "∀p:prod(set(A), set(A)).",
				Hypotheses: []string{
					"«aff»(p)",
				},
				Conclusion: "«cond»(p) ⇔ ring_formula_eval(restrict_field(L, k), «env»(ζ, p), ψ)",
			},
			Derive(func(z *Argument) {
				p := z.FixAs[pt]("p")
				aff := z.Assume()
				eta := z.TermAs[env]("«env»(ζ,p)")
				vals := z.Have(
					"the chart environment takes field values and keeps the prefix",
					"«allK»(«env»(ζ,p)) ∧ "+
						"(∀j:num. j<n ⇒ «env»(ζ,p,j)=«env»(ξ,p,j)) ∧ "+
						"(∀j:num. n≤j ⇒ «env»(ζ,p,j)=σ(j))",
					By(aff, row))
				pW := z.Have(
					"the fixed coordinate test only reads its original slots",
					Statement{
						Binders: "∀u v:(num → A).",
						Hypotheses: []string{
							"«allK»(u)",
							"«allK»(v)",
							"«agree»(v, u)",
						},
						Conclusion: "(W(u) ⇔ W(v)) ∧ («pin»(u, «env»(ξ, p)) ⇔ «pin»(v, «env»(ξ, p)))",
					},
					Derive(func(y *Argument) {
						u := y.FixAs[env]("u")
						v := y.FixAs[env]("v")
						agree := y.Assume()
						pins := y.Have(
							"the two tuples agree at all pins",
							"∀i:num. i∈J ⇒ v(i)=u(i)",
							Derive(func(q *Argument) {
								i := q.FixAs[Nat]("i")
								used := q.Assume()
								q.Show(
									"read the active position from the common prefix",
									By(used, slots.At(i), agree))
							}))
						y.Show(
							"legality and all pins are unchanged",
							By(agree, pins, loc.At(u, v)))
					}))
				ex := z.Have(
					"extending a witness preserves the prescribed point coordinates",
					"«cond»(p) ⇔ ∃v:(num→A). «allK»(v) ∧ «pin»(v,«env»(ξ,p)) ∧ (W(v) ∧ D(v))",
					By(
						pW,
						criterion,
						At(
							ns.ExtendPinnedWitness,
							k,
							n,
							W,
							z.TermAs[Fun[env, Bool]]("λv:(num→A). «pin»(v,«env»(ξ,p))"),
							T0,
							D)))
				same := z.Have(
					"the original and extended chart functions have equal evaluations at the pins",
					"∀j:num. j∈J ⇒ «env»(ζ,p,j)=«env»(ξ,p,j)",
					Derive(func(y *Argument) {
						i := y.FixAs[Nat]("j")
						used := y.Assume()
						y.Show(
							"the pin is in the free prefix",
							By(used, slots.At(i), vals))
					}))
				each := z.Have(
					"a tuple meets the same pins in either chart environment",
					"∀v:(num→A). «pin»(v,«env»(ξ,p)) ⇔ «pin»(v,«env»(ζ,p))",
					Derive(func(y *Argument) {
						y.FixAs[env]("v")
						y.Show(
							"compare the functions at every pin",
							By(same))
					}))
				envTest := z.Have(
					"the formula tests the extended tuple condition",
					"ring_formula_eval(restrict_field(L,k),«env»(ζ,p),ψ) ⇔ "+
						"∃v:(num→A). «allK»(v) ∧ «pin»(v,«env»(ζ,p)) ∧ (W(v) ∧ D(v))",
					By(vals, sem.At(eta)))
				z.Iff()
				z.Forward(
					"use the same extended witness with the chart parameters",
					func(b *Argument, holds Fact) {
						v, ok := b.ObtainAs[env](
							"take the extended witness",
							"∃v:(num→A). «allK»(v) ∧ «pin»(v,«env»(ξ,p)) ∧ (W(v) ∧ D(v))",
							By(holds, ex),
							Named("v"))
						witness := b.Have(
							"the witness has the pins of the parameter environment",
							"∃w:(num→A). «allK»(w) ∧ «pin»(w,«env»(ζ,p)) ∧ (W(w) ∧ D(w))",
							Witness(v),
							By(ok, each.At(v)))
						b.Show(
							"interpret the formula",
							By(witness, envTest))
					})
				z.Backward(
					"read the tuple asserted by the chart formula",
					func(b *Argument, holds Fact) {
						v, ok := b.ObtainAs[env](
							"take the tuple encoded by the formula",
							"∃v:(num→A). «allK»(v) ∧ «pin»(v,«env»(ζ,p)) ∧ (W(v) ∧ D(v))",
							By(holds, envTest),
							Named("v"))
						witness := b.Have(
							"the tuple has the originally prescribed values",
							"∃w:(num→A). «allK»(w) ∧ «pin»(w,«env»(ξ,p)) ∧ (W(w) ∧ D(w))",
							Witness(v),
							By(ok, each.At(v)))
						b.Show(
							"recover the original chart condition",
							By(witness, ex))
					})
				_ = p
			}))
		a.Take(zeta)
		a.Show(
			"all the functions in the final chart environment are regular",
			By(row, test))
	}),
})}
