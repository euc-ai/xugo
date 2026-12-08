package rational_point_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	li "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	sp "github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartCharacterEquations — the tuples of base coordinate and basis
// values that define a chart character form the zero set of finitely
// many fixed polynomials. Every regular function has a polynomial value
// on all these tuples.
var ChartCharacterEquations = chartCharacterEquationsThm{family.Add(registry.ProofEntry{
	Name: "ChartCharacterEquations",
	Key:  "prop_dfad8b70b183579a",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "B", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "K", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "V", Text: "restrict_ring(field_ring(L),U)"},
			{Name: "M", Text: "restrict_module(regular_module(field_ring(L)),U)"},
			{Name: "valid", Text: "λρ:(num → A). ∀i:num. i ∈ S ⇒ ρ(i) ∈ k"},
			{Name: "above", Text: "λρ:(num → A). λh:(A → A). " +
				"    ring_homomorphism(«V»,«K»,h) ∧ " +
				"    ((∀c:A. c ∈ k ⇒ h(c)=c) ∧ h(t)=ρ(0)) ∧ " +
				"    (∀e:A. e ∈ E ⇒ h(e)=ρ(slot(e)))"},
			{Name: "atValue", Text: "λP:(A → (num → num) → A). λρ:(num → A). λz:A. " +
				"    polynomial_value(«K»,P(z),ρ)"},
			{Name: "selected", Text: "λp:prod(A,A). L.mul(fst(p),snd(p))"},
			{Name: "sx", Text: "λp:prod(A,A). slot(fst(p))"},
			{Name: "sy", Text: "λp:prod(A,A). slot(snd(p))"},
		},
		Binders: "∀L:field_on(A). ∀k U E:set(A). ∀t:A. ∀S:set(num). ∀slot:(A → num).",
		Hypotheses: []string{
			"subfield(L,k)",
			"subring(field_ring(L),U)",
			"t ∈ L.carrier",
			"¬algebraic_over(L,k,t)",
			"«line» ⊆ U",
			"finite(E)",
			"module_on(«B»,«M»)",
			"module_basis(«B»,«M»,E)",
			"0 ∈ S",
			"∀e:A. e ∈ E ⇒ slot(e) ∈ S",
		},
		Conclusion: "∃P:(A → (num → num) → A). ∃D:set((num → num) → A). " +
			"    finite(D) ∧ " +
			"    D ⊆ polynomial_algebra(«K»,S) ∧ " +
			"    (∀z:A. z ∈ U ⇒ P(z) ∈ polynomial_algebra(«K»,S)) ∧ " +
			"    (∀ρ:(num → A). " +
			"        «valid»(ρ) ⇒ " +
			"        ((∃h:(A → A). «above»(ρ,h)) ⇔ " +
			"            ∀p:((num → num) → A). p ∈ D ⇒ polynomial_value(«K»,p,ρ)=L.zero)) ∧ " +
			"    (∀ρ:(num → A). ∀h:(A → A). ∀z:A. «valid»(ρ) ∧ «above»(ρ,h) ∧ z ∈ U ⇒ h(z)=«atValue»(P,ρ,z))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, U, E *Expr[Set[A]],
		t *Expr[A],
		S *Expr[Set[Nat]],
		slot *Arrow[A, Nat],
		sub, chart, tIn, trans, inc, finite, mod, basis, origin, slots Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		type pair = Prod[A, A]
		l := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		B := a.TermAs[RingOps[A]]("«B»")
		K := a.TermAs[RingOps[A]]("«K»")
		V := a.TermAs[RingOps[A]]("«V»")
		M := a.TermAs[mr.ModuleOps[A, A]]("«M»")
		square := a.TermAs[Set[pair]]("set_cross(E,E)")
		P, chartLaw := a.UnpackAs[Fun[A, poly]](
			GroupPremises(
				L,
				sub,
				chart,
				tIn,
				trans,
				inc,
				finite,
				mod,
				basis,
				origin,
				slots,
				At(ChartPolynomialCoordinates, l, k, U, E, t, S, slot)),
			"P")
		description := a.Conjuncts(
			chartLaw,
			"every chart function has a polynomial",
			"the unit and multiplication table characterize the tuples",
			"the polynomial at a realized tuple gives the character value")
		ops := a.Have(
			"the restrictions retain the field operations and the chosen carriers",
			"«M».carrier=U ∧ "+
				"«V».carrier=U ∧ "+
				"«K».carrier=k ∧ "+
				"«V».one=L.one ∧ "+
				"«V».mul=L.mul ∧ "+
				"«K».zero=L.zero ∧ "+
				"«K».one=L.one ∧ "+
				"«K».mul=L.mul",
			Simp(Fwd(mr.RestrictRingDef), Fwd(mr.RestrictModuleDef), Fwd(field.FieldRingDef)),
			Basic())
		lawful := a.Have(
			"both constant and chart rings are commutative",
			"comm_ring_on(«K») ∧ comm_ring_on(«V»)",
			By(
				sub,
				chart,
				L,
				field.RingOn.Read(L),
				field.SubfieldCommRing.Read(L).At(k),
				cr.SubringRingOn.At(R, U)))
		closure := a.Have(
			"one and the basis products lie in the chart",
			"L.one ∈ U ∧ (∀e f:A. e ∈ E ∧ f ∈ E ⇒ L.mul(e,f) ∈ U)",
			BySets(lawful, ops, basis, li.BasisInCarrier.At(B, M, E), cr.OneIn.At(V), At(cr.MulIn, V)))
		rows := a.Have(
			"the square indexes chart polynomials and pairs of parameter slots",
			Statement{
				Binders: "∀p:prod(A, A).",
				Hypotheses: []string{
					"p ∈ set_cross(E,E)",
				},
				Conclusion: "P(«selected»(p)) ∈ polynomial_algebra(«K», S) ∧ «sx»(p) ∈ S ∧ «sy»(p) ∈ S",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[pair]("p")
				mem := b.Assume()
				e := b.TermAs[A]("fst(p)")
				f := b.TermAs[A]("snd(p)")
				both := b.Have(
					"each projection lies in the basis",
					"fst(p) ∈ E ∧ snd(p) ∈ E",
					By(mem, sp.InCrossProjections.At(E, E, p)))
				member := b.Have(
					"their product lies in the chart",
					"«selected»(p) ∈ U",
					By(closure, both))
				b.Show(
					"choose the two assigned coordinate slots",
					By(both, member, slots.At(e), slots.At(f), description[0].At(b.TermAs[A]("«selected»(p)"))))
			}))
		unit := a.Have(
			"the unit row is a polynomial",
			"P(L.one) ∈ polynomial_algebra(«K»,S)",
			By(closure, description[0].At(a.TermAs[A]("L.one"))))
		fin := a.Have(
			"the square of the basis is finite",
			"finite(set_cross(E,E))",
			By(finite, fs.FiniteProduct.At(E, E)))
		D, van := a.UnpackAs[Set[poly]](
			GroupPremises(
				lawful,
				fin,
				unit,
				rows,
				At(
					pe.CoordinateProductEquations,
					K,
					S,
					square,
					a.TermAs[poly]("P(L.one)"),
					a.TermAs[Fun[pair, poly]]("λp:prod(A,A). P(«selected»(p))"),
					a.TermAs[Fun[pair, Nat]]("«sx»"),
					a.TermAs[Fun[pair, Nat]]("«sy»"))),
			"D")
		zeroSet := a.Conjuncts(
			van,
			"the equations are finite",
			"they are polynomials in the chart parameters",
			"the unit and product tests are their common vanishing")
		a.Take(P)
		a.Take(D)
		criterion := a.Have(
			"these equations cut out the character tuples",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"«valid»(ρ)",
				},
				Conclusion: "(∃h:(A → A). «above»(ρ, h)) ⇔ " +
					"∀p:((num → num) → A). p ∈ D ⇒ polynomial_value(«K», p, ρ) = L.zero",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				byPair := b.Have(
					"the pair-indexed and two-indexed conditions agree",
					"(∀p:prod(A,A). "+
						"    p ∈ set_cross(E,E) ⇒ «atValue»(P,ρ,«selected»(p))=L.mul(ρ(«sx»(p)),ρ(«sy»(p)))) ⇔ "+
						"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(P,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f))))",
					Derive(func(d *Argument) {
						d.Iff()
						d.Forward(
							"apply a pair equation at these two entries",
							func(z *Argument, all Fact) {
								e := z.FixAs[A]("e")
								f := z.FixAs[A]("f")
								both := z.Assume()
								pair := z.TermAs[Prod[A, A]]("(e,f)")
								z.Show(
									"the projections are the two specified entries",
									By(
										Normalized,
										both,
										all.At(pair),
										sp.InCross.At(E, E, e, f),
										pairs.Fst.At(e, f),
										pairs.Snd.At(e, f)))
							})
						d.Backward(
							"apply the two-entry equation to the projections",
							func(z *Argument, all Fact) {
								p := z.FixAs[pair]("p")
								mem := z.Assume()
								z.Show(
									"the two projections are basis elements",
									By(mem, sp.InCrossProjections.At(E, E, p), all.At(z.TermAs[A]("fst(p)"), z.TermAs[A]("snd(p)"))))
							})
					}))
				b.Show(
					"identify the common zeros with the character criterion",
					By(ops, byPair, valid, zeroSet[2].At(rho), description[1].At(rho)))
			}))
		a.Show(
			"the same polynomials describe the tuples and all regular function values",
			By(zeroSet[0], zeroSet[1], description[0], criterion, description[2]))
	}),
})}
