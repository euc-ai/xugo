package rational_point_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	li "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	md "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPolynomialCoordinates — fixed polynomials in the base coordinate and
// the values of a chart basis express every regular function at a character.
// The equations for the unit and the basis products characterize the tuples
// that come from such a character.
var ChartPolynomialCoordinates = chartPolynomialCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ChartPolynomialCoordinates",
	Key:  "prop_fa5ced7b0004aad3",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "B", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "K", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "V", Text: "restrict_ring(field_ring(L),U)"},
			{Name: "M", Text: "restrict_module(regular_module(field_ring(L)),U)"},
			{Name: "coords", Text: "module_basis_coordinates(«B»,«M»,E)"},
			{Name: "valid", Text: "λρ:(num → A). ∀i:num. i ∈ S ⇒ ρ(i) ∈ k"},
			{Name: "special", Text: "λρ:(num → A). λv:(A → A). " +
				"    ring_homomorphism(«B»,«K»,v) ∧ (∀z:A. z ∈ k ⇒ v(z)=z) ∧ v(t)=ρ(0)"},
			{Name: "above", Text: "λρ:(num → A). λh:(A → A). " +
				"    ring_homomorphism(«V»,«K»,h) ∧ " +
				"    ((∀z:A. z ∈ k ⇒ h(z)=z) ∧ h(t)=ρ(0)) ∧ " +
				"    (∀e:A. e ∈ E ⇒ h(e)=ρ(slot(e)))"},
			{Name: "sumAt", Text: "λv:(A → A). λρ:(num → A). λx:A. " +
				"    module_sum(L.add,L.zero,E,λe:A. L.mul(v(«coords»(x,e)),ρ(slot(e))))"},
			{Name: "row", Text: "λx:A. λp:((num → num) → A). " +
				"    p ∈ polynomial_algebra(«K»,S) ∧ " +
				"    (∀ρ:(num → A). ∀v:(A → A). " +
				"        (∀i:num. i ∈ S ⇒ ρ(i) ∈ k) ∧ " +
				"        ring_homomorphism(«B»,«K»,v) ∧ " +
				"        (∀z:A. z ∈ k ⇒ v(z)=z) ∧ " +
				"        v(t)=ρ(0) ⇒ " +
				"        polynomial_value(«K»,p,ρ)=«sumAt»(v,ρ,x))"},
			{Name: "atValue", Text: "λP:(A → (num → num) → A). λρ:(num → A). λx:A. " +
				"    polynomial_value(«K»,P(x),ρ)"},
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
		Conclusion: "∃P:(A → (num → num) → A). " +
			"    (∀x:A. x ∈ U ⇒ P(x) ∈ polynomial_algebra(«K»,S)) ∧ " +
			"    (∀ρ:(num → A). " +
			"        «valid»(ρ) ⇒ " +
			"        ((∃h:(A → A). «above»(ρ,h)) ⇔ " +
			"            «atValue»(P,ρ,L.one)=L.one ∧ " +
			"            (∀e f:A. " +
			"                e ∈ E ∧ f ∈ E ⇒ «atValue»(P,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f)))))) ∧ " +
			"    (∀ρ:(num → A). ∀h:(A → A). ∀x:A. «valid»(ρ) ∧ «above»(ρ,h) ∧ x ∈ U ⇒ h(x)=«atValue»(P,ρ,x))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, U, E *Expr[Set[A]],
		t *Expr[A],
		S *Expr[Set[Nat]],
		slot *Arrow[A, Nat],
		sub, chart, tIn, trans, inc, finite, moduleOn, basis, origin, slots Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		l := a.TermAs[FieldOps[A]]("L")
		r := a.TermAs[RingOps[A]]("field_ring(L)")
		B := a.TermAs[RingOps[A]]("«B»")
		K := a.TermAs[RingOps[A]]("«K»")
		V := a.TermAs[RingOps[A]]("«V»")
		M := a.TermAs[mr.ModuleOps[A, A]]("«M»")
		line := a.TermAs[Set[A]]("«line»")
		id := a.TermAs[Fun[A, A]]("λa:A. a")
		ops := a.Have(
			"the carriers and operations are the restricted ones",
			"«M».carrier=U ∧ "+
				"«B».carrier=«line» ∧ "+
				"«K».carrier=k ∧ "+
				"«V».carrier=U ∧ "+
				"«V».one=L.one ∧ "+
				"«V».mul=L.mul ∧ "+
				"«K».add=L.add ∧ "+
				"«K».mul=L.mul ∧ "+
				"«K».zero=L.zero",
			Simp(
				Fwd(mr.RestrictRingDef),
				Fwd(mr.RestrictModuleDef),
				Fwd(mr.RegularModuleDef),
				Fwd(field.FieldRingDef)),
			Basic())
		each := a.Have(
			"each coordinate expansion gives a polynomial",
			"∀x:A. x ∈ U ⇒ ∃p:((num → num) → A). «row»(x,p)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				coordinates := b.TermAs[Fun[A, A]]("«coords»(x)")
				data := b.Have(
					"the basis coordinates lie in the polynomial line",
					"∀e:A. e ∈ E ⇒ slot(e) ∈ S ∧ «coords»(x,e) ∈ «line»",
					By(slots, moduleOn, finite, basis, ops, member, md.BasisCoordinatesSpec.At(B, M, E, x)))
				b.Show(
					"specialize the coefficients at the base coordinate",
					By(GroupPremises(
						L, sub, tIn, finite, origin, data, SpecializedCoordinateRow.At(l, k, t, E, S, slot, coordinates))))
			}))
		P, rows := a.ObtainAs[Fun[A, poly]](
			"choose these polynomial expressions on the chart",
			"∃P:(A → (num → num) → A). ∀x:A. x ∈ U ⇒ «row»(x,P(x))",
			By(each, functions.ChooseOn.At(a.TermAs[Fun[A, Fun[poly, Bool]]]("«row»"), U)),
			Named("P"))
		a.Take(P)
		rings := a.Have(
			"the polynomial line embeds in the chart",
			"comm_ring_on(«V») ∧ subring(«V»,«line») ∧ restrict_ring(«V»,«line»)=«B»",
			By(
				L,
				sub,
				tIn,
				inc,
				chart,
				field.RingOn.Read(L),
				algebraic_element.PolynomialImageRing.At(l, k, t),
				cr.SubringRingOn.At(r, U),
				cr.SubringRestrict.At(r, line, U),
				mr.RestrictRingTwice.At(r, U, line)))
		inside := a.Have(
			"one and the products of basis elements lie in the chart",
			"L.one ∈ U ∧ (∀e f:A. e ∈ E ∧ f ∈ E ⇒ L.mul(e,f) ∈ U)",
			BySets(ops, basis, rings, At(li.BasisInCarrier, B, M, E), cr.OneIn.At(V), At(cr.MulIn, V)))
		specProduct := a.Conjuncts(
			inside,
			"the chart contains one",
			"the chart contains each basis product")[1]
		criterion := a.Have(
			"the polynomial unit and product equations characterize the possible tuples",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"«valid»(ρ)",
				},
				Conclusion: "(∃h:(A → A). «above»(ρ, h)) ⇔ " +
					"«atValue»(P, ρ, L.one) = L.one ∧ " +
					"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(P, ρ, L.mul(e, f)) = L.mul(ρ(slot(e)), ρ(slot(f))))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				cIn := b.Have(
					"the base coordinate belongs to the constants",
					"ρ(0) ∈ k",
					By(valid, origin))
				_, table := b.UnpackAs[Fun[A, A]](
					GroupPremises(
						L,
						sub,
						chart,
						tIn,
						trans,
						inc,
						finite,
						basis,
						cIn,
						ChartCharacterTable.At(l, k, U, E, t, b.TermAs[A]("ρ(0)"))),
					"v")
				spec := b.Conjuncts(
					table,
					"the specialization is a ring map",
					"it fixes constants",
					"it takes t to the prescribed coordinate",
					"its multiplication table tests characters")
				special := b.Have(
					"the chosen map is the required specialization",
					"«special»(ρ,v)",
					By(spec[0], spec[1], spec[2]))
				w := b.TermAs[Fun[A, A]]("λe:A. ρ(slot(e))")
				values := b.Have(
					"the chosen polynomials compute the specialized sums",
					"∀x:A. x ∈ U ⇒ «atValue»(P,ρ,x)=«sumAt»(v,ρ,x)",
					By(valid, special, rows))
				permitted := b.Have(
					"the basis slots all carry constants",
					"∀e:A. e ∈ E ⇒ ρ(slot(e)) ∈ k",
					b.ForEach(func(e *Expr[A]) Action { return By(slots.At(e), valid.At(slot.Apply(e))) }))
				test := b.Have(
					"test the table at the specified basis entries",
					"(∃h:(A → A). «above»(ρ,h)) ⇔ "+
						"«sumAt»(v,ρ,L.one)=L.one ∧ "+
						"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «sumAt»(v,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f))))",
					By(GroupPremises(permitted, spec[3].At(w))))
				one := b.Have(
					"the unit has the same value under both tests",
					"«atValue»(P,ρ,L.one)=«sumAt»(v,ρ,L.one)",
					By(inside, values.At(b.TermAs[A]("L.one"))))
				products := b.Have(
					"each basis product has the same value under both tests",
					"∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(P,ρ,L.mul(e,f))=«sumAt»(v,ρ,L.mul(e,f))",
					Derive(func(d *Argument) {
						e := d.FixAs[A]("e")
						f := d.FixAs[A]("f")
						members := d.Assume()
						d.Show(
							"evaluate the coordinate row at the given product",
							By(members, specProduct.At(e, f), values.At(d.TermAs[A]("L.mul(e,f)"))))
					}))
				from := b.Have(
					"the specialized multiplication test implies the polynomial multiplication test",
					"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «sumAt»(v,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f)))) ⇒ "+
						"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(P,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f))))",
					Derive(func(d *Argument) {
						rule := d.Assume()
						e := d.FixAs[A]("e")
						f := d.FixAs[A]("f")
						members := d.Assume()
						d.Show(
							"substitute this product",
							By(members, rule.At(e, f), products.At(e, f)))
					}))
				back := b.Have(
					"the polynomial multiplication test implies the specialized one",
					"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(P,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f)))) ⇒ "+
						"(∀e f:A. e ∈ E ∧ f ∈ E ⇒ «sumAt»(v,ρ,L.mul(e,f))=L.mul(ρ(slot(e)),ρ(slot(f))))",
					Derive(func(d *Argument) {
						rule := d.Assume()
						e := d.FixAs[A]("e")
						f := d.FixAs[A]("f")
						members := d.Assume()
						d.Show(
							"substitute the polynomial value at this product",
							By(members, rule.At(e, f), products.At(e, f)))
					}))
				b.Show(
					"substitute the coordinate polynomials in the unit and multiplication tests",
					By(one, from, back, test))
			}))
		inclusion := a.Have(
			"the identity embeds the polynomial line",
			"ring_homomorphism(«B»,«V»,λz:A. z)",
			By(rings, rh.SubringInclusionHom.At(V, line)))
		source := a.Have(
			"the chart module uses scalar multiplication by inclusion",
			"scalar_restriction(λz:A. z,regular_module(«V»))=«M»",
			By(
				mr.RegularModuleRestrict.At(r, U),
				mr.ScalarRestrictionIdentity.At(a.TermAs[mr.ModuleOps[A, A]]("regular_module(«V»)"))))
		values := a.Have(
			"each realizing character evaluates every polynomial coordinate correctly",
			"∀ρ:(num → A). ∀h:(A → A). ∀x:A. «valid»(ρ) ∧ «above»(ρ,h) ∧ x ∈ U ⇒ h(x)=«atValue»(P,ρ,x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, A]]("ρ")
				h := b.FixAs[Fun[A, A]]("h")
				x := b.FixAs[A]("x")
				given := b.Assume()
				W := b.TermAs[mr.ModuleOps[A, A]]("scalar_restriction(h,regular_module(«K»))")
				restrict := b.Have(
					"the character restricts to a specialization",
					"«special»(ρ,h)",
					By(given, rings, rh.RingHomRestrictSource.At(V, K, h, line)))
				linear := b.Have(
					"a character is linear over its own restriction",
					"module_homomorphism(«B»,«M»,scalar_restriction(h,regular_module(«K»)),h)",
					By(restrict, given, source, inclusion, At(hom_module.RingMapOverScalars, B, V, K, id, h, h)))
				expand := b.Have(
					"expand the character on the chart basis",
					"h(x)=module_sum(L.add,L.zero,E,λe:A. L.mul(h(«coords»(x,e)),h(e)))",
					By(
						Normalized,
						linear,
						given,
						ops,
						finite,
						basis,
						md.HomBasisExpansion.At(B, M, W, E, h, x),
						mr.ScalarRestrictionDef.At(h, b.TermAs[mr.ModuleOps[A, A]]("regular_module(«K»)")),
						mr.RegularModuleDef.At(K)))
				terms := b.Have(
					"on the basis the supplied coordinates are the character values",
					"∀e:A. e ∈ E ⇒ L.mul(h(«coords»(x,e)),h(e))=L.mul(h(«coords»(x,e)),ρ(slot(e)))",
					By(given))
				same := b.Have(
					"the finite sum equals the specialized coordinate row",
					"module_sum(L.add,L.zero,E,λe:A. L.mul(h(«coords»(x,e)),h(e)))=«sumAt»(h,ρ,x)",
					By(
						terms,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("L.add"),
							b.TermAs[A]("L.zero"),
							E,
							b.TermAs[Fun[A, A]]("λe:A. L.mul(h(«coords»(x,e)),h(e))"),
							b.TermAs[Fun[A, A]]("λe:A. L.mul(h(«coords»(x,e)),ρ(slot(e)))"))))
				b.Show(
					"the coordinate row evaluates to the character value",
					By(given, rows.At(x), restrict, expand, same))
			}))
		a.Show(
			"the same family of polynomials tests and evaluates all characters",
			By(rows, criterion, values))
	}),
})}
