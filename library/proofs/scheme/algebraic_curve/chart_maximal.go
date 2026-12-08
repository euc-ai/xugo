package algebraic_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartMaximalFibres — every constant is the value of t in a maximal
// quotient of the first chart and different values give disjoint fibres.
var ChartMaximalFibres = chartMaximalFibresThm{family.Add(registry.ProofEntry{
	Name: "ChartMaximalFibres",
	Key:  "prop_4f76cf38067b1533",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "B", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "S", Text: "restrict_ring(field_ring(L),A₀)"},
			{Name: "V", Text: "restrict_module(regular_module(field_ring(L)),A₀)"},
			{Name: "I", Text: "λc:A. ideal_span(«S»,{L.sub(t,c)})"},
		}, Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"curve_over_line(L,k,t,A₀,A₁,A₀₁)"},
		Conclusion: "(∀c:A. c ∈ k ⇒ ∃H:set(A). maximal_ideal(«S»,H) ∧ L.sub(t,c) ∈ H) ∧ " +
			"(∀H:set(A). ∀c d:A. maximal_ideal(«S»,H) ∧ c ∈ k ∧ d ∈ k ∧ L.sub(t,c) ∈ H ∧ L.sub(t,d) ∈ H ⇒ c=d)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
	) {
		LL := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		line := a.TermAs[Set[A]]("«line»")
		B := a.TermAs[module_record.RingOps[A]]("«B»")
		S := a.TermAs[module_record.RingOps[A]]("«S»")
		rk := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L),k)")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«V»")
		regular := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«S»)")
		target := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«B»)")
		info := a.Unfolded(curve, CurveOverLineDef)
		data := a.Have(
			"the affine line lies in the first chart and t is transcendental",
			"subfield(L,k) ∧ t ∈ L.carrier ∧ ¬algebraic_over(L,k,t) ∧ «line» ⊆ A₀ ∧ subring(field_ring(L),A₀)",
			By(L, info, invertible_lattice_pair.ChartRingsInField.At(LL, A0, A1, A01, t)))
		poly := a.Have(
			"the coordinate and constants belong to the polynomial subring",
			"subring(field_ring(L),«line») ∧ k ⊆ «line» ∧ t ∈ «line»",
			By(L, data, algebraic_element.PolynomialImageRing.At(LL, k, t)))
		rings := a.Have(
			"the coordinate rings are commutative",
			"comm_ring_on(«S») ∧ comm_ring_on(«B») ∧ comm_ring_on(restrict_ring(field_ring(L),k))",
			By(
				L,
				data,
				poly,
				field.RingOn.Read(L),
				field.SubfieldSubring.At(LL, k),
				comm_ring.SubringRingOn.At(R, line),
				comm_ring.SubringRingOn.At(R, A0),
				comm_ring.SubringRingOn.At(R, k)))
		scalar := a.Have(
			"the line is a subring of the chart",
			"subring(«S»,«line»)",
			By(data, poly, comm_ring.SubringRestrict.At(R, line, A0)))
		vec := a.Have(
			"the chart is a module over the polynomial ring",
			"module_on(«B»,«V»)",
			By(
				scalar,
				rings,
				module.RegularModuleOn.At(S),
				module.ModuleRestrictScalars.At(S, regular, line),
				module_record.RestrictRingTwice.At(R, A0, line),
				module_record.RegularModuleRestrict.At(R, A0)))
		E, basis := a.ObtainAs[Set[A]](
			"choose a basis of the affine chart over the line",
			"∃E:set(A). finite(E) ∧ module_basis(«B»,«V»,E)",
			By(info),
			Named("E"))
		spans := a.Have(
			"the basis lies in and spans the chart",
			"E ⊆ A₀ ∧ module_span(«B»,«V»,E)=A₀",
			By(
				basis,
				linear_independence.ModuleBasisDef.At(B, V, E),
				linear_independence.ModuleIndependentDef.At(B, V, E)))
		nonempty := a.Have(
			"the chart has a basis vector",
			"E ≠ ∅",
			Derive(func(b *Argument) {
				empty := b.SupposeNot()
				trivial := b.Have(
					"an empty basis would leave only the zero vector",
					"A₀={L.zero}",
					By(vec, empty, spans, submodule.SpanEmpty.At(B, V)))
				b.Show(
					"one belongs to the chart and differs from zero",
					BySets(trivial, data, L, comm_ring.SubringOne.At(R, A0), field.OneNotZeroOn.Read(L)))
			}))
		_, inE := a.ObtainAs[A](
			"choose one basis vector",
			"∃e:A. e ∈ E",
			BySets(nonempty),
			Named("e"))
		lambda, lin := a.ObtainAs[Fun[A, A]](
			"extend the constant value one on the basis to a linear map",
			"∃wgt:(A → A). module_homomorphism(«B»,«V»,regular_module(«B»),wgt) ∧ (∀w:A. w ∈ E ⇒ wgt(w)=L.one)",
			BySets(
				vec,
				basis,
				rings,
				poly,
				comm_ring.SubringOne.At(R, line),
				module.RegularModuleOn.At(B),
				free_module.BasisLinearExtension.At(B, V, target, E, a.TermAs[Fun[A, A]]("λw:A. L.one"))),
			Named("wgt"))
		first := a.Have(
			"the chart has a maximal ideal in each constant fibre",
			"∀c:A. c ∈ k ⇒ ∃H:set(A). maximal_ideal(«S»,H) ∧ L.sub(t,c) ∈ H",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				hc := b.Assume()
				p := b.TermAs[A]("L.sub(t,c)")
				I := b.TermAs[Set[A]]("«I»(c)")
				val, character := b.ObtainAs[Fun[A, A]](
					"specialize the transcendental coordinate to c",
					"∃v:(A → A). "+
						"    ring_homomorphism(«B»,restrict_ring(field_ring(L),k),v) ∧ (∀y:A. y ∈ k ⇒ v(y)=y) ∧ v(t)=c",
					By(
						L,
						data,
						rings,
						hc,
						field.SubfieldSubring.At(LL, k),
						ring_homomorphism.RingHomIdentity.At(rk),
						algebraic_element.TranscendentalLift.At(LL, rk, k, b.TermAs[Fun[A, A]]("λy:A. y"), t, c)),
					Named("v"))
				inside := b.Have(
					"the difference lies in the line and the chart",
					"L.sub(t,c) ∈ «line» ∧ L.sub(t,c) ∈ A₀",
					BySets(data, poly, rings, hc, comm_ring.SubIn.At(B, t, c)))
				places := b.Have(
					"the specialized constant lies in the line and the ambient field",
					"c ∈ «line» ∧ c ∈ L.carrier",
					BySets(data, poly, hc, field.SubfieldSubset.At(LL, k)))
				cancel := b.Have(
					"the constant minus itself is zero",
					"L.sub(c,c)=L.zero",
					ByArith(L, places))
				fixed := b.Have(
					"the specialization fixes c",
					"v(c)=c",
					By(character, hc))
				kills := b.Have(
					"evaluation kills the coordinate difference",
					"v(L.sub(t,c))=L.zero",
					By(
						Normalized,
						character,
						fixed,
						poly,
						places,
						cancel,
						ring_homomorphism.MapSub.At(B, rk, val, t, c)))
				ideal := b.Have(
					"its principal ideal is an ideal containing the difference",
					"ring_ideal(«S»,«I»(c)) ∧ L.sub(t,c) ∈ «I»(c)",
					BySets(
						rings,
						inside,
						ring_ideal.SpanIdeal.At(S, b.TermAs[Set[A]]("{L.sub(t,c)}")),
						ring_ideal.SpanContains.At(S, b.TermAs[Set[A]]("{L.sub(t,c)}"))))
				proper := b.Have(
					"the coordinate difference generates a proper ideal",
					"L.one ∉ «I»(c)",
					Derive(func(d *Argument) {
						whole := d.SupposeNot()
						inI := d.Have(
							"if the ideal contained one it would contain the basis vector",
							"e ∈ «I»(c)",
							BySets(whole, ideal, rings, spans, inE, ring_ideal.IdealOneIff.At(S, I)))
						u, pre := d.ObtainAs[A](
							"write the basis vector as a multiple of the difference",
							"∃u:A. u ∈ A₀ ∧ e=L.mul(u,L.sub(t,c))",
							BySets(inside, rings, inI, ring_ideal.PrincipalIdealMultiples.At(S, p)),
							Named("u"))
						coeff := d.TermAs[A]("wgt(u)")
						coeffIn := d.Have(
							"the linear coefficient is on the affine line",
							"wgt(u) ∈ «line»",
							By(lin, pre, module_homomorphism.HomIn.At(B, V, target, lambda, u)))
						operands := d.Have(
							"both factors belong to the ambient field",
							"u ∈ L.carrier ∧ L.sub(t,c) ∈ L.carrier",
							BySets(data, pre, inside, comm_ring.SubringSubset.At(R, A0)))
						swap := d.Have(
							"field multiplication commutes on these factors",
							"L.mul(u,L.sub(t,c))=L.mul(L.sub(t,c),u)",
							By(
								operands,
								comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))).AsFact().At(u, p)))
						commutes := d.Have(
							"write the scalar first",
							"e=L.mul(L.sub(t,c),u)",
							By(Normalized, pre, swap))
						linear := d.Have(
							"linearity expresses one as a multiple of the difference on the line",
							"L.one=L.mul(L.sub(t,c),wgt(u))",
							By(lin, inE, commutes, inside, pre, module_homomorphism.HomSmul.At(B, V, target, lambda, p, u)))
						factors := d.Have(
							"specialization would identify one with a product with a zero factor",
							"L.one=L.mul(L.zero,v(wgt(u)))",
							By(
								character,
								linear,
								kills,
								coeffIn,
								inside,
								ring_homomorphism.MapOne.At(B, rk, val),
								ring_homomorphism.MapMul.At(B, rk, val, p, coeff)))
						vIn := d.Have(
							"the specialized coefficient belongs to the field",
							"v(wgt(u)) ∈ L.carrier",
							BySets(
								data,
								character,
								coeffIn,
								ring_homomorphism.MapIn.At(B, rk, val, coeff),
								field.SubfieldSubset.At(LL, k)))
						d.Show(
							"one differs from zero in the field",
							ByArith(L, factors, vIn, field.OneNotZeroOn.Read(L)))
					}))
				H, max := b.ObtainAs[Set[A]](
					"extend the proper ideal to a maximal ideal",
					"∃H:set(A). maximal_ideal(«S»,H) ∧ «I»(c) ⊆ H",
					By(rings, proper, ideal, ring_ideal.ExistsMaximalAbove.At(S, I)),
					Named("H"))
				b.Take(H)
				b.Show(
					"the maximal ideal contains the coordinate difference",
					BySets(ideal, max))
			}))
		distinct := a.Have(
			"different constants cannot define the same maximal ideal",
			"∀H:set(A). ∀c d:A. maximal_ideal(«S»,H) ∧ c ∈ k ∧ d ∈ k ∧ L.sub(t,c) ∈ H ∧ L.sub(t,d) ∈ H ⇒ c=d",
			Derive(func(b *Argument) {
				H := b.FixAs[Set[A]]("H")
				c := b.FixAs[A]("c")
				d := b.FixAs[A]("d")
				h := b.Assume()
				proper := b.Have(
					"a maximal ideal is proper",
					"ring_ideal(«S»,H) ∧ L.one ∉ H",
					By(h, ring_ideal.MaximalIdealIdeal.At(S, H), ring_ideal.MaximalIdealProper.At(S, H)))
				domain := b.Have(
					"the two constants and t lie in the field",
					"c ∈ L.carrier ∧ d ∈ L.carrier ∧ t ∈ L.carrier",
					BySets(h, data, field.SubfieldSubset.At(LL, k)))
				val := b.TermAs[A]("L.sub(d,c)")
				inv := b.TermAs[A]("L.inv(L.sub(d,c))")
				difference := b.Have(
					"subtracting the two generators gives the difference of the constants",
					"L.add(L.sub(t,c),L.neg(L.sub(t,d)))=L.sub(d,c)",
					ByArith(L, domain))
				diffIn := b.Have(
					"the ideal contains the difference of its two generators",
					"L.add(L.sub(t,c),L.neg(L.sub(t,d))) ∈ H",
					By(
						h,
						rings,
						proper,
						ring_ideal.IdealSub.At(S, H, b.TermAs[A]("L.sub(t,c)"), b.TermAs[A]("L.sub(t,d)"))))
				inH := b.Have(
					"the difference belongs to both the ideal and the constants",
					"L.sub(d,c) ∈ H ∧ L.sub(d,c) ∈ k",
					By(L, h, difference, diffIn, data, field.SubfieldSub.At(LL, k, d, c)))
				unequal := b.SupposeNot()
				nonzero := b.Have(
					"different constants have nonzero difference",
					"L.sub(d,c) ≠ L.zero",
					ByArith(L, domain, unequal))
				unit := b.Have(
					"its inverse lies in the chart and multiplies it to one",
					"L.inv(L.sub(d,c)) ∈ A₀ ∧ L.mul(L.inv(L.sub(d,c)),L.sub(d,c))=L.one",
					BySets(
						L,
						nonzero,
						data,
						poly,
						inH,
						field.SubfieldInv.At(LL, k, val),
						field.SubfieldSubset.At(LL, k),
						field.MulLeftInverseOn.At(LL, val)))
				b.Show(
					"multiplying by the inverse would put one in the ideal",
					By(rings, proper, inH, unit, ring_ideal.IdealMul.At(S, H, inv, val)))
			}))
		a.Show(
			"the maximal ideals above the affine line have nonempty disjoint fibres",
			By(first, distinct))
	}),
})}
