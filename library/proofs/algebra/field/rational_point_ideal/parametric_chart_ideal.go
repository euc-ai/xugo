package rational_point_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ParametricChartIdeal — fixed chart polynomials generate each character
// kernel if the residues of the base coordinate and module generators are
// given by parameter polynomials multiplied by powers of a distinguished
// coordinate. The indexing set is independent of the character.
var ParametricChartIdeal = parametricChartIdealThm{family.Add(registry.ProofEntry{
	Name: "ParametricChartIdeal",
	Key:  "prop_15f3c9f1c6c8d93",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "chartRing", Text: "restrict_ring(field_ring(L),T)"},
			{Name: "scalarRing", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "line", Text: "polynomial_image(field_ring(L),k,s)"},
			{Name: "base", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)),T)"},
			{Name: "indices", Text: "{z:A | z=s ∨ z ∈ E}"},
			{Name: "valid", Text: "λρ:(num → A). ∀j:num. j ∈ S ⇒ ρ(j) ∈ k"},
			{Name: "valueAt", Text: "λρ:(num → A). λz:A. " +
				"    L.mul(monoid_pow(L.mul,L.one,ρ(i),n(z)),polynomial_value(«scalarRing»,Q(z),ρ))"},
			{Name: "generator", Text: "λz:A. λp:((num → num) → A). " +
				"    p ∈ polynomial_algebra(«chartRing»,S) ∧ " +
				"    (∀ρ:(num → A). «valid»(ρ) ⇒ polynomial_value(«chartRing»,p,ρ)=L.sub(z,«valueAt»(ρ,z)))"},
			{Name: "generated", Text: "λH:(A → (num → num) → A). λρ:(num → A). " +
				"    ideal_span(«chartRing»,image(λz:A. polynomial_value(«chartRing»,H(z),ρ),«indices»))"},
		},
		Binders: "∀L:field_on(A). " +
			"∀k T E:set(A). " +
			"∀s:A. " +
			"∀S:set(num). " +
			"∀i:num. " +
			"∀n:(A → num). " +
			"∀Q:(A → (num → num) → A).",
		Hypotheses: []string{
			"subfield(L,k)",
			"subring(field_ring(L),T)",
			"k ⊆ T",
			"s ∈ T",
			"E ⊆ T",
			"module_on(«base»,«vectors»)",
			"module_span(«base»,«vectors»,E)=T",
			"i ∈ S",
			"∀z:A. z ∈ «indices» ⇒ Q(z) ∈ polynomial_algebra(«scalarRing»,S)",
		},
		Conclusion: "∃H:(A → (num → num) → A). " +
			"    (∀z:A. z ∈ «indices» ⇒ «generator»(z,H(z))) ∧ " +
			"    (∀ρ:(num → A). ∀ψ:(A → A). " +
			"        «valid»(ρ) ∧ " +
			"        ring_homomorphism(«chartRing»,«scalarRing»,ψ) ∧ " +
			"        (∀c:A. c ∈ k ⇒ ψ(c)=c) ∧ " +
			"        (∀z:A. z ∈ «indices» ⇒ ψ(z)=«valueAt»(ρ,z)) ⇒ " +
			"        ring_kernel(L.zero,T,ψ)=«generated»(H,ρ))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, T, E *Expr[Set[A]],
		s *Expr[A],
		S *Expr[Set[Nat]],
		i *Expr[Nat],
		n *Arrow[A, Nat],
		Q *Arrow[A, Fun[Fun[Nat, Nat], A]],
		sub, chart, inc, sIn, EIn, moduleOn, span, index, polys Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		l := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		C := a.TermAs[RingOps[A]]("«chartRing»")
		I := a.TermAs[Set[A]]("«indices»")
		ops := a.Have(
			"restricting through the chart gives the constant ring and preserves the field operations",
			"restrict_ring(«chartRing»,k)=«scalarRing» ∧ "+
				"«chartRing».carrier=T ∧ "+
				"«chartRing».sub=L.sub ∧ "+
				"«chartRing».mul=L.mul ∧ "+
				"«chartRing».one=L.one",
			By(mr.RestrictRingTwice.At(R, T, k), mr.RestrictRingDef.At(R, T), field.FieldRingDef.At(l)))
		good := a.Have(
			"the chart is a ring and contains its generator indices",
			"comm_ring_on(«chartRing») ∧ «indices» ⊆ T",
			BySets(L, chart, sIn, EIn, field.RingOn.Read(L), cr.SubringRingOn.At(R, T)))
		each := a.Have(
			"every parameterized difference is a chart polynomial",
			"∀z:A. z ∈ «indices» ⇒ ∃p:((num → num) → A). «generator»(z,p)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inI := b.Assume()
				H := b.TermAs[poly](
					"polynomial_algebra_ring(«chartRing»,S).sub( " +
						"    polynomial_algebra_const(«chartRing»,z),polynomial_algebra_ring(«chartRing»,S).mul( " +
						"        monoid_pow(polynomial_algebra_ring(«chartRing»,S).mul,polynomial_algebra_ring(«chartRing»,S).one,polynomial_algebra_var(«chartRing»,i),n(z)),Q( " +
						"            z)))")
				b.Take(H)
				includes := b.Have(
					"the chosen chart element and the constant scalars lie in its carrier",
					"z ∈ «chartRing».carrier ∧ k ⊆ «chartRing».carrier",
					BySets(ops, inc, good, inI))
				overK := b.Have(
					"the residue is a polynomial over the constants restricted through the chart",
					"Q(z) ∈ polynomial_algebra(restrict_ring(«chartRing»,k),S)",
					By(ops, inI, polys.At(z)))
				raw := b.Conjuncts(
					GroupPremises(
						good,
						index,
						includes,
						overK,
						At(pe.ResidueDifferencePolynomial, C, k, S, i, n.Apply(z), Q.Apply(z), z)),
					"the difference is a chart polynomial",
					"its evaluation in chart operations")
				vals := b.Have(
					"the polynomial specializes to the chart difference",
					Statement{
						Binders: "∀ρ:(num → A).",
						Hypotheses: []string{
							"«valid»(ρ)",
						},
						Conclusion: "polynomial_value(«chartRing», " +
							"    polynomial_algebra_ring(«chartRing», S).sub(polynomial_algebra_const(«chartRing», z), " +
							"        polynomial_algebra_ring(«chartRing», S).mul(monoid_pow( " +
							"                polynomial_algebra_ring(«chartRing», S).mul, " +
							"                polynomial_algebra_ring(«chartRing», S).one, " +
							"                polynomial_algebra_var(«chartRing», i), " +
							"                n(z)), " +
							"            Q(z))), " +
							"    ρ) = " +
							"L.sub(z, «valueAt»(ρ, z))",
					},
					Derive(func(d *Argument) {
						rho := d.FixAs[Fun[Nat, A]]("ρ")
						valid := d.Assume()
						d.Show(
							"the restricted operations express the same value difference",
							By(Normalized, ops, valid, raw[1].At(rho)))
					}))
				b.Show(
					"the chosen polynomial belongs to the chart and has the stated values",
					By(raw[0], vals))
			}))
		H, chosen := a.ObtainAs[Fun[A, poly]](
			"choose the fixed polynomial family of point ideal generators",
			"∃H:(A → (num → num) → A). ∀z:A. z ∈ «indices» ⇒ «generator»(z,H(z))",
			By(each, functions.ChooseOn.At(a.TermAs[Fun[A, Fun[poly, Bool]]]("«generator»"), I)),
			Named("H"))
		a.Take(H)
		generate := a.Have(
			"these specialized differences generate the point ideal",
			Statement{
				Binders: "∀ρ:(num → A). ∀ψ:(A → A).",
				Hypotheses: []string{
					"«valid»(ρ)",
					"ring_homomorphism(«chartRing», «scalarRing», ψ)",
					"∀c:A. c ∈ k ⇒ ψ(c) = c",
					"∀z:A. z ∈ «indices» ⇒ ψ(z) = «valueAt»(ρ, z)",
				},
				Conclusion: "ring_kernel(L.zero, T, ψ) = «generated»(H, ρ)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, A]]("ρ")
				psi := b.FixAs[Fun[A, A]]("ψ")
				given := b.Assume()
				values := b.Have(
					"over this character the generators specialize to the value differences",
					"∀z:A. z ∈ «indices» ⇒ polynomial_value(«chartRing»,H(z),ρ)=L.sub(z,ψ(z))",
					By(chosen, given))
				centers := b.Have(
					"the image of the polynomial family consists of exactly the chart differences",
					"image(λz:A. polynomial_value(«chartRing»,H(z),ρ),«indices»)={w:A | "+
						"    ∃z:A. (z=s ∨ z ∈ E) ∧ w=L.sub(z,ψ(z))}",
					BySets(values, set_basic.ImageDef))
				b.Show(
					"the differences of the base coordinate and module generators generate the kernel",
					By(
						Normalized,
						L,
						sub,
						chart,
						inc,
						sIn,
						EIn,
						moduleOn,
						span,
						given,
						centers,
						rh.RingKernelDef.At(b.TermAs[A]("L.zero"), T, psi),
						At(PointIdealFromModuleGenerators, l, k, T, E, s, psi)))
			}))
		a.Show(
			"one family works for all the specified characters",
			By(chosen, generate))
	}),
})}
