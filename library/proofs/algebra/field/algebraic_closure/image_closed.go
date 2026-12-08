package algebraic_closure

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedFieldImageContainsAlgebraic — an element algebraic over the image
// of an algebraically closed field belongs to that image.
var ClosedFieldImageContainsAlgebraic = closedFieldImageContainsAlgebraicThm{family.Add(registry.ProofEntry{
	Name: "ClosedFieldImageContainsAlgebraic",
	Key:  "prop_69eb8ba0ee6e6731",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "E", Text: "field_adjoin(L,image(f,F.carrier),{z})"},
			{Name: "KR", Text: "restrict_ring(field_ring(L),image(f,F.carrier))"},
			{Name: "ER", Text: "restrict_ring(field_ring(L),«E»)"},
		},
		Binders: "∀F:field_on(A). ∀L:field_on(B). ∀f:(A → B). ∀z:B.",
		Hypotheses: []string{
			"algebraically_closed_field(F)",
			"ring_homomorphism(field_ring(F),field_ring(L),f)",
			"z ∈ L.carrier",
			"algebraic_over(L,image(f,F.carrier),z)",
		},
		Conclusion: "z ∈ image(f,F.carrier)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		L field.FieldFact[on.L],
		f *Arrow[A, B],
		z *Expr[B],
		h Fact,
	) {
		p := a.Conjuncts(
			h,
			"F is algebraically closed",
			"f is a field map",
			"z lies in L",
			"z is algebraic over the image")
		ff := a.TermAs[FieldOps[A]]("F")
		ll := a.TermAs[FieldOps[B]]("L")
		fr := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
		lr := a.TermAs[module_record.RingOps[B]]("field_ring(L)")
		kr := a.TermAs[module_record.RingOps[B]]("«KR»")
		er := a.TermAs[module_record.RingOps[B]]("«ER»")
		K := a.TermAs[Set[B]]("image(f,F.carrier)")
		E := a.TermAs[Set[B]]("«E»")
		fc := a.TermAs[Set[A]]("F.carrier")
		inv := a.TermAs[Fun[B, A]]("inverse_on(F.carrier,f)")
		image := a.Have(
			"the image is a subfield and f is injective",
			"subfield(L,image(f,F.carrier)) ∧ injective_on(F.carrier,f)",
			By(
				F,
				L,
				p[1],
				ring_homomorphism.ImageSubfield.At(ff, ll, f),
				ring_homomorphism.FieldHomomorphismInjective.At(ff, ll, f)))
		corestricted := a.Have(
			"f is an isomorphism onto the image",
			"ring_isomorphism(field_ring(F),«KR»,f)",
			By(
				F,
				L,
				image,
				p[1],
				field.SubfieldSubring.At(ll, K),
				ring_homomorphism.RingHomCorestrict.At(fr, lr, f, K),
				At(set_image.FunInImage, f, fc),
				ring_homomorphism.RingIsomorphismDef.At(fr, kr, f)))
		inverse := a.Have(
			"the inverse map on the image is a homomorphism",
			"ring_homomorphism(«KR»,field_ring(F),inverse_on(F.carrier,f))",
			By(
				F,
				L,
				image,
				corestricted,
				field.RingOn.At(ff),
				field.RingOn.At(ll),
				field.SubfieldSubring.At(ll, K),
				comm_ring.SubringRingOn.At(lr, K),
				ring_homomorphism.IsomorphismInverse.At(fr, kr, f),
				ring_homomorphism.RingIsomorphismDef.At(kr, fr, inv)))
		g, ext := a.ObtainAs[Fun[B, A]](
			"extend the inverse to the simple algebraic adjunction",
			"∃g:(B → A). "+
				"    ring_homomorphism(«ER»,field_ring(F),g) ∧ "+
				"    (∀x:B. x ∈ image(f,F.carrier) ⇒ g(x)=inverse_on(F.carrier,f,x))",
			By(F, L, p[0], image, p[2], p[3], inverse, AdjoinEmbeddingClosed.At(ll, ff, K, z, inv)),
			Named("g"))
		src := a.Have(
			"the simple adjunction contains z and the image",
			"subfield(L,«E») ∧ image(f,F.carrier) ⊆ «E» ∧ z ∈ «E»",
			BySets(
				L,
				image,
				p[2],
				field.SubfieldSubset.At(ll, K),
				algebraic_element.AdjoinSubfield.At(ll, K, a.TermAs[Set[B]]("{z}"))))
		inj := a.Have(
			"the extended map is injective",
			"injective_on(«E»,g)",
			By(
				F,
				L,
				ext,
				src,
				field.SubfieldFieldOn.At(ll, E),
				field.RestrictFieldRing.At(ll, E),
				ring_homomorphism.FieldHomomorphismInjective.At(
					a.TermAs[FieldOps[B]]("restrict_field(L,«E»)"), ff, g)))
		value := a.Have(
			"the value at z lies in F",
			"g(z) ∈ F.carrier",
			By(ext, src, ring_homomorphism.MapIn.At(er, fr, g, z)))
		c := a.TermAs[A]("g(z)")
		fcval := a.TermAs[B]("f(g(z))")
		belongs := a.Have(
			"its image belongs to the base subfield",
			"f(g(z)) ∈ image(f,F.carrier)",
			By(value, set_image.FunInImage.At(f, fc, c)))
		back := a.Have(
			"the extended map sends that image to the value at z",
			"g(f(g(z)))=g(z)",
			By(ext, belongs, image, value, functions.InverseOnLeft.At(fc, f, c)))
		equal := a.Have(
			"injectivity identifies z with that image",
			"f(g(z))=z",
			BySets(belongs, src, back, a.Unfolded(inj, functions.InjectiveOnDef).At(fcval, z)))
		a.Show(
			"z is in the image",
			By(Normalized, equal, belongs))
	}),
})}
