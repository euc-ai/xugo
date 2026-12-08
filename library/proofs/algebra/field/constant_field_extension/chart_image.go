// chart_image.go — an automorphism of a subfield carrying the constants onto
// themselves carries the span of a set over them to the span of its image.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartImage — an automorphism p of a subfield E that carries the
// subfield l ⊆ E onto itself carries the span over l of a subset U of E onto
// the span over l of p(U). Inside E, p is a ring endomorphism, l a subring it
// keeps, and a span over l is the chart over l (fractional_ideal.SpanImage).
var ConstantChartImage = constantChartImageThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartImage",
	Key:  "prop_c114ea91d7234010",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E l U:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"subfield(M, E)",
			"subfield(M, l)",
			"l ⊆ E",
			"U ⊆ E",
			"p ∈ field_automorphisms(M, K, E)",
			"image(permutation_map(p), l) = l",
		},
		Conclusion: "image(permutation_map(p), «chart»(U)) = «chart»(image(permutation_map(p), U))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, E, l, U *Expr[Set[A]],
		p *Expr[symmetric_group.Permutation[A]],
		subE, subL, lInE, uInE, automorphism, constants Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		inE := a.TermAs[FieldOps[A]]("restrict_field(M, E)")
		f := a.TermAs[Fun[A, A]]("permutation_map(p)")
		image := a.TermAs[Set[A]]("image(permutation_map(p), U)")
		fieldE := a.Have(
			"E is a field under the operations of M",
			"field_on(restrict_field(M, E)) ∧ restrict_field(M, E).carrier = E",
			By(subE, field.SubfieldFieldOn.Read(M).At(E), field.RestrictFieldDef.At(m, E)))
		hom := a.Have(
			"p is a ring map of E keeping l, a subring of E",
			"ring_homomorphism(field_ring(restrict_field(M, E)), "+
				"    field_ring(restrict_field(M, E)), "+
				"    permutation_map(p)) ∧ "+
				"subring(field_ring(restrict_field(M, E)), l)",
			By(
				Normalized,
				subE,
				subL,
				lInE,
				automorphism,
				field_automorphism.AutomorphismRingHomomorphism.Read(M).At(K, E, p),
				field.SubfieldSubring.At(m, l),
				comm_ring.SubringRestrict.At(a.TermAs[RingOps[A]]("field_ring(M)"), l, E),
				field.RestrictFieldRing.At(m, E)))
		imageInE := a.Have(
			"p maps U into E",
			"image(permutation_map(p), U) ⊆ E",
			BySets(uInE, automorphism, field_automorphism.AutomorphismMapsInto.Inst[A]().At(m, K, E, p)))
		spans := a.Have(
			"a span over l inside E is the chart over l",
			Statement{
				Binders:    "∀X:set(A).",
				Hypotheses: []string{"X ⊆ E"},
				Conclusion: "module_span(restrict_ring(field_ring(restrict_field(M, E)), l), " +
					"    regular_module(field_ring(restrict_field(M, E))), " +
					"    X) = " +
					"«chart»(X)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[A]]("X")
				xInE := b.Assume()
				b.Show(
					"read the span in M",
					By(
						subE,
						subL,
						lInE,
						xInE,
						field.SubfieldSubring.At(m, l),
						field.RestrictFieldRing.At(m, E),
						ConstantSpanInSubfield.Read(M).At(E, l, X),
						ConstantChartDef.At(b.TermAs[RingOps[A]]("field_ring(M)"), l, X)))
			}))
		a.Show(
			"p carries the span of U over l to the span of its image",
			By(
				fieldE,
				hom,
				constants,
				uInE,
				imageInE,
				spans.At(U),
				spans.At(image),
				fractional_ideal.SpanImage.At(inE, f, l, U)))
	}),
})}
