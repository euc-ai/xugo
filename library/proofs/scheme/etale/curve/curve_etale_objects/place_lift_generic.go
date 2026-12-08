// place_lift_generic.go — a lift of any set to an object of the étale
// site is a lift of the whole field, its generic point; and the map of a
// morphism followed by the inclusion of the function field of its source
// is the map.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceLiftGeneric — a lift of any set to an object of the étale site is a lift of the whole field, its generic point: a ring homomorphism of the function field into the field carries the chart rings, which lie in the function field, into the field.
var PlaceLiftGeneric = placeLiftGenericThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftGeneric",
	Key:  "prop_58e92ef934563b76",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ V:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀ι:(A → A).",
		Hypotheses: []string{
			"U ∈ curve_etale_category(F, t, A₀, A₁).objects",
			"ι ∈ etale_place_lifts(F, A₀, A₁, V, U)",
		},
		Conclusion: "ι ∈ etale_place_lifts(F, A₀, A₁, F.carrier, U)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, V *Expr[Set[A]],
		U *Expr[etaleChart],
		isObject Fact,
		ι *Arrow[A, A],
		lift Fact,
	) {
		inField := a.Have(
			"the chart rings lie in the function field",
			"fst(U) ∪ fst(snd(U)) ⊆ etale_chart_field(F, U)",
			By(
				isObject,
				EtaleCategoryObjectIff.At(a.TermAs[FieldOps[A]]("F"), t, A0, A1, U),
				EtaleChartPairRings.Read(F).At(t, A0, A1, U)))
		parts := a.Conjuncts(
			a.Unfolded(lift, EtalePlaceLiftsDef),
			"the lift is zero off the function field",
			"it is a ring homomorphism of the function field",
			"it fixes the base's charts",
			"it carries one of the chart rings into V")
		values := a.Have(
			"a ring homomorphism into the field takes its values in the field",
			"image(ι, etale_chart_field(F, U)) ⊆ F.carrier",
			By(
				parts[1],
				ring_homomorphism.ImageSubring.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, U))"),
					a.TermAs[RingOps[A]]("field_ring(F)"),
					ι),
				comm_ring.SubringSubset.At(
					a.TermAs[RingOps[A]]("field_ring(F)"),
					a.TermAs[Set[A]]("image(ι, etale_chart_field(F, U))"))))
		a.Show(
			"the four conditions of a lift of the whole field",
			Unfold(EtalePlaceLiftsDef),
			BySets(parts[2], parts[0], parts[1], values, inField))
	}),
})}

// EtaleSiteRightUnit — the map of a morphism of the étale site followed by the inclusion of the function field of its source is the map: on the function field of the target the map lands in the function field of the source, where the inclusion is the identity, and off it the map is zero, which the inclusion keeps.
var EtaleSiteRightUnit = etaleSiteRightUnitThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteRightUnit",
	Key:  "prop_bb15ce640e9537ab",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"f ∈ curve_etale_category(F, t, A₀, A₁).morphisms",
		},
		Conclusion: "normalize_on(etale_chart_field(F, f.source), F.zero, λa:A. a) ∘ f.map = f.map",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		f *Expr[etaleArrow],
		arrow Fact,
	) {
		sourceField := a.TermAs[Set[A]]("etale_chart_field(F, f.source)")
		targetField := a.TermAs[Set[A]]("etale_chart_field(F, f.target)")
		zero := a.TermAs[A]("F.zero")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		embedding := a.Have(
			"the map of a morphism is an embedding of function fields",
			"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
			By(arrow, EtaleCategoryMorphismIff.At(F, t, A0, A1, f)))
		parts := a.Conjuncts(
			a.Unfolded(embedding, EtaleChartEmbeddingDef),
			"the map is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		values := a.Have(
			"the inclusion keeps every value of the map",
			"∀a:A. normalize_on(etale_chart_field(F, f.source), F.zero, λb:A. b, f.map(a)) = f.map(a)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("a")
				b.Cases(b.Term("a ∈ etale_chart_field(F, f.target)"))
				b.When(
					"on the function field of the target the map lands in "+
						"that of the source, where the inclusion is the identity",
					func(c *Argument, inside Fact) {
						c.Show(
							"the value lies in the function field of the source",
							By(
								inside,
								parts[1],
								ring_homomorphism.MapIn.At(
									c.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, f.target))"),
									c.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, f.source))"),
									fMap,
									x),
								functions.NormalizeOnIn.At(
									sourceField,
									zero,
									c.TermAs[Fun[A, A]]("λb:A. b"),
									c.TermAs[A]("f.map(a)"))))
					})
				b.Otherwise(
					"off it the map is zero, which the inclusion keeps",
					func(c *Argument, outside Fact) {
						vanishes := c.Have(
							"the map is zero there",
							"f.map(a) = F.zero",
							By(outside, parts[0], functions.NormalizeOnOut.At(targetField, zero, fMap, x)))
						c.Show(
							"and the inclusion sends zero to zero whether or not it lies in the function field",
							By(vanishes, functions.NormalizeOnDef))
					})
			}))
		a.Show(
			"the two maps agree at every point",
			Simp(Fwd(functions.ComposeApply)),
			By(values))
	}),
})}
