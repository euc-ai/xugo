// field_arrow_lift.go — the lift of the generic point that a morphism of
// the field's site into the function field of an object gives.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldArrowGenericLift — A morphism of the étale site of the geometric function field into the function field of an object, its map cut off to zero outside that field, is a lift of the generic point to the object: its source is separable over the geometric function field, so the cut-off map is a ring homomorphism into the separable closure, and it fixes the base's charts, which lie in the geometric function field the morphism fixes.
var FieldArrowGenericLift = fieldArrowGenericLiftThm{family.Add(registry.ProofEntry{
	Name: "FieldArrowGenericLift",
	Key:  "prop_d99285fb6e724790",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀V:prod(set(A), prod(set(A), set(A))). " +
			"∀g:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"V ∈ «etaleSite».objects",
			"g ∈ «fieldSite».morphisms",
			"g.target = etale_chart_field(«separableField», V)",
		},
		Conclusion: "«lift»(g, V) ∈ «placeLifts»(«separableField».carrier, V)",
	}, func(a *Argument, x Fact, V *Expr[etaleChart], g *Expr[fieldArrow], object, arrow, target Fact) {
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		F := a.TermAs[FieldOps[A]]("«separableField»")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		t := a.TermAs[A]("X.coordinate")
		source := a.TermAs[Set[A]]("g.source")
		functionRing := a.TermAs[RingOps[A]]("«functionRing»(V)")
		separableRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		mapOfG := a.TermAs[Fun[A, A]]("g.map")
		embedding := a.Have(
			"g starts at an object, and its map is a ring homomorphism fixing the geometric function field",
			"g.source ∈ «fieldSite».objects ∧ "+
				"ring_homomorphism(restrict_ring(field_ring(X.ambient), g.target), "+
				"    restrict_ring(field_ring(X.ambient), g.source), "+
				"    g.map) ∧ "+
				"(∀c:A. c ∈ «geometricField» ⇒ g.map(c) = c)",
			By(arrow, field_etale_site.FieldEtaleArrowIff.At(ambient, G, g)))
		separable := a.Have(
			"the source of g is separable over the geometric function field, so lies in the separable field",
			"g.source ⊆ «separableField».carrier",
			BySets(
				embedding,
				separable_closure.SeparableClosureDef.At(ambient, G),
				field.SubfieldSubset.At(ambient, source)))
		ring := a.Have(
			"read in the separable field and cut off outside the "+
				"function field of V, the map is a ring homomorphism",
			"ring_homomorphism(«functionRing»(V), field_ring(«separableField»), «lift»(g, V))",
			By(
				curve_etale_objects.SeparableFieldOn.Read(x),
				target,
				separable,
				embedding,
				field.RingOn,
				field.RestrictFieldRecords.At(
					ambient, closure, a.TermAs[Set[A]]("etale_chart_field(«separableField», V)")),
				field.RestrictFieldRecords.At(ambient, closure, source),
				ring_homomorphism.RingHomExtendTarget.At(functionRing, separableRing, mapOfG, source),
				ring_homomorphism.RingHomNormalize.At(
					functionRing, separableRing, a.TermAs[A]("«separableField».zero"), mapOfG),
				module_record.RestrictRingCarrier))
		charts := a.Have(
			"the base's charts lie in the geometric function field and in the function field of V",
			"«geometricChart0» ∪ «geometricChart1» ⊆ «geometricField» ∧ "+
				"«geometricChart0» ∪ «geometricChart1» ⊆ etale_chart_field(«separableField», V)",
			BySets(
				CurveEtaleSite.Read(x),
				curve_etale_objects.SeparableFieldOn.Read(x),
				object,
				curve_etale_objects.EtaleCategoryObjectIff,
				curve_etale_objects.EtaleChartPairRings.At(
					F, t, chart0, chart1, a.TermAs[etaleChart]("«geometricBase»")),
				curve_etale_objects.EtaleChartPairRings.At(F, t, chart0, chart1, V)))
		first := a.Have(
			"the first chart ring of V lies in its function field",
			"fst(V) ⊆ etale_chart_field(«separableField», V)",
			BySets(object, curve_etale_objects.PlaceChartRings.Read(x).At(V)))
		a.Show(
			"so the cut-off map is a lift: a ring homomorphism, fixing the charts, with values in the field",
			Simp(Fwd(curve_etale_objects.EtalePlaceLiftsDef)),
			Derive(func(b *Argument) {
				fixes := b.Have(
					"it fixes the base's charts, which lie in the function "+
						"field of V and in the geometric function field",
					"∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ «lift»(g, V, x) = x",
					BySets(target, charts, embedding, functions.NormalizeOnIn))
				values := b.Have(
					"it carries the first chart ring of V into the separable field",
					"image(«lift»(g, V), fst(V)) ⊆ «separableField».carrier",
					BySets(ring_homomorphism.MapIn.Read(ring), first))
				b.Show(
					"and it is cut off outside the function field of V",
					BySets(fixes, values, ring, functions.NormalizeOnIdempotent))
			}))
	}),
})}
