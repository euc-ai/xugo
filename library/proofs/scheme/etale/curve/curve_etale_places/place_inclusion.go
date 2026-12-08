// place_inclusion.go — the inclusion of the function field of an object
// as a lift of a valuation ring, and the faithfulness of a lift: two
// parallel morphisms that agree after it are equal.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceInclusionLift — the inclusion of the function field of an object in the ambient field is a lift of every set that holds one of the object's chart rings: it is a ring homomorphism of a subfield, zero off it, and the identity on the chart rings and on the base's charts, which they hold.
var PlaceInclusionLift = placeInclusionLiftThm{family.Add(registry.ProofEntry{
	Name: "PlaceInclusionLift",
	Key:  "prop_668908999af04311",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀V:set(A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"fst(U) ⊆ V ∨ fst(snd(U)) ⊆ V",
		},
		Conclusion: "«embed» ∈ «placeLifts»(V, U)",
		Abbrev: Abbrev{
			// The inclusion of the function field of U in the ambient field, zero off it.
			{Name: "embed", Text: "normalize_on(etale_chart_field(«separableField», U), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[etaleChart],
		isObject Fact,
		V *Expr[Set[A]],
		holdsChart Fact,
	) {
		F := a.TermAs[FieldOps[A]]("«separableField»")
		functions_ := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		zero := a.TermAs[A]("«separableField».zero")
		identity := a.TermAs[Fun[A, A]]("λa:A. a")
		rings := a.Conjuncts(
			GroupPremises(isObject, curve_etale_objects.PlaceChartRings.Read(curveFact).At(U)),
			"the ambient field is a field",
			"the first chart ring is a subring",
			"the second chart ring is a subring",
			"the overlap ring is a subring",
			"the first chart ring holds the base's first chart",
			"the second chart ring holds the base's second chart",
			"the first chart ring lies in the overlap ring",
			"the second chart ring lies in the overlap ring",
			"the parameter lies in the first chart ring",
			"its inverse lies in the second chart ring",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with the parameter inverted",
			"the overlap ring is the second chart ring with the inverse inverted",
			"the function field is a subfield of the ambient field",
			"the function field holds the overlap ring")
		onField := a.Have(
			"on the function field the inclusion is the identity",
			"∀a:A. a ∈ etale_chart_field(«separableField», U) ⇒ «embed»(a) = a",
			By(functions.NormalizeOnIn))
		hom := a.Have(
			"the inclusion of a subfield is a ring homomorphism, "+
				"and stays one when set to zero off the subfield",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U)), "+
				"    field_ring(«separableField»), "+
				"    «embed»)",
			By(
				rings[0],
				rings[13],
				ring_homomorphism.SubfieldInclusionHom.At(F, functions_),
				ring_homomorphism.RingHomNormalize.At(
					a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», U))"),
					a.TermAs[RingOps[A]]("field_ring(«separableField»)"),
					zero,
					identity)))
		normalized := a.Have(
			"setting to zero off the function field twice is setting once",
			"«embed» = normalize_on(etale_chart_field(«separableField», U), «separableField».zero, «embed»)",
			By(functions.NormalizeOnIdempotent.At(functions_, zero, identity)))
		fixed := a.Have(
			"the base's charts lie in the chart rings, hence in the function field",
			"∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ «embed»(x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inBase := b.Assume()
				inField := b.Have(
					"a member of a base chart lies in the function field",
					"x ∈ etale_chart_field(«separableField», U)",
					BySets(inBase, rings[4], rings[5], rings[6], rings[7], rings[14]))
				b.Show(
					"where the inclusion is the identity",
					By(inField, onField.At(x)))
			}))
		centred := a.Have(
			"the chart ring that V holds is its own image",
			"image(«embed», fst(U)) ⊆ V ∨ image(«embed», fst(snd(U))) ⊆ V",
			holdsChart.SplitDisj(
				LeftHolds(
					"V holds the first chart ring",
					Given(func(b *Argument, first Fact) {
						fixes := b.Have(
							"the inclusion is the identity on the first chart ring",
							"∀a:A. a ∈ fst(U) ⇒ «embed»(a) = a",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("a")
								member := c.Assume()
								inField := c.Have(
									"the first chart ring lies in the function field",
									"a ∈ etale_chart_field(«separableField», U)",
									BySets(member, rings[6], rings[14]))
								c.Show(
									"where the inclusion is the identity",
									By(inField, onField.At(x)))
							}))
						b.Show(
							"so its image is itself, which V holds",
							BySets(first, fixes))
					})),
				RightHolds(
					"V holds the second chart ring",
					Given(func(b *Argument, second Fact) {
						fixes := b.Have(
							"the inclusion is the identity on the second chart ring",
							"∀a:A. a ∈ fst(snd(U)) ⇒ «embed»(a) = a",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("a")
								member := c.Assume()
								inField := c.Have(
									"the second chart ring lies in the function field",
									"a ∈ etale_chart_field(«separableField», U)",
									BySets(member, rings[7], rings[14]))
								c.Show(
									"where the inclusion is the identity",
									By(inField, onField.At(x)))
							}))
						b.Show(
							"so its image is itself, which V holds",
							BySets(second, fixes))
					}))))
		a.Show(
			"the four conditions of a lift",
			Unfold(curve_etale_objects.EtalePlaceLiftsDef),
			BySets(normalized, hom, fixed, centred))
	}),
})}

// PlaceLiftFaithful — two parallel morphisms of the étale site that agree after a lift of their source are equal: a lift is a homomorphism of a field, hence injective, and the maps of the two morphisms take values in that field and are zero off the function field of the target.
var PlaceLiftFaithful = placeLiftFaithfulThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftFaithful",
	Key:  "prop_3a356a58058cc0b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀V:set(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀y:(A → A).",
		Hypotheses: []string{
			"f ∈ «etaleSite».morphisms ∧ " +
				"g ∈ «etaleSite».morphisms ∧ " +
				"f.source = g.source ∧ " +
				"f.target = g.target ∧ " +
				"y ∈ «placeLifts»(V, f.source) ∧ " +
				"y ∘ f.map = y ∘ g.map",
		},
		Conclusion: "f = g",
	}, func(
		a *Argument,
		curveFact Fact,
		V *Expr[Set[A]],
		f, g *Expr[etaleArrow],
		y *Arrow[A, A],
		parallel Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		t := curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		source := a.TermAs[etaleChart]("f.source")
		sourceField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
		targetField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
		zero := a.TermAs[A]("«separableField».zero")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		gMap := a.TermAs[Fun[A, A]]("g.map")
		given := a.Conjuncts(
			parallel,
			"f is a morphism",
			"g is a morphism",
			"they have one source",
			"they have one target",
			"y is a lift of V to the source",
			"they agree after y")
		fArrow := a.Have(
			"the first morphism has an object as source and an embedding as map",
			"f.source ∈ «etaleSite».objects ∧ "+
				"etale_chart_embedding(«separableField», "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    f.source, "+
				"    f.target, "+
				"    f.map)",
			By(given[0], curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f)))
		gArrow := a.Have(
			"the second morphism has an embedding between the same objects as map",
			"etale_chart_embedding(«separableField», "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    f.source, "+
				"    f.target, "+
				"    g.map)",
			By(
				given[1],
				given[2],
				given[3],
				curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, g)))
		fParts := a.Conjuncts(
			a.Have(
				"the map of the first morphism",
				"f.map = "+
					"normalize_on(etale_chart_field(«separableField», f.target), «separableField».zero, f.map) ∧ "+
					"ring_homomorphism( "+
					"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.target)), "+
					"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source)), "+
					"    f.map)",
				BySets(a.Unfolded(fArrow, curve_etale_objects.EtaleChartEmbeddingDef))),
			"the first map is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source")
		gParts := a.Conjuncts(
			a.Have(
				"the map of the second morphism",
				"g.map = "+
					"normalize_on(etale_chart_field(«separableField», f.target), «separableField».zero, g.map) ∧ "+
					"ring_homomorphism( "+
					"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.target)), "+
					"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source)), "+
					"    g.map)",
				BySets(a.Unfolded(gArrow, curve_etale_objects.EtaleChartEmbeddingDef))),
			"the second map is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source")
		rings := a.Have(
			"the ambient field is a field and the function field of the source a subfield of it",
			"field_on(«separableField») ∧ "+
				"subfield(«separableField», etale_chart_field(«separableField», f.source))",
			By(fArrow, curve_etale_objects.PlaceChartRings.Read(curveFact).At(source)))
		hom := a.Have(
			"the lift is a ring homomorphism of the function field of the source",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source)), "+
				"    field_ring(«separableField»), "+
				"    y)",
			BySets(a.Unfolded(given[4], curve_etale_objects.EtalePlaceLiftsDef)))
		injective := a.Have(
			"a homomorphism of a field is injective",
			"injective_on(etale_chart_field(«separableField», f.source), y)",
			By(rings, hom, ring_homomorphism.SubfieldHomomorphismEmbedding.At(F, F, sourceField, y)))
		into := a.Have(
			"both maps send the function field of the target into that of the source",
			Statement{
				Binders: "∀a:A.",
				Hypotheses: []string{
					"a ∈ etale_chart_field(«separableField», f.target)",
				},
				Conclusion: "f.map(a) ∈ etale_chart_field(«separableField», f.source) ∧ " +
					"g.map(a) ∈ etale_chart_field(«separableField», f.source)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("a")
				inside := b.Assume()
				b.Show(
					"a ring homomorphism maps its ring into its target",
					By(
						inside,
						fParts[1],
						gParts[1],
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.target))"),
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source))"),
							fMap,
							x),
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.target))"),
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source))"),
							gMap,
							x)))
			}))
		pushed := a.Have(
			"the two maps have the same values under the lift",
			"∀a:A. y(f.map(a)) = y(g.map(a))",
			given[5].Simp(Fwd(functions.ComposeApply)),
			By(given[5]))
		values := a.Have(
			"injectivity of the lift identifies the values on the function field of the target",
			"∀a:A. a ∈ etale_chart_field(«separableField», f.target) ⇒ f.map(a) = g.map(a)",
			By(pushed, into, injective, functions.InjectiveOnDef))
		maps := a.Have(
			"two maps that are zero off the function field of the target and agree on it are equal",
			"f.map = g.map",
			By(values, fParts[0], gParts[0], functions.NormalizedEqIff.At(targetField, zero, fMap, gMap)))
		a.Show(
			"the two triples have the same source, target and map",
			By(given[2], given[3], maps, category.MorphismTripleData.Ext))
	}),
})}
