// point_rigidity.go — rigidity of maps out of a tower of standard étale
// extensions at a point with constant residues: two maps that agree on
// the base and carry the same elements into the ideal of the point agree
// everywhere, because a simple root is determined by its residue.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleMorphismsAgreeOnChart — two parallel morphisms of the étale site whose maps agree on one chart ring of their target are equal: the members of the function field of the target on which the maps agree form a subfield, which holds the chart ring and the inverse of the element the overlap ring inverts there, a fixed member of a base chart, so it holds the overlap ring, then the function field; and both maps are zero off it.
var EtaleMorphismsAgreeOnChart = etaleMorphismsAgreeOnChartThm{family.Add(registry.ProofEntry{
	Name: "EtaleMorphismsAgreeOnChart",
	Key:  "prop_a64a3d93f41fad24",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"f ∈ «etaleSite».morphisms ∧ " +
				"g ∈ «etaleSite».morphisms ∧ " +
				"f.source = g.source ∧ " +
				"f.target = g.target ∧ " +
				"((∀x:A. x ∈ fst(f.target) ⇒ f.map(x) = g.map(x)) ∨ " +
				"    (∀x:A. x ∈ fst(snd(f.target)) ⇒ f.map(x) = g.map(x)))",
		},
		Conclusion: "f = g",
		Abbrev: Abbrev{
			// The members of the function field of the target on which the two maps agree.
			{Name: "agree", Text: "{x:A | " +
				"    x ∈ etale_chart_field(«separableField», f.target) ∧ f.map(x) = g.map(x)}"},
		},
	}, func(
		a *Argument,
		x Fact,
		f, g *Expr[etaleArrow],
		parallel Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		algebraicallyClosed := curveX.Closed
		functionsSubfield := curveX.Subfield
		smooth := curveX.Smooth
		F := a.TermAs[FieldOps[A]]("«separableField»")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		target := a.TermAs[etaleChart]("f.target")
		source := a.TermAs[etaleChart]("f.source")
		targetField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
		zero := a.TermAs[A]("«separableField».zero")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		gMap := a.TermAs[Fun[A, A]]("g.map")
		agree := a.TermAs[Set[A]]("«agree»")
		inverse := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		given := a.Conjuncts(
			parallel,
			"f is a morphism",
			"g is a morphism",
			"they have one source",
			"they have one target",
			"their maps agree on one chart ring of the target")
		fArrow := a.Have(
			"f has objects as ends and an embedding as map",
			"f.source ∈ «etaleSite».objects ∧ "+
				"f.target ∈ «etaleSite».objects ∧ "+
				"etale_chart_embedding(«separableField», "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    f.source, "+
				"    f.target, "+
				"    f.map)",
			By(given[0], EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f)))
		gArrow := a.Have(
			"g has an embedding between the same objects as map",
			"etale_chart_embedding(«separableField», "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    f.source, "+
				"    f.target, "+
				"    g.map)",
			By(given[1], given[2], given[3], EtaleCategoryMorphismIff.At(F, t, chart0, chart1, g)))
		fParts := a.Conjuncts(
			a.Unfolded(fArrow, EtaleChartEmbeddingDef),
			"f.source is an object",
			"f.target is an object",
			"the map of f is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		gParts := a.Conjuncts(
			a.Unfolded(gArrow, EtaleChartEmbeddingDef),
			"the map of g is zero off the function field of the target",
			"it is a ring homomorphism into the function field of the source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		rings := a.Conjuncts(
			GroupPremises(fParts[1], PlaceChartRings.Read(x).At(target)),
			"the ambient field is a field",
			"the first chart ring is a subring",
			"the second chart ring is a subring",
			"the overlap ring is a subring",
			"the first chart ring holds the base's first chart",
			"the second chart ring holds the base's second chart",
			"the first chart ring lies in the overlap ring",
			"the second chart ring lies in the overlap ring",
			"t lies in the first chart ring",
			"its inverse lies in the second chart ring",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with t inverted",
			"the overlap ring is the second chart ring with the inverse of t inverted",
			"the function field is a subfield of the ambient field",
			"the function field holds the overlap ring")
		sourceField := a.Have(
			"the function field of the source is a subfield of the ambient field",
			"subfield(«separableField», etale_chart_field(«separableField», f.source))",
			By(fParts[0], PlaceChartRings.Read(x).At(source)))
		base := a.Have(
			"t lies in the base's first chart and its inverse in the second",
			"X.coordinate ∈ «geometricChart0» ∧ X.ambient.inv(X.coordinate) ∈ «geometricChart1»",
			By(
				algebraicallyClosed,
				functionsSubfield,
				smooth,
				geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				At(
					lattice_pair.BiaffineDef.Inst[A](),
					a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)"),
					chart0,
					chart1,
					t,
					a.TermAs[A]("«geometricFunctionField».inv(X.coordinate)"))))
		inAmbient := a.Have(
			"the function field of the target lies in the ambient field",
			"etale_chart_field(«separableField», f.target) ⊆ «separableField».carrier",
			By(rings[13], At(field.SubfieldDef.Inst[A](), F, targetField)))
		members := a.Have(
			"t and its inverse are members of the function field of the target and of the ambient field",
			"X.coordinate ∈ etale_chart_field(«separableField», f.target) ∧ "+
				"X.ambient.inv(X.coordinate) ∈ etale_chart_field(«separableField», f.target) ∧ "+
				"X.coordinate ∈ «separableField».carrier ∧ "+
				"X.ambient.inv(X.coordinate) ∈ «separableField».carrier",
			BySets(rings[8], rings[9], rings[6], rings[7], rings[14], inAmbient))
		nonzero := a.Have(
			"neither is zero, their product being one",
			"X.coordinate ≠ X.ambient.zero ∧ X.ambient.inv(X.coordinate) ≠ X.ambient.zero",
			ByArith(rings[0], members, rings[10]))
		fixed := a.Have(
			"both maps fix t and its inverse, members of the base's charts",
			"f.map(X.coordinate) = g.map(X.coordinate) ∧ "+
				"f.map(X.ambient.inv(X.coordinate)) = g.map(X.ambient.inv(X.coordinate))",
			BySets(base, fParts[4].At(t), fParts[4].At(inverse), gParts[2].At(t), gParts[2].At(inverse)))
		fields := a.Have(
			"the two function fields are fields, and the maps homomorphisms of them",
			"field_on(restrict_field(«separableField», etale_chart_field(«separableField», f.target))) ∧ "+
				"field_on(restrict_field(«separableField», etale_chart_field(«separableField», f.source))) ∧ "+
				"ring_homomorphism(field_ring( "+
				"        restrict_field(«separableField», etale_chart_field(«separableField», f.target))), "+
				"    field_ring( "+
				"        restrict_field(«separableField», etale_chart_field(«separableField», f.source))), "+
				"    f.map) ∧ "+
				"ring_homomorphism(field_ring( "+
				"        restrict_field(«separableField», etale_chart_field(«separableField», f.target))), "+
				"    field_ring( "+
				"        restrict_field(«separableField», etale_chart_field(«separableField», f.source))), "+
				"    g.map)",
			By(
				rings[0],
				rings[13],
				sourceField,
				fParts[3],
				gParts[1],
				field.SubfieldFieldOn,
				field.RestrictFieldRing))
		agreeField := a.Have(
			"the members of the function field of the target on which the maps agree form a subfield",
			"subfield(«separableField», «agree»)",
			By(
				rings[13],
				fields,
				ring_homomorphism.FieldMapEqualizerSubfield.At(
					a.TermAs[FieldOps[A]](
						"restrict_field(«separableField», etale_chart_field(«separableField», f.target))"),
					a.TermAs[FieldOps[A]](
						"restrict_field(«separableField», etale_chart_field(«separableField», f.source))"),
					fMap,
					gMap),
				field.SubfieldTrans.At(F, targetField, agree)))
		agreeLaws := a.Conjuncts(
			a.Unfolded(agreeField, field.SubfieldDef),
			"they lie in the ambient field",
			"they hold zero",
			"they hold one",
			"they are closed under sums",
			"they are closed under negatives",
			"they are closed under products",
			"they are closed under inverses")
		agreeRing := a.Have(
			"so they are a subring",
			"subring(field_ring(«separableField»), «agree»)",
			By(rings[0], agreeField, field.SubfieldSubring))
		parameters := a.Have(
			"t and its inverse lie where the maps agree",
			"X.coordinate ∈ «agree» ∧ X.ambient.inv(X.coordinate) ∈ «agree»",
			BySets(members, fixed))
		overlap := a.Have(
			"the maps agree on the overlap ring of the target",
			"snd(snd(f.target)) ⊆ «agree»",
			given[4].SplitDisj(
				LeftHolds(
					"they agree on the first chart ring, and the overlap ring is it with t inverted",
					Given(func(b *Argument, first Fact) {
						held := b.Have(
							"the first chart ring lies where they agree",
							"fst(f.target) ⊆ «agree»",
							BySets(first, rings[6], rings[14]))
						b.Show(
							"the inverse of t lies there too",
							By(
								rings[11],
								agreeRing,
								held,
								members,
								nonzero,
								parameters,
								At(ring_away.RingAwayLeast.Read(rings[0]), a.TermAs[Set[A]]("fst(f.target)"), agree, t)))
					})),
				RightHolds(
					"they agree on the second chart ring, and the overlap ring is it with the inverse of t inverted",
					Given(func(b *Argument, second Fact) {
						held := b.Have(
							"the second chart ring lies where they agree",
							"fst(snd(f.target)) ⊆ «agree»",
							BySets(second, rings[7], rings[14]))
						b.Show(
							"t, the inverse of the inverse of t, lies there too",
							By(
								rings[12],
								agreeRing,
								held,
								members,
								nonzero,
								parameters,
								At(field.InvInvOn.Read(rings[0]), t),
								At(
									ring_away.RingAwayLeast.Read(rings[0]),
									a.TermAs[Set[A]]("fst(snd(f.target))"),
									agree,
									inverse)))
					}))))
		everywhere := a.Have(
			"so on the whole function field of the target, the fractions of the overlap ring",
			"∀z:A. z ∈ etale_chart_field(«separableField», f.target) ⇒ f.map(z) = g.map(z)",
			Derive(func(b *Argument) {
				b.FixAs[A]("z")
				inField := b.Assume()
				reading := b.Conjuncts(
					b.Simplified(inField, Fwd(EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
					"z lies in the ambient field",
					"z is a fraction of the overlap ring")
				_, _, fraction := b.Unpack2As[A, A](reading[1], "u", "v")
				parts := b.Conjuncts(
					fraction,
					"u lies in the overlap ring",
					"v lies in the overlap ring",
					"v is not zero",
					"z times v is u")
				nonzeroDenominator := b.Have(
					"v is a nonzero element",
					"v ≠ «separableField».zero",
					BySets(parts[2]))
				quotient := b.Have(
					"u and v lie where the maps agree, v nonzero, and z is u over v",
					"u ∈ «agree» ∧ v ∈ «agree» ∧ v ∈ «separableField».carrier ∧ u ∈ «separableField».carrier",
					BySets(parts[0], parts[1], overlap, agreeLaws[0]))
				inverseHeld := b.Have(
					"the inverse of v lies where they agree",
					"«separableField».inv(v) ∈ «agree»",
					By(quotient, agreeLaws[6].At(b.TermAs[A]("v"))))
				product := b.Have(
					"so does u times it",
					"u * «separableField».inv(v) ∈ «agree»",
					By(
						quotient,
						inverseHeld,
						agreeLaws[5].At(b.TermAs[A]("u"), b.TermAs[A]("«separableField».inv(v)"))))
				equal := b.Have(
					"which is z",
					"z = u * «separableField».inv(v)",
					ByArith(rings[0], reading[0], quotient, nonzeroDenominator, parts[3]))
				b.Show(
					"z lies where the maps agree",
					BySets(equal, product))
			}))
		maps := a.Have(
			"two maps zero off the function field of the target and equal on it are equal",
			"f.map = g.map",
			By(everywhere, fParts[2], gParts[0], functions.NormalizedEqIff.At(targetField, zero, fMap, gMap)))
		a.Show(
			"the two triples have the same source, target and map",
			By(given[2], given[3], maps, category.MorphismTripleData.Ext))
	}),
})}
