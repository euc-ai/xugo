// automorphism_curve.go — the action of an automorphism of the ambient field
// read at the geometric curve: an automorphism of the separable closure of
// its function field that maps the two charts onto themselves is a chart
// automorphism of a field in which the curve is biaffine, so it acts on the
// étale site of the curve, as an automorphism of the site along which the
// geometric points are transported.

package curve_etale_automorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparableClosureChartAutomorphism — An automorphism of the separable closure of the geometric function field that maps the two charts of the geometric curve onto themselves is a chart automorphism of the separable closure, a field in which the geometric curve is biaffine.
var SeparableClosureChartAutomorphism = separableClosureChartAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "SeparableClosureChartAutomorphism",
	Key:  "prop_4ff84fa88e52a52c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»))",
			"image(permutation_map(p), «geometricChart0») = «geometricChart0»",
			"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
		},
		Conclusion: "field_on(«separableField») ∧ " +
			"«geometricOverlap» ⊆ «separableField».carrier ∧ " +
			"biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), " +
			"    «geometricChart0», " +
			"    «geometricChart1», " +
			"    X.coordinate, " +
			"    «separableField».inv(X.coordinate)) ∧ " +
			"chart_automorphism(«separableField», " +
			"    «geometricChart0», " +
			"    «geometricChart1», " +
			"    «geometricOverlap», " +
			"    permutation_map(p))",
	},
		func(
			a *Argument,
			x Fact,
			p *Expr[Permutation[A]],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			overlap := a.TermAs[Set[A]]("«geometricOverlap»")
			curve := a.Have(
				"the geometric function field is a subfield of M, over "+
					"which the geometric curve is a curve over the line",
				"subfield(X.ambient, «geometricField») ∧ "+
					"curve_over_line(«geometricFunctionField», "+
					"    algebraic_elements(X.ambient, X.constants), "+
					"    X.coordinate, "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    «geometricOverlap»)",
				By(geometric_curve.GeometricCurveNormal.Read(x)))
			separable := a.Have(
				"the separable closure is a subfield of M that holds the geometric function field",
				"subfield(X.ambient, separable_closure(X.ambient, «geometricField»)) ∧ "+
					"«geometricField» ⊆ separable_closure(X.ambient, «geometricField»)",
				By(
					curveX.Closed,
					curve,
					separable_closure.SeparableClosureSubfield.Read(M).At(a.TermAs[Set[A]]("«geometricField»"))))
			isField := a.Have(
				"so the separable closure is a field",
				"field_on(«separableField»)",
				By(separable, field.SubfieldFieldOn.Read(M).At(closure)))
			inFunctionField := a.Have(
				"the overlap ring lies in the geometric function field, where the curve is biaffine at t",
				"«geometricOverlap» ⊆ «geometricField» ∧ "+
					"biaffine(restrict_ring(field_ring(«geometricFunctionField»), «geometricOverlap»), "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    X.coordinate, "+
					"    «geometricFunctionField».inv(X.coordinate))",
				By(
					curve,
					At(
						algebraic_curve.CurveOverLineDef.Inst[A](),
						a.TermAs[FieldOps[A]]("«geometricFunctionField»"),
						a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
						t,
						chart0,
						chart1,
						overlap)))
			parts := a.Conjuncts(
				inFunctionField,
				"the overlap ring lies in the geometric function field",
				"the geometric curve is biaffine in its function field")
			overlapIn := a.Have(
				"the overlap ring lies in the separable closure",
				"«geometricOverlap» ⊆ «separableField».carrier",
				BySets(parts[0], separable))
			inOperations := a.Simplified(
				parts[1],
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RestrictRingDef))
			biaffine := a.Have(
				"the curve is biaffine in the separable closure, whose operations are those of M",
				"biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    X.coordinate, "+
					"    «separableField».inv(X.coordinate))",
				Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldRingDef), Fwd(module_record.RestrictRingDef)),
				By(inOperations))
			iso := a.Have(
				"the automorphism is a ring automorphism of the separable closure",
				"ring_isomorphism(field_ring(«separableField»), field_ring(«separableField»), permutation_map(p))",
				By(
					separable,
					given,
					field_automorphism.AutomorphismRingIsomorphism.Read(M).At(a.TermAs[Set[A]]("∅"), closure, p)))
			overlapKept := a.Have(
				"the automorphism maps the overlap ring onto itself, as it does the two charts",
				"image(permutation_map(p), «geometricOverlap») = «geometricOverlap»",
				By(
					overlapIn,
					biaffine,
					iso,
					given,
					invertible_lattice_pair.OverlapImage.Read(isField).At(t, chart0, chart1, overlap, p)))
			a.Show(
				"a ring automorphism that keeps the three rings is a chart automorphism",
				By(
					isField,
					overlapIn,
					biaffine,
					iso,
					overlapKept,
					given,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						a.TermAs[FieldOps[A]]("«separableField»"),
						chart0,
						chart1,
						overlap,
						a.TermAs[Fun[A, A]]("permutation_map(p)"))))
		}),
})}

// ChartAutomorphismActs — An automorphism of the ambient field that maps the two charts of the geometric curve onto themselves induces an automorphism of the étale site, with its covers, closed points, orders and geometric points.
var ChartAutomorphismActs = chartAutomorphismActsThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismActs",
	Key:  "prop_c8b0d6ebbca477ed",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»))",
			"image(permutation_map(p), «geometricChart0») = «geometricChart0»",
			"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
		},
		Conclusion: "functor(«etaleSite», «etaleSite», «transport») ∧ " +
			"injective_on(«etaleSite».objects, «transport».obj) ∧ " +
			"image(«transport».obj, «etaleSite».objects) = «etaleSite».objects ∧ " +
			"injective_on(«etaleSite».morphisms, «transport».map) ∧ " +
			"image(«transport».map, «etaleSite».morphisms) = «etaleSite».morphisms ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «etaleSite».objects ⇒ " +
			"    «etaleCovers»(«transport».obj(U)) = " +
			"    {image(«transport».map, S):set( " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
			"        S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
			"        S ∈ «etaleCovers»(U)}) ∧ " +
			"«transport».obj(«geometricBase») = «geometricBase» ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «etaleSite».objects ⇒ " +
			"    etale_chart_field(«separableField», «transport».obj(U)) = " +
			"    image(permutation_map(p), etale_chart_field(«separableField», U)) ∧ " +
			"    etale_chart_points(«separableField», «transport».obj(U)) = " +
			"    image(lattice_pair_image(permutation_map(p)), etale_chart_points(«separableField», U)) ∧ " +
			"    (∀P:prod(set(A), set(A)). ∀g:A. " +
			"        P ∈ etale_chart_points(«separableField», U) ∧ " +
			"        g ∈ etale_chart_field(«separableField», U) ∧ " +
			"        g ≠ X.ambient.zero ⇒ " +
			"        «orderAt»(«transport».obj(U), " +
			"            lattice_pair_image(permutation_map(p), P), " +
			"            permutation_map(p, g)) = " +
			"        «orderAt»(U, P, g))) ∧ " +
			"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀Q:prod(set(A), set(A)). " +
			"    f ∈ «etaleSite».morphisms ∧ Q ∈ etale_chart_points(«separableField», f.source) ⇒ " +
			"    etale_point_image(«transport».map(f), lattice_pair_image(permutation_map(p), Q)) = " +
			"    lattice_pair_image(permutation_map(p), etale_point_image(f, Q))) ∧ " +
			"(∀V:set(A). " +
			"    V ∈ «places» ⇒ " +
			"    image(permutation_map(p), V) ∈ «places» ∧ " +
			"    (∀U:prod(set(A), prod(set(A), set(A))). " +
			"        U ∈ «etaleSite».objects ⇒ " +
			"        «placeLifts»(image(permutation_map(p), V), «transport».obj(U)) = " +
			"        {permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)):A → A | " +
			"            ι:A → A | " +
			"            ι ∈ «placeLifts»(V, U)}))",
		Abbrev: Abbrev{
			{Name: "transport", Text: "curve_etale_automorphism(«separableField», p)"},
		},
	},
		func(
			a *Argument,
			x Fact,
			p *Expr[Permutation[A]],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			overlap := a.TermAs[Set[A]]("«geometricOverlap»")
			data := a.Have(
				"the separable closure is a field in which the geometric "+
					"curve is biaffine, and the automorphism keeps its three rings",
				"field_on(«separableField») ∧ "+
					"«geometricOverlap» ⊆ «separableField».carrier ∧ "+
					"biaffine(restrict_ring(field_ring(«separableField»), «geometricOverlap»), "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    X.coordinate, "+
					"    «separableField».inv(X.coordinate)) ∧ "+
					"chart_automorphism(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    «geometricOverlap», "+
					"    permutation_map(p))",
				By(given, SeparableClosureChartAutomorphism.Read(x).At(p)))
			parts := a.Conjuncts(
				data,
				"the separable closure is a field",
				"the overlap ring lies in the separable closure",
				"the geometric curve is biaffine in the separable closure",
				"the automorphism is a chart automorphism of the separable closure")
			closure, overlapIn, biaffine, automorphism := parts[0], parts[1], parts[2], parts[3]
			isCategory := a.Have(
				"the étale site is a category",
				"category(«etaleSite»)",
				By(curve_etale_objects.EtaleSiteCategory.Read(x)))
			functorial := a.Have(
				"the transport is a functor of the site",
				"functor(«etaleSite», «etaleSite», «transport»)",
				By(
					overlapIn,
					biaffine,
					automorphism,
					isCategory,
					AutomorphismTransportFunctor.Read(closure).At(t, chart0, chart1, overlap, p)))
			bijective := a.Have(
				"the transport is bijective on objects and on morphisms",
				"injective_on(«etaleSite».objects, «transport».obj) ∧ "+
					"image(«transport».obj, «etaleSite».objects) = «etaleSite».objects ∧ "+
					"injective_on(«etaleSite».morphisms, «transport».map) ∧ "+
					"image(«transport».map, «etaleSite».morphisms) = «etaleSite».morphisms",
				By(
					overlapIn,
					biaffine,
					automorphism,
					AutomorphismTransportBijective.Read(closure).At(t, chart0, chart1, overlap, p)))
			coverings := a.Have(
				"the covering families of a transported object are the transported covering families",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
					},
					Conclusion: "«etaleCovers»(«transport».obj(U)) = " +
						"{image(«transport».map, S):set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
						"    S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
						"    S ∈ «etaleCovers»(U)}",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					b.Show(
						"the transport of covering families at this object",
						By(
							overlapIn,
							biaffine,
							automorphism,
							object,
							AutomorphismTransportCovers.Read(closure).At(t, chart0, chart1, overlap, p, U)))
				}))
			baseFixed := a.Have(
				"the transport fixes the geometric curve",
				"«transport».obj(«geometricBase») = «geometricBase»",
				By(
					automorphism,
					AutomorphismTransportFixesBase.At(
						a.TermAs[FieldOps[A]]("«separableField»"), chart0, chart1, overlap, p)))
			chartData := a.Have(
				"function fields, closed points and orders are carried along the automorphism",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
					},
					Conclusion: "etale_chart_field(«separableField», «transport».obj(U)) = " +
						"image(permutation_map(p), etale_chart_field(«separableField», U)) ∧ " +
						"etale_chart_points(«separableField», «transport».obj(U)) = " +
						"image(lattice_pair_image(permutation_map(p)), etale_chart_points(«separableField», U)) ∧ " +
						"(∀P:prod(set(A), set(A)). ∀g:A. " +
						"    P ∈ etale_chart_points(«separableField», U) ∧ " +
						"    g ∈ etale_chart_field(«separableField», U) ∧ " +
						"    g ≠ X.ambient.zero ⇒ " +
						"    «orderAt»(«transport».obj(U), " +
						"        lattice_pair_image(permutation_map(p), P), " +
						"        permutation_map(p, g)) = " +
						"    «orderAt»(U, P, g))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					functionField := b.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
					fieldAndPoints := b.Have(
						"the function field and the closed points of the transport are the images",
						"etale_chart_field(«separableField», «transport».obj(U)) = "+
							"image(permutation_map(p), etale_chart_field(«separableField», U)) ∧ "+
							"etale_chart_points(«separableField», «transport».obj(U)) = "+
							"image(lattice_pair_image(permutation_map(p)), etale_chart_points(«separableField», U))",
						By(
							overlapIn,
							biaffine,
							automorphism,
							object,
							AutomorphismTransportChartData.Read(closure).At(t, chart0, chart1, overlap, p, U)))
					inM := b.Have(
						"the function field of an object is a subfield of M",
						"subfield(X.ambient, etale_chart_field(«separableField», U))",
						By(object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)))
					inClosure := b.Have(
						"the function field is made of fractions in the separable closure",
						"etale_chart_field(«separableField», U) ⊆ «separableField».carrier",
						Unfold(curve_etale_objects.EtaleChartFieldDef),
						Unfold(subring_localization.SubringLocalizationDef),
						BySets())
					subfield := b.Have(
						"so it is a subfield of the separable closure, whose operations are those of M",
						"subfield(«separableField», etale_chart_field(«separableField», U))",
						By(
							inM,
							inClosure,
							At(field.SubfieldDef.Inst[A](), b.TermAs[FieldOps[A]]("X.ambient"), functionField),
							At(field.SubfieldDef.Inst[A](), b.TermAs[FieldOps[A]]("«separableField»"), functionField)))
					orders := b.Have(
						"the order at the image point of the image function is the order at the point",
						Statement{
							Binders: "∀P:prod(set(A), set(A)). ∀g:A.",
							Hypotheses: []string{
								"P ∈ etale_chart_points(«separableField», U)",
								"g ∈ etale_chart_field(«separableField», U)",
								"g ≠ X.ambient.zero",
							},
							Conclusion: "«orderAt»(«transport».obj(U), " +
								"    lattice_pair_image(permutation_map(p), P), " +
								"    permutation_map(p, g)) = " +
								"«orderAt»(U, P, g)",
						},
						Derive(func(c *Argument) {
							P := c.FixAs[Prod[Set[A], Set[A]]]("P")
							g := c.FixAs[A]("g")
							at := c.Assume()
							c.Show(
								"the transport of orders at this point and this function",
								By(
									overlapIn,
									biaffine,
									automorphism,
									object,
									subfield,
									at,
									AutomorphismTransportOrder.Read(closure).At(t, chart0, chart1, overlap, p, U, P, g)))
						}))
					b.Show(
						"the three clauses at this object",
						By(fieldAndPoints, orders))
				}))
			pointImages := a.Have(
				"images of points commute with the transport",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"Q ∈ etale_chart_points(«separableField», f.source)",
					},
					Conclusion: "etale_point_image(«transport».map(f), lattice_pair_image(permutation_map(p), Q)) = " +
						"lattice_pair_image(permutation_map(p), etale_point_image(f, Q))",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					Q := b.FixAs[Prod[Set[A], Set[A]]]("Q")
					morphism := b.Assume()
					b.Show(
						"the transport of the image of this point under this morphism",
						By(
							overlapIn,
							biaffine,
							automorphism,
							morphism,
							AutomorphismTransportPointImage.Read(closure).At(t, chart0, chart1, overlap, p, f, Q)))
				}))
			places := a.Have(
				"geometric points and their lifts are carried along the automorphism",
				Statement{
					Binders: "∀V:set(A).",
					Hypotheses: []string{
						"V ∈ «places»",
					},
					Conclusion: "image(permutation_map(p), V) ∈ «places» ∧ " +
						"(∀U:prod(set(A), prod(set(A), set(A))). " +
						"    U ∈ «etaleSite».objects ⇒ " +
						"    «placeLifts»(image(permutation_map(p), V), «transport».obj(U)) = " +
						"    {permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)):A → A | " +
						"        ι:A → A | " +
						"        ι ∈ «placeLifts»(V, U)})",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					place := b.Assume()
					b.Show(
						"the transport of this geometric point and of its lifts",
						By(
							overlapIn,
							biaffine,
							automorphism,
							place,
							AutomorphismTransportPlaces.Read(closure).At(t, chart0, chart1, overlap, p, V)))
				}))
			a.Show(
				"the ten conjuncts, each the transport of one piece of the site's structure",
				By(functorial, bijective, coverings, baseFixed, chartData, pointImages, places))
		}),
	Reading: "The automorphism is one of the separable closure of the geometric function " +
		"field, the ambient field of the site, as a permutation of the type that is the " +
		"identity outside it; it need not fix the function field, and the Frobenius of the " +
		"geometric curve extended to the separable closure is the case in view. The first " +
		"six conjuncts are what site_transport asks of a functor apart from the sheaf. Only " +
		"the two charts are asked to be kept: the overlap ring is generated by them.",
})}

// chartAutomorphismActs reads ChartAutomorphismActs at an automorphism p of
// the separable closure that maps the two geometric charts onto themselves,
// given as the conjunction of the three, in its ten parts.
func chartAutomorphismActs(a *Argument, x Fact, p *Expr[Permutation[A]], given Fact) []Fact {
	return a.Conjuncts(
		GroupPremises(given, ChartAutomorphismActs.Read(x).At(p)),
		"the transport is a functor of the site",
		"one-to-one on objects",
		"onto the objects",
		"one-to-one on morphisms",
		"onto the morphisms",
		"carrying covering families onto covering families",
		"fixing the curve",
		"carrying function fields, closed points and orders",
		"carrying images of points",
		"and geometric points and their lifts")
}

// ChartAutomorphismSiteIsomorphism — an automorphism p of the separable
// closure that maps the two charts onto themselves induces an automorphism of
// the étale site: the transport is an isomorphism of the category onto itself
// that carries the covering families of each object onto those of its image
// (ChartAutomorphismActs).
var ChartAutomorphismSiteIsomorphism = chartAutomorphismSiteIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismSiteIsomorphism",
	Key:  "prop_e28958aa9a4339ea",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»))",
			"image(permutation_map(p), «geometricChart0») = «geometricChart0»",
			"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
		},
		Conclusion: "isomorphism_of_sites(«etaleSite», " +
			"    «etaleCovers», " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    curve_etale_automorphism(«separableField», p))",
	},
		func(
			a *Argument,
			x Fact,
			p *Expr[Permutation[A]],
			given Fact,
		) {
			acts := chartAutomorphismActs(a, x, p, given)
			a.Show(
				"the transport is an isomorphism of the category onto "+
					"itself carrying covering families onto covering families",
				site_isomorphism.IsomorphismOfSitesDef.Intro(
					Case(
						"a functor bijective on objects and on morphisms",
						category.IsomorphismOfCategoriesDef.Intro(By(acts[0], acts[1], acts[2], acts[3], acts[4]))),
					Case(
						"carrying covering families onto covering families",
						By(acts[5]))))
		}),
})}

// ChartAutomorphismPointsTransport — an automorphism of the separable closure
// that maps the two geometric charts onto themselves carries the family of
// places to itself, each place V to its image, and the lifts of V to an object
// to the lifts of the image to the transported object by conjugation; this is
// a transport of the points of the étale site along the automorphism of the
// site it induces.
var ChartAutomorphismPointsTransport = chartAutomorphismPointsTransportThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismPointsTransport",
	Key:  "prop_30f6789dac266bf6",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»))",
			"image(permutation_map(p), «geometricChart0») = «geometricChart0»",
			"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
		},
		Conclusion: "site_points_transport(«etaleSite», " +
			"    «places», " +
			"    «placeLifts», " +
			"    «liftImage», " +
			"    «places», " +
			"    «placeLifts», " +
			"    «liftImage», " +
			"    curve_etale_automorphism(«separableField», p), " +
			"    λV:set(A). image(permutation_map(p), V), " +
			"    λV:set(A). λW:prod(set(A), prod(set(A), set(A))). λι:(A → A). " +
			"        permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)))",
	},
		func(
			a *Argument,
			x Fact,
			p *Expr[Permutation[A]],
			given Fact,
		) {
			t := a.TermAs[A]("X.coordinate")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			overlap := a.TermAs[Set[A]]("«geometricOverlap»")
			separable := a.TermAs[FieldOps[A]]("«separableField»")
			inverse := a.TermAs[Permutation[A]]("permutation_inverse(p)")
			places := a.TermAs[Set[Set[A]]]("«places»")
			data := a.Conjuncts(
				GroupPremises(given, SeparableClosureChartAutomorphism.Read(x).At(p)),
				"the separable closure is a field",
				"the overlap ring lies in the separable closure",
				"the geometric curve is biaffine in the separable closure",
				"the automorphism is a chart automorphism of the separable closure")
			closure, automorphism := data[0], data[3]
			acts := chartAutomorphismActs(a, x, p, given)
			fields, placed := acts[7], acts[9]
			undo := a.Have(
				"the inverse is a chart automorphism of the separable closure",
				"chart_automorphism(«separableField», "+
					"    «geometricChart0», "+
					"    «geometricChart1», "+
					"    «geometricOverlap», "+
					"    permutation_map(permutation_inverse(p)))",
				By(automorphism, AutomorphismTransportInverse.Read(closure).At(t, chart0, chart1, overlap, p)))
			imagesOneToOne := a.Have(
				"the image map is one-to-one on the places: two sets with one image under a permutation are equal",
				"injective_on(«places», λV:set(A). image(permutation_map(p), V))",
				By(functions.InjectiveOnDef, symmetric_group.PermutationImageEq))
			back := a.Have(
				"the inverse carries a place to a place",
				"∀V:set(A). V ∈ «places» ⇒ image(permutation_map(permutation_inverse(p)), V) ∈ «places»",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					place := b.Assume()
					b.Show(
						"the inverse is a chart automorphism, and a chart automorphism carries places to places",
						By(undo, place, PlaceImage.Read(closure).At(chart0, chart1, overlap, V, inverse)))
				}))
			into := a.Have(
				"the image maps of the permutation and of its inverse carry the places into the places",
				"image(λV:set(A). image(permutation_map(p), V), «places») ⊆ «places» ∧ "+
					"image(λV:set(A). image(permutation_map(permutation_inverse(p)), V), «places») ⊆ «places»",
				By(placed, back, set_image.ImageSubsetIff))
			onto := a.Have(
				"the image map carries the places onto the places, the image map of the inverse undoing it",
				"image(λV:set(A). image(permutation_map(p), V), «places») = «places»",
				By(
					into,
					symmetric_group.PermutationImageInverse,
					set_image.ImageEqOfSection.At(
						a.TermAs[Fun[Set[A], Set[A]]]("λV:set(A). image(permutation_map(p), V)"),
						a.TermAs[Fun[Set[A], Set[A]]]("λV:set(A). image(permutation_map(permutation_inverse(p)), V)"),
						places,
						places)))
			unconjugate := a.Have(
				"conjugating by the inverse undoes conjugating by the permutation",
				"∀ι:A → A. "+
					"    permutation_map(permutation_inverse(p)) ∘ "+
					"    (permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))) ∘ "+
					"    permutation_map(p) = "+
					"    ι",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, A]]("ι")
					b.Show(
						"at each point the inverse undoes the permutation",
						Funext(),
						By(functions.ComposeApply, symmetric_group.MapInverse))
				}))
			fibres := a.Have(
				"conjugation carries the lifts of a place to an object "+
					"one-to-one onto the lifts of its image to the transported object",
				Statement{
					Binders: "∀V:set(A). ∀W:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"V ∈ «places»",
						"W ∈ «etaleSite».objects",
					},
					Conclusion: "injective_on(«placeLifts»(V, W), " +
						"    λι:A → A. permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))) ∧ " +
						"image(λι:A → A. permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)), " +
						"    «placeLifts»(V, W)) = " +
						"«placeLifts»(image(permutation_map(p), V), curve_etale_automorphism(«separableField», p).obj(W))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					W := b.FixAs[etaleChart]("W")
					in := b.Conjuncts(
						b.Assume(),
						"V is a place",
						"W is an object of the site")
					lifts := b.Conjuncts(
						GroupPremises(in[0], placed.At(V)),
						"the image of V is a place",
						"its lifts to a transported object are the conjugates of the lifts of V")
					b.Show(
						"conjugation is one-to-one, and the conjugates of the lifts of V are the lifts of its image",
						SplitConjAll(
							Case(
								"conjugation is one-to-one, conjugation by the inverse undoing it",
								By(unconjugate, functions.InjectiveOnDef)),
							Case(
								"the conjugates of the lifts are their image under conjugation",
								By(
									in[1],
									lifts[1].At(W),
									set_image.SimpleImage.At(
										b.TermAs[Fun[Fun[A, A], Fun[A, A]]](
											"λι:A → A. permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))"),
										b.TermAs[Set[Fun[A, A]]]("«placeLifts»(V, W)"))))))
				}))
			inverseHom := a.Have(
				"the inverse is a ring homomorphism of the separable closure",
				"ring_homomorphism(field_ring(«separableField»), "+
					"    field_ring(«separableField»), "+
					"    permutation_map(permutation_inverse(p)))",
				By(invertible_lattice_pair.ChartAutomorphismParts.Read(undo)))
			natural := a.Have(
				"conjugation commutes with pushing a map forward along a morphism",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀ι:A → A.",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
					},
					Conclusion: "permutation_map(p) ∘ (ι ∘ f.map) ∘ permutation_map(permutation_inverse(p)) = " +
						"(permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))) ∘ " +
						"curve_etale_automorphism(«separableField», p).map(f).map",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					b.FixAs[Fun[A, A]]("ι")
					morphism := b.Assume()
					target := b.TermAs[etaleChart]("f.target")
					targetField := b.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
					ends := b.Have(
						"the target of f is an object of the site, and the map of f is zero off its function field",
						"f.target ∈ «etaleSite».objects ∧ "+
							"f.map = normalize_on(etale_chart_field(«separableField», f.target), «separableField».zero, f.map)",
						By(
							morphism,
							curve_etale_objects.EtaleCategoryMorphismIff.At(separable, t, chart0, chart1, f),
							curve_etale_objects.EtaleChartEmbeddingDef.At(
								separable,
								chart0,
								chart1,
								b.TermAs[etaleChart]("f.source"),
								target,
								b.TermAs[Fun[A, A]]("f.map"))))
					transported := b.Have(
						"the transport of f has the conjugate of its map, cut off "+
							"to zero off the image of the function field of its target",
						"curve_etale_automorphism(«separableField», p).map(f).map = "+
							"normalize_on(image(permutation_map(p), etale_chart_field(«separableField», f.target)), "+
							"    «separableField».zero, "+
							"    permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p)))",
						By(ends, fields.At(target), TransportValues.At(separable, p, target, f), category.TripleMapDef))
					b.Show(
						"read at each point, on the image of the function field of the target and off it",
						Simp(Fwd(transported), Fwd(functions.ComposeApply), Fwd(functions.NormalizeOnDef)),
						Funext(),
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							c.Cases(
								c.TermAs[Bool]("y ∈ image(permutation_map(p), etale_chart_field(«separableField», f.target))"))
							c.When(
								"on the image of the function field both sides are the lift at the "+
									"preimage of y pushed along f, the inverse undoing the permutation",
								func(d *Argument, inside Fact) {
									d.Show(
										"the inverse undoes the permutation at the value of f",
										By(
											inside,
											symmetric_group.MapInverse.At(
												p,
												d.TermAs[A]("f.map(permutation_map(permutation_inverse(p), y))"))))
								})
							c.Otherwise(
								"off it the preimage of y lies off the function field of the "+
									"target, where the map of f is zero, and the inverse keeps zero",
								func(d *Argument, outside Fact) {
									d.Show(
										"both sides are the image of the lift at zero",
										By(
											outside,
											ends,
											ring_homomorphism.MapZero.Read(inverseHom),
											symmetric_group.PermutationImageMember.At(p, targetField, y),
											functions.NormalizeOnOut.At(
												targetField,
												d.TermAs[A]("«separableField».zero"),
												d.TermAs[Fun[A, A]]("f.map"),
												d.TermAs[A]("permutation_map(permutation_inverse(p), y)"))))
								})
						}))
				}))
			a.Show(
				"the image map on places and conjugation on lifts "+
					"transport the points along the automorphism of the site",
				site_isomorphism.SitePointsTransportDef.Intro(By(imagesOneToOne, onto, fibres, natural)))
		}),
})}
