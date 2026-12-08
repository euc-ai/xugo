// The closed points over one point of the geometric curve: for two ideals I₀
// and I₁ of the base's charts, the closed points of an object that cut them
// out, under the image of points along morphisms, are a copresheaf on the
// étale site.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// closedFibreCopresheaf — The closed points of the objects of the étale site that cut out two given ideals in the charts of the geometric curve are a copresheaf under the image of points.
var closedFibreCopresheaf = closedFibreCopresheafThm{family.Add(registry.ProofEntry{
	Name: "closedFibreCopresheaf",
	Key:  "prop_2b4e63a4ecdefb64",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀I₀ I₁:set(A).",
		Conclusion: "site_copresheaf(«etaleSite», «fibre», etale_point_image)",
		Abbrev: Abbrev{
			// The closed points of an object that cut out I₀ and I₁ in the base's two charts.
			{Name: "fibre", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    {z:prod(set(A), set(A)) | " +
				"        z ∈ etale_chart_points(«separableField», W) ∧ " +
				"        fst(z) ∩ «geometricChart0» = I₀ ∧ " +
				"        snd(z) ∩ «geometricChart1» = I₁}"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		I0, I1 *Expr[Set[A]],

	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		ambient, t := curveX.Ambient, curveX.Coordinate
		site0 := a.TermAs[FieldOps[A]]("«separableField»")
		X := a.TermAs[Set[A]]("«geometricChart0»")
		Y := a.TermAs[Set[A]]("«geometricChart1»")
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		setup := a.Have(
			"the site is a category and its ambient field a field",
			"category(«etaleSite») ∧ field_on(«separableField»)",
			By(
				ambient,
				curve_etale_objects.EtaleSiteCategory.Read(curveFact),
				curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		push := a.Have(
			"the image of a point of the fibre is a point of the fibre",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀x:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"x ∈ «fibre»(«etaleSite».source(f))",
				},
				Conclusion: "etale_point_image(f, x) ∈ «fibre»(«etaleSite».target(f))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				x := b.FixAs[etalePoint]("x")
				given := b.Assume()
				inFibre := b.Have(
					"x is a closed point of the source of f that cuts out the two ideals",
					"x ∈ etale_chart_points(«separableField», f.source) ∧ "+
						"fst(x) ∩ «geometricChart0» = I₀ ∧ "+
						"snd(x) ∩ «geometricChart1» = I₁",
					BySets(given))
				image := b.Have(
					"its image is a closed point of the target that cuts out the ideals x does",
					"etale_point_image(f, x) ∈ etale_chart_points(«separableField», f.target) ∧ "+
						"fst(etale_point_image(f, x)) ∩ «geometricChart0» = fst(x) ∩ «geometricChart0» ∧ "+
						"snd(etale_point_image(f, x)) ∩ «geometricChart1» = snd(x) ∩ «geometricChart1»",
					By(
						ambient,
						setup,
						given,
						inFibre,
						curve_etale_objects.EtaleMorphismKeepsOrders.Read(curveFact).At(
							b.TermAs[etaleChart]("f.target"), f),
						curve_etale_objects.EtalePointImageBase.At(site0, t, X, Y, f, x)))
				b.Show(
					"so the image lies in the fibre over the target",
					BySets(inFibre, image))
			}))
		identity := a.Have(
			"the image along an identity is the point",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). ∀x:prod(set(A), set(A)).",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"x ∈ «fibre»(U)",
				},
				Conclusion: "etale_point_image(«etaleSite».identity(U), x) = x",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[etaleChart]("U")
				x := b.FixAs[etalePoint]("x")
				given := b.Assume()
				point := b.Have(
					"U is a chart pair and x a closed point of it",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U) ∧ "+
						"x ∈ etale_chart_points(«separableField», U)",
					BySets(given))
				b.Show(
					"the identity of the function field fixes the chart rings",
					By(setup, point, curve_etale_objects.EtalePointImageIdentity.At(site0, t, X, Y, U, x)))
			}))
		composite := a.Have(
			"the image along a composite is the image of the image",
			Statement{
				Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀x:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"g ∈ «etaleSite».morphisms",
					"«etaleSite».target(f) = «etaleSite».source(g)",
					"x ∈ «fibre»(«etaleSite».source(f))",
				},
				Conclusion: "etale_point_image(«etaleSite».compose(g, f), x) = " +
					"etale_point_image(g, etale_point_image(f, x))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				g := b.FixAs[etaleArrow]("g")
				x := b.FixAs[etalePoint]("x")
				given := b.Assume()
				source := b.TermAs[etaleChart]("f.source")
				b.Show(
					"the ends are those the triples record, and the map of g carries chart rings into chart rings",
					By(
						given,
						curve_etale_objects.EtaleCategoryOperations.At(site0, t, X, Y, f, g, source),
						curve_etale_objects.EtaleCategoryOperations.At(site0, t, X, Y, g, g, source),
						curve_etale_objects.EtalePointImageCompose.At(site0, t, X, Y, f, g, x)))
			}))
		a.Show(
			"these are the clauses of a copresheaf",
			By(
				setup,
				push,
				identity,
				composite,
				site_points.SiteCopresheafDef.At(
					C,
					a.TermAs[Fun[etaleChart, Set[etalePoint]]]("«fibre»"),
					a.TermAs[Fun2[etaleArrow, etalePoint, etalePoint]]("etale_point_image"))))
	}),
})}
