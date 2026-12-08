// divisor_points.go — the closed points of the objects, with the point images,
// form a copresheaf on the site.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorPointsCopresheaf — The closed points of the objects of the étale site of the geometric curve are a covariant functor to sets under the images of points: the image of a closed point is a closed point, an identity fixes the points, and images compose.
var DivisorPointsCopresheaf = divisorPointsCopresheafThm{family.Add(registry.ProofEntry{
	Name: "DivisorPointsCopresheaf",
	Key:  "prop_ccab6b980195ae8f",
	Reading: "A closed point of an object is a pair of ideals of its two chart " +
		"rings, and its image under a morphism is the pair of the preimages under " +
		"the map of functions. This is the functor on which the divisors, the " +
		"integer functions of finite support on the closed points, are functions.",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A).",
		Conclusion: "site_copresheaf(«etaleSite», «divisorPoints», etale_point_image)",
		Abbrev: Abbrev{
			// The closed points of an object.
			{Name: "divisorPoints", Text: "etale_chart_points(«separableField»)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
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
			By(ambient, EtaleSiteCategory.Read(curveFact), SeparableFieldOn.Read(curveFact)))
		push := a.Have(
			"the image of a closed point is a closed point",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"P ∈ «divisorPoints»(«etaleSite».source(f))",
				},
				Conclusion: "etale_point_image(f, P) ∈ «divisorPoints»(«etaleSite».target(f))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				b.FixAs[etalePoint]("P")
				given := b.Assume()
				b.Show(
					"a morphism into its target keeps closed points",
					By(given, EtaleMorphismKeepsOrders.Read(curveFact).At(b.TermAs[etaleChart]("f.target"), f)))
			}))
		identity := a.Have(
			"an identity fixes every closed point",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). ∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"P ∈ «divisorPoints»(U)",
				},
				Conclusion: "etale_point_image(«etaleSite».identity(U), P) = P",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[etaleChart]("U")
				P := b.FixAs[etalePoint]("P")
				given := b.Assume()
				point := b.Have(
					"U is a chart pair and P a closed point of it",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U) ∧ "+
						"P ∈ etale_chart_points(«separableField», U)",
					BySets(given))
				b.Show(
					"the identity of the function field fixes the chart rings",
					By(setup, point, EtalePointImageIdentity.At(site0, t, X, Y, U, P)))
			}))
		composite := a.Have(
			"the image along a composite is the image of the image",
			Statement{
				Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"g ∈ «etaleSite».morphisms",
					"«etaleSite».target(f) = «etaleSite».source(g)",
					"P ∈ «divisorPoints»(«etaleSite».source(f))",
				},
				Conclusion: "etale_point_image(«etaleSite».compose(g, f), P) = " +
					"etale_point_image(g, etale_point_image(f, P))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				g := b.FixAs[etaleArrow]("g")
				P := b.FixAs[etalePoint]("P")
				given := b.Assume()
				source := b.TermAs[etaleChart]("f.source")
				b.Show(
					"the ends are those the triples record, and preimages compose",
					By(
						given,
						EtaleCategoryOperations.At(site0, t, X, Y, f, g, source),
						EtaleCategoryOperations.At(site0, t, X, Y, g, g, source),
						EtalePointImageCompose.At(site0, t, X, Y, f, g, P)))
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
					a.TermAs[Fun[etaleChart, Set[etalePoint]]]("«divisorPoints»"),
					a.TermAs[Fun2[etaleArrow, etalePoint, etalePoint]]("etale_point_image"))))
	}),
})}
