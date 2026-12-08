// The closed points over one point of the geometric curve are a point of its
// étale site: two of them are the images of one closed point of a composite,
// two morphisms that agree at one of them are equal, and a covering family
// reaches each of them from another.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// closedFibreIsPoint — The closed points of the objects of the étale site that cut out two given ideals in the charts of the geometric curve are a point of the site, when there is one.
var closedFibreIsPoint = closedFibreIsPointThm{family.Add(registry.ProofEntry{
	Name: "closedFibreIsPoint",
	Key:  "prop_21cd85ae935ae3fa",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀I₀ I₁:set(A).",
		Hypotheses: []string{
			"∃W:prod(set(A), prod(set(A), set(A))). ∃z:prod(set(A), set(A)). " +
				"    W ∈ «etaleSite».objects ∧ z ∈ «fibre»(W)",
		},
		Conclusion: "site_point(«etaleSite», «etaleCovers», «fibre», etale_point_image)",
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
		inhabited Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		ambient, t := curveX.Ambient, curveX.Coordinate
		site0 := a.TermAs[FieldOps[A]]("«separableField»")
		X := a.TermAs[Set[A]]("«geometricChart0»")
		Y := a.TermAs[Set[A]]("«geometricChart1»")
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		fibre := a.TermAs[Fun[etaleChart, Set[etalePoint]]]("«fibre»")
		image := a.TermAs[Fun2[etaleArrow, etalePoint, etalePoint]]("etale_point_image")
		setup := a.Conjuncts(
			a.Have(
				"the site is a category and its ambient field a field",
				"category(«etaleSite») ∧ field_on(«separableField»)",
				By(
					ambient,
					curve_etale_objects.EtaleSiteCategory.Read(curveFact),
					curve_etale_objects.SeparableFieldOn.Read(curveFact))),
			"the site is a category",
			"its ambient field is a field")
		cat, fieldOn := setup[0], setup[1]
		copresheaf := a.Have(
			"the fibre is a copresheaf under the image of points",
			"site_copresheaf(«etaleSite», «fibre», etale_point_image)",
			By(ambient, closedFibreCopresheaf.Read(curveFact).At(I0, I1)))
		span := a.Have(
			"two points of the fibre are the images of one point of the fibre",
			Statement{
				Binders: "∀U V:prod(set(A), prod(set(A), set(A))). ∀x y:prod(set(A), set(A)).",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"V ∈ «etaleSite».objects",
					"x ∈ «fibre»(U)",
					"y ∈ «fibre»(V)",
				},
				Conclusion: "∃g h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∃z:prod(set(A), set(A)). " +
					"    site_point_span(«etaleSite», «fibre», etale_point_image, U, x, V, y, g, h, z)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[etaleChart]("U")
				V := b.FixAs[etaleChart]("V")
				x := b.FixAs[etalePoint]("x")
				y := b.FixAs[etalePoint]("y")
				given := b.Assume()
				points := b.Have(
					"x and y are closed points that cut out the same two ideals",
					"x ∈ etale_chart_points(«separableField», U) ∧ "+
						"y ∈ etale_chart_points(«separableField», V) ∧ "+
						"fst(x) ∩ «geometricChart0» = fst(y) ∩ «geometricChart0» ∧ "+
						"snd(x) ∩ «geometricChart1» = snd(y) ∩ «geometricChart1» ∧ "+
						"fst(x) ∩ «geometricChart0» = I₀ ∧ "+
						"snd(x) ∩ «geometricChart1» = I₁",
					BySets(given))
				g, h, w, composite := b.Obtain3As[etaleArrow, etaleArrow, etalePoint](
					"take the pointed composite of U and V at x and y",
					"∃g h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃w:prod(set(A), set(A)). "+
						"    g ∈ «etaleSite».morphisms ∧ "+
						"    h ∈ «etaleSite».morphisms ∧ "+
						"    g.source = h.source ∧ "+
						"    g.target = U ∧ "+
						"    h.target = V ∧ "+
						"    w ∈ etale_chart_points(«separableField», g.source) ∧ "+
						"    etale_point_image(g, w) = x ∧ "+
						"    etale_point_image(h, w) = y",
					By(ambient, given, points, PointedCompositeChart.Read(curveFact).At(U, V, x, y)))
				kept := b.Have(
					"its point cuts out the ideals x does",
					"fst(w) ∩ «geometricChart0» = I₀ ∧ snd(w) ∩ «geometricChart1» = I₁",
					By(fieldOn, points, composite, curve_etale_objects.EtalePointImageBase.At(site0, t, X, Y, g, w)))
				b.Take(g)
				b.Take(h)
				b.Take(w)
				b.Show(
					"the two morphisms from the composite carry its point to x and to y",
					Simp(Fwd(site_points.SitePointSpanDef)),
					BySets(kept, composite))
			}))
		equalize := a.Have(
			"two morphisms that agree at a point of the fibre are equal, and the identity equalizes them",
			Statement{
				Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀y:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"g ∈ «etaleSite».morphisms",
					"«etaleSite».source(f) = «etaleSite».source(g)",
					"«etaleSite».target(f) = «etaleSite».target(g)",
					"y ∈ «fibre»(«etaleSite».source(f))",
					"etale_point_image(f, y) = etale_point_image(g, y)",
				},
				Conclusion: "∃h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∃z:prod(set(A), set(A)). " +
					"    site_point_arrow(«etaleSite», «fibre», etale_point_image, «etaleSite».source(f), y, h, z) ∧ " +
					"    «etaleSite».compose(f, h) = «etaleSite».compose(g, h)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				g := b.FixAs[etaleArrow]("g")
				y := b.FixAs[etalePoint]("y")
				given := b.Assume()
				source := b.TermAs[etaleChart]("f.source")
				ends := b.Have(
					"the two morphisms have the same ends, and y is a closed point of their source, an object",
					"f.source = g.source ∧ "+
						"f.target = g.target ∧ "+
						"y ∈ etale_chart_points(«separableField», f.source) ∧ "+
						"etale_chart_pair(«separableField», "+
						"    X.coordinate, "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    f.source) ∧ "+
						"f.source ∈ «etaleSite».objects",
					BySets(given))
				same := b.Have(
					"a morphism is determined by the image of one closed point",
					"f = g",
					By(ambient, given, ends, MorphismDeterminedAtPoint.Read(curveFact).At(f, g, y)))
				identity := b.TermAs[etaleArrow]("«etaleSite».identity(f.source)")
				unit := b.Have(
					"the identity of the source is a morphism that fixes y",
					"«etaleSite».identity(f.source) ∈ «etaleSite».morphisms ∧ "+
						"«etaleSite».source(«etaleSite».identity(f.source)) = f.source ∧ "+
						"«etaleSite».target(«etaleSite».identity(f.source)) = f.source ∧ "+
						"etale_point_image(«etaleSite».identity(f.source), y) = y",
					By(
						fieldOn,
						ends,
						category.IdentityMorphism.Read(cat).AsFact().At(source),
						curve_etale_objects.EtalePointImageIdentity.At(site0, t, X, Y, source, y)))
				b.Take(identity)
				b.Take(y)
				b.Show(
					"the identity of the source equalizes two equal morphisms",
					By(
						same,
						unit,
						given,
						site_points.SitePointArrowDef.At(
							C, fibre, image, b.TermAs[etaleChart]("«etaleSite».source(f)"), y, identity, y),
						curve_etale_objects.EtaleCategoryOperations.At(site0, t, X, Y, f, f, source)))
			}))
		covers := a.Have(
			"a covering family reaches every point of the fibre from a point of the fibre",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
					"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"∀x:prod(set(A), set(A)).",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"S ∈ «etaleCovers»(U)",
					"x ∈ «fibre»(U)",
				},
				Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∃y:prod(set(A), set(A)). " +
					"    f ∈ S ∧ y ∈ «fibre»(«etaleSite».source(f)) ∧ etale_point_image(f, y) = x",
			},
			Derive(func(b *Argument) {
				b.FixAs[etaleChart]("U")
				b.FixAs[Set[etaleArrow]]("S")
				b.FixAs[etalePoint]("x")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"S is a covering family of U",
					"x is a point of the fibre over U")
				reached := b.Have(
					"the members of a covering family are morphisms into U that reach every closed point of U",
					"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ f.target = U) ∧ "+
						"(∀P:prod(set(A), set(A)). "+
						"    P ∈ etale_chart_points(«separableField», U) ⇒ "+
						"    ∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃Q:prod(set(A), set(A)). "+
						"        f ∈ S ∧ "+
						"        Q ∈ etale_chart_points(«separableField», f.source) ∧ "+
						"        etale_point_image(f, Q) = P) ∧ "+
						"x ∈ etale_chart_points(«separableField», U)",
					BySets(b.Unfolded(given[1], curve_etale_objects.CurveEtaleCoverageDef), given[2]))
				f, Q, over := b.Obtain2As[etaleArrow, etalePoint](
					"take a member of S and a closed point of its source over x",
					"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃Q:prod(set(A), set(A)). "+
						"    f ∈ S ∧ "+
						"    f ∈ «etaleSite».morphisms ∧ "+
						"    Q ∈ etale_chart_points(«separableField», f.source) ∧ "+
						"    etale_point_image(f, Q) = x",
					By(reached))
				kept := b.Have(
					"that point cuts out the ideals x does",
					"fst(Q) ∩ «geometricChart0» = I₀ ∧ snd(Q) ∩ «geometricChart1» = I₁",
					BySets(fieldOn, given[2], over, curve_etale_objects.EtalePointImageBase.At(site0, t, X, Y, f, Q)))
				b.Take(f)
				b.Take(Q)
				b.Show(
					"so it lies in the fibre over the source of the member",
					BySets(kept, over))
			}))
		a.Show(
			"a filtering copresheaf that covering families reach is a point of the site",
			By(
				copresheaf,
				inhabited,
				span,
				equalize,
				covers,
				site_points.SitePointDef.At(
					C, a.TermAs[Fun[etaleChart, Set[Set[etaleArrow]]]]("«etaleCovers»"), fibre, image),
				site_points.FilteringCopresheaf.At(C, fibre, image)))
	}),
})}
