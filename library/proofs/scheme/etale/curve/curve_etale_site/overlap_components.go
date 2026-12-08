// The overlaps of a finite family of morphisms of the étale site of the
// geometric curve into one object decompose into finitely many components,
// and the closed points of the components are the tuples of closed points of
// the members over one point.
//
// The decomposition is the finite one of the generated tuples. For the
// closed points: the points given over the members lie over one point of the
// curve, the two ideals they cut out in its charts; the closed points over
// that point are a point of the site, and a point of a site carries a
// decomposition to the fibre product of its sets over the members.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapComponents — The overlaps of a finite family of morphisms into one object decompose, in every degree, into finitely many components, whose closed points are the tuples of closed points of the members over one point.
var OverlapComponents = overlapComponentsThm{family.Add(registry.ProofEntry{
	Name: "OverlapComponents",
	Key:  "prop_4ddec63b67839724",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num.",
		Hypotheses: []string{
			"finite(S)",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ f.target = U",
		},
		Conclusion: "∃N:set(prod(num, " +
			"            num → " +
			"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). " +
			"    finite(N) ∧ " +
			"    overlap_fibre_decomposition(«etaleSite», " +
			"        λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W), " +
			"        etale_point_image, " +
			"        S, " +
			"        p, " +
			"        N)",
		Abbrev: Abbrev{
			// The closed points of an object that cut out two given ideals in the base's two charts.
			{Name: "fibre", Text: "λJ₀:set(A). λJ₁:set(A). λW:prod(set(A), prod(set(A), set(A))). " +
				"    {z:prod(set(A), set(A)) | " +
				"        z ∈ etale_chart_points(«separableField», W) ∧ " +
				"        fst(z) ∩ «geometricChart0» = J₀ ∧ " +
				"        snd(z) ∩ «geometricChart1» = J₁}"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		finite, members Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		ambient, t := curveX.Ambient, curveX.Coordinate
		site0 := a.TermAs[FieldOps[A]]("«separableField»")
		X := a.TermAs[Set[A]]("«geometricChart0»")
		Y := a.TermAs[Set[A]]("«geometricChart1»")
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		image := a.TermAs[Fun2[etaleArrow, etalePoint, etalePoint]]("etale_point_image")
		zero := a.Ctx().Nat(0)
		N, found := a.ObtainAs[Set[etaleOverlap]](
			"take a finite decomposition of the common refinements of degree p",
			"∃N:set(prod(num, "+
				"            num → "+
				"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). "+
				"    finite(N) ∧ overlap_decomposition(«etaleSite», S, p, N)",
			By(ambient, finite, etaleOverlapDecomposition.Read(x).At(S, p)))
		components := a.Conjuncts(
			found,
			"N is finite",
			"N is a decomposition")
		a.Take(N)
		fibres := a.Have(
			"closed points of p + 1 members over one point lie on "+
				"exactly one component, at exactly one of its closed points",
			Statement{
				Binders: "∀y:(num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), prod(set(A), set(A)))).",
				Hypotheses: []string{
					"∀j:num. " +
						"    j ≤ p ⇒ " +
						"    fst(y(j)) ∈ S ∧ " +
						"    snd(y(j)) ∈ etale_chart_points(«separableField», «etaleSite».source(fst(y(j)))) ∧ " +
						"    etale_point_image(fst(y(j)), snd(y(j))) = etale_point_image(fst(y(0)), snd(y(0)))",
				},
				Conclusion: "∃c:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"∃z:prod(set(A), set(A)). " +
					"    c ∈ N ∧ " +
					"    z ∈ etale_chart_points(«separableField», overlap_source(«etaleSite», c)) ∧ " +
					"    (∀j:num. " +
					"        j ≤ p ⇒ " +
					"        fst(snd(c, j)) = fst(y(j)) ∧ etale_point_image(snd(snd(c, j)), z) = snd(y(j))) ∧ " +
					"    (∀c':prod(num, " +
					"            num → " +
					"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"    ∀z':prod(set(A), set(A)). " +
					"        c' ∈ N ∧ " +
					"        z' ∈ etale_chart_points(«separableField», overlap_source(«etaleSite», c')) ∧ " +
					"        (∀j:num. " +
					"            j ≤ p ⇒ " +
					"            fst(snd(c', j)) = fst(y(j)) ∧ etale_point_image(snd(snd(c', j)), z') = snd(y(j))) ⇒ " +
					"        c' = c ∧ z' = z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Prod[etaleArrow, etalePoint]]]("y")
				given := b.Assume()
				I0, firstIdeal := b.LetAs[Set[A]]("I₀", "fst(snd(y(0))) ∩ «geometricChart0»")
				I1, secondIdeal := b.LetAs[Set[A]]("I₁", "snd(snd(y(0))) ∩ «geometricChart1»")
				fibre := b.TermAs[Fun[etaleChart, Set[etalePoint]]]("«fibre»(I₀, I₁)")
				covers := b.TermAs[Fun[etaleChart, Set[Set[etaleArrow]]]]("«etaleCovers»")
				setup := b.Have(
					"the ambient field of the site is a field and the site a category",
					"field_on(«separableField») ∧ category(«etaleSite»)",
					By(
						ambient,
						curve_etale_objects.EtaleSiteCategory.Read(x),
						curve_etale_objects.SeparableFieldOn.Read(x)))
				kept := b.Have(
					"every given point cuts out, in the base's charts, the ideals the first one does",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ≤ p",
						},
						Conclusion: "fst(y(j)) ∈ «etaleSite».morphisms ∧ " +
							"fst(snd(y(j))) ∩ «geometricChart0» = I₀ ∧ " +
							"snd(snd(y(j))) ∩ «geometricChart1» = I₁",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						bound := c.Assume()
						member := c.TermAs[etaleArrow]("fst(y(j))")
						first := c.TermAs[etaleArrow]("fst(y(0))")
						arrows := c.Have(
							"the j-th member and the first are morphisms, and the two points have one image",
							"fst(y(j)) ∈ «etaleSite».morphisms ∧ "+
								"fst(y(0)) ∈ «etaleSite».morphisms ∧ "+
								"etale_point_image(fst(y(j)), snd(y(j))) = etale_point_image(fst(y(0)), snd(y(0)))",
							ByArith(bound, given.At(j), given.At(zero), members.At(member), members.At(first)))
						c.Show(
							"the image of a point cuts out the ideals the point does",
							BySets(
								firstIdeal,
								secondIdeal,
								setup,
								arrows,
								curve_etale_objects.EtalePointImageBase.At(
									site0, t, X, Y, member, c.TermAs[etalePoint]("snd(y(j))")),
								curve_etale_objects.EtalePointImageBase.At(
									site0, t, X, Y, first, c.TermAs[etalePoint]("snd(y(0))"))))
					}))
				first := b.Have(
					"the first given point is a closed point of the source of its member that cuts out the two ideals",
					"fst(y(0)) ∈ «etaleSite».morphisms ∧ "+
						"fst(snd(y(0))) ∩ «geometricChart0» = I₀ ∧ "+
						"snd(snd(y(0))) ∩ «geometricChart1» = I₁ ∧ "+
						"snd(y(0)) ∈ etale_chart_points(«separableField», «etaleSite».source(fst(y(0))))",
					ByArith(given.At(zero), kept.At(zero)))
				inhabited := b.Have(
					"so some closed point cuts out the two ideals",
					"∃W:prod(set(A), prod(set(A), set(A))). ∃z:prod(set(A), set(A)). "+
						"    W ∈ «etaleSite».objects ∧ z ∈ «fibre»(I₀, I₁, W)",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[etaleChart]("fst(y(0)).source"))
						c.Take(c.TermAs[etalePoint]("snd(y(0))"))
						c.Show(
							"the source of a morphism is an object",
							BySets(first))
					}))
				point := b.Have(
					"the closed points that cut out the two ideals are a point of the site",
					"site_point(«etaleSite», «etaleCovers», «fibre»(I₀, I₁), etale_point_image)",
					By(ambient, inhabited, closedFibreIsPoint.Read(x).At(I0, I1)))
				into := b.Have(
					"the members of S are morphisms into U",
					"S ⊆ «etaleSite».morphisms ∧ "+
						"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ S ⇒ «etaleSite».target(f) = U)",
					BySets(members))
				pointed := b.Have(
					"a point of the site carries the decomposition to the fibre product of its sets over the members",
					"overlap_fibre_decomposition(«etaleSite», «fibre»(I₀, I₁), etale_point_image, S, p, N)",
					By(
						components[1],
						into,
						point,
						pointed_presheaf.PointPreservesOverlapDecomposition.At(C, covers, fibre, image, U, S, p, N)))
				inFibre := b.Have(
					"the given points are points of that point of the site",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ≤ p",
						},
						Conclusion: "fst(y(j)) ∈ S ∧ " +
							"snd(y(j)) ∈ «fibre»(I₀, I₁, «etaleSite».source(fst(y(j)))) ∧ " +
							"etale_point_image(fst(y(j)), snd(y(j))) = etale_point_image(fst(y(0)), snd(y(0)))",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						bound := c.Assume()
						c.Show(
							"a closed point that cuts out the two ideals",
							BySets(bound, given.At(j), kept.At(j)))
					}))
				component, z, lifted := b.Obtain2As[etaleOverlap, etalePoint](
					"take the component and the point of it, over the two ideals, that lie over the given points",
					"∃c:prod(num, "+
						"        num → "+
						"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). "+
						"∃z:prod(set(A), set(A)). "+
						"    c ∈ N ∧ "+
						"    z ∈ «fibre»(I₀, I₁, overlap_source(«etaleSite», c)) ∧ "+
						"    (∀j:num. "+
						"        j ≤ p ⇒ "+
						"        fst(snd(c, j)) = fst(y(j)) ∧ etale_point_image(snd(snd(c, j)), z) = snd(y(j))) ∧ "+
						"    (∀c':prod(num, "+
						"            num → "+
						"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). "+
						"    ∀z':prod(set(A), set(A)). "+
						"        c' ∈ N ∧ "+
						"        z' ∈ «fibre»(I₀, I₁, overlap_source(«etaleSite», c')) ∧ "+
						"        (∀j:num. "+
						"            j ≤ p ⇒ "+
						"            fst(snd(c', j)) = fst(y(j)) ∧ etale_point_image(snd(snd(c', j)), z') = snd(y(j))) ⇒ "+
						"        c' = c ∧ z' = z)",
					By(kept, inFibre, b.Unfolded(pointed, pointed_presheaf.OverlapFibreDecompositionDef)))
				unique := b.Have(
					"another component with a closed point over the given points is this one, with this point",
					Statement{
						Binders: "∀c':prod(num, " +
							"        num → " +
							"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
							"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
							"∀z':prod(set(A), set(A)).",
						Hypotheses: []string{
							"c' ∈ N",
							"z' ∈ etale_chart_points(«separableField», overlap_source(«etaleSite», c'))",
							"∀j:num. j ≤ p ⇒ fst(snd(c', j)) = fst(y(j)) ∧ etale_point_image(snd(snd(c', j)), z') = snd(y(j))",
						},
						Conclusion: "c' = c ∧ z' = z",
					},
					Derive(func(c *Argument) {
						other := c.FixAs[etaleOverlap]("c'")
						otherPoint := c.FixAs[etalePoint]("z'")
						over := c.Conjuncts(
							c.Assume(),
							"the other component is one of N",
							"its point is a closed point of the object it lives over",
							"its legs carry the point to the given points")
						tuple := c.Have(
							"a component is a tuple of common refinements",
							"c' ∈ overlap_tuples(«etaleSite», S, p)",
							BySets(over[0], c.Unfolded(components[1], cech_complex.OverlapDecompositionDef)))
						leg := c.Have(
							"its first leg is a morphism that carries the point to the first given point",
							"snd(snd(c', 0)) ∈ «etaleSite».morphisms ∧ etale_point_image(snd(snd(c', 0)), z') = snd(y(0))",
							ByArith(tuple, over[2].At(zero), cech_complex.InOverlapTuples.At(C, S, p, other)))
						cuts := c.Have(
							"so the point cuts out the two ideals",
							"fst(z') ∩ «geometricChart0» = I₀ ∧ snd(z') ∩ «geometricChart1» = I₁",
							BySets(
								firstIdeal,
								secondIdeal,
								setup,
								leg,
								curve_etale_objects.EtalePointImageBase.At(
									site0, t, X, Y, c.TermAs[etaleArrow]("snd(snd(c', 0))"), otherPoint)))
						c.Show(
							"and the component and the point over the two ideals are unique",
							BySets(cuts, over[0], over[1], over[2], lifted))
					}))
				b.Take(component)
				b.Take(z)
				b.Show(
					"the component with its point, unique among all closed points",
					BySets(lifted, unique))
			}))
		a.Show(
			"a finite decomposition whose fibres are those of the closed points",
			By(
				components[0],
				components[1],
				fibres,
				pointed_presheaf.OverlapFibreDecompositionDef.At(C, a.TermAs[Fun[etaleChart, Set[etalePoint]]](
					"λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W)"), image, S, p, N)))
	}),
	Reading: "The components are the composites, inside the ambient field, of the chart " +
		"rings of the members: one for each way of embedding their function fields compatibly, " +
		"up to isomorphism. For two members this is the decomposition of their fibre product " +
		"over U into connected pieces. The family need not cover U, and for the empty family " +
		"the decomposition is empty. Finiteness of N and of the fibres of morphisms is what " +
		"the Čech cohomology of the finitely supported functions on closed points reads.",
})}
