// place_copresheaf.go — the lifts of a valuation ring to the objects of
// the étale site of the geometric curve are a covariant functor to sets.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// siteCategory reads the category laws of the étale site of the geometric
// curve off CurveEtaleSite: a decomposable coverage is a coverage, and a
// coverage is on a category.
func siteCategory(a *Argument, x Fact) Fact {
	coverage := a.Have(
		"the étale site of the geometric curve is a coverage",
		"coverage(«etaleSite», «etaleCovers»)",
		By(CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
	return a.Have(
		"a coverage lives on a category",
		"category(«etaleSite»)",
		By(coverage, site.CoverageDef))
}

// PlaceLiftsCopresheaf — the lifts of a set V to the objects of the étale site, pushed along a morphism by composing with its map of functions, are a covariant functor to sets: a pushed lift is a lift, the identity of an object is the inclusion of its function field, on which a lift is unchanged, and composition of maps is associative.
var PlaceLiftsCopresheaf = placeLiftsCopresheafThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftsCopresheaf",
	Key:  "prop_f82faeab62b79f84",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). ∀V:set(A). "+
			"    site_copresheaf(«etaleSite», «placeLifts»(V), «liftImage»(V))",
		func(
			a *Argument,
			x Fact,
			V *Expr[Set[A]],

		) {
			cat := siteCategory(a, x)
			a.Show(
				"the four clauses of a covariant functor to sets",
				Unfold(site_points.SiteCopresheafDef),
				SplitConjAll(
					Case(
						"the site is a category",
						By(cat)),
					Case(
						"a lift pushed along a morphism is a lift of its target",
						By(curve_etale_objects.PlaceLiftAlongMorphism)),
					Case(
						"the identity of an object leaves a lift unchanged",
						Derive(func(b *Argument) {
							b.FixAs[etaleChart]("U")
							b.FixAs[Fun[A, A]]("x")
							given := b.Conjuncts(
								b.Assume(),
								"U is an object of the site",
								"x is a lift of V to U")
							lift := b.Conjuncts(
								b.Unfolded(given[1], curve_etale_objects.EtalePlaceLiftsDef),
								"the lift is zero off the function field of U",
								"it is a ring homomorphism into the ambient field",
								"it fixes the base's charts",
								"it carries a chart ring of U into V")
							zero := b.Have(
								"a lift sends zero to zero",
								"x(X.ambient.zero) = X.ambient.zero",
								By(ring_homomorphism.MapZero.Read(lift[1])))
							b.Show(
								"the inclusion is the identity on the function field, and off it both sides are zero",
								By(zero, lift[0], functions.NormalizeOnDef, functions.ComposeApply))
						})),
					Case(
						"pushing along a composite is pushing twice",
						By(functions.ComposeAssoc))))
		}),
})}
