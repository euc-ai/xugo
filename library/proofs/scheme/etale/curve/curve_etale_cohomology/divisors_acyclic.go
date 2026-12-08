// divisors_acyclic.go — the divisors of the étale site of the geometric curve
// have no cohomology in positive degrees: they are the finitely supported
// integer functions on the closed points, whose Čech complexes contract.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorsAcyclic — The divisors have no Čech cohomology in positive degrees
// on any covering family, and no cohomology in positive degrees over any
// object: they are the finitely supported integer functions on the closed
// points, a copresheaf of points with finite fibres whose overlaps have
// finitely many components (OverlapComponents), so PointedPresheafCechAcyclic
// kills their Čech cohomology, and CechAcyclicIsAcyclic, on a site with a
// conservative family of points, their cohomology.
var DivisorsAcyclic = divisorsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "DivisorsAcyclic",
	Key:  "prop_222322a7a1d32695",
	Reading: "A closed point is not an object of the site, so no covering family " +
		"has a section through which the usual contraction could run; the contraction " +
		"is on the sets of closed points instead. The finiteness of the covering " +
		"families and of the fibres is what keeps a contracted divisor of finite support.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "cech_acyclic(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback») ∧ " +
			"sheaf_acyclic(int_ring, " +
			"    «etaleSite», " +
			"    «places», " +
			"    «placeLifts», " +
			"    «liftImage», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback»)",
	}, func(a *Argument, x Fact) {
		ints := a.TermAs[RingOps[Int]]("int_ring")
		C := a.TermAs[category.CategoryOps[siteObject, siteArrow]]("«etaleSite»")
		points := a.TermAs[Fun2[siteObject, Prod[Set[A], Set[A]], Bool]](
			"λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W)")
		push := a.TermAs[Fun2[siteArrow, Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
			"etale_point_image")
		integers := a.TermAs[Fun[Prod[Set[A], Set[A]], ModuleOps[Int, Int]]](
			"λQ:prod(set(A), set(A)). regular_module(int_ring)")
		fibres := a.Have(
			"a morphism has finite fibres on closed points",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"P ∈ etale_chart_points(«separableField», «etaleSite».target(f))",
				},
				Conclusion: "finite({Q:prod(set(A), set(A)) | " +
					"        Q ∈ etale_chart_points(«separableField», «etaleSite».source(f)) ∧ " +
					"        etale_point_image(f, Q) = P})",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[siteArrow]("f")
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"f is a morphism",
					"P is a closed point of its target")
				frame := b.Have(
					"the site reads the source and target of f",
					"«etaleSite».source(f) = f.source ∧ «etaleSite».target(f) = f.target",
					By(curve_etale_objects.EtaleCategoryOperations))
				morphism := b.Conjuncts(
					GroupPremises(
						given[0],
						frame,
						curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(b.TermAs[siteObject]("f.target"), f)),
					"it sends closed points to closed points and keeps orders",
					"with finite fibres",
					"and misses finitely many closed points")
				b.Show(
					"the fibre over P is finite",
					By(given[1], frame, morphism[1].At(P)))
			}))
		modules := a.Have(
			"the integers are a module over themselves at every closed point",
			Statement{
				Binders:    "∀W:prod(set(A), prod(set(A), set(A))). ∀Q:prod(set(A), set(A)).",
				Hypotheses: []string{"W ∈ «etaleSite».objects", "Q ∈ etale_chart_points(«separableField», W)"},
				Conclusion: "module_on(int_ring, regular_module(int_ring))",
			},
			By(module.RegularModuleOn.Read(int_real_lift.CommRingOn)))
		cech := a.Have(
			"the divisors have no Čech cohomology in positive degrees on a covering family",
			"cech_acyclic(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_divisors(«separableField»), "+
				"    «divisorPullback»)",
			Unfold(godement_germ_families.CechAcyclicDef),
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				S := b.FixAs[Set[siteArrow]]("S")
				b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"S covers U",
					"n is positive")
				family := b.Conjuncts(
					b.Unfolded(given[1], curve_etale_objects.CurveEtaleCoverageDef),
					"S is finite",
					"of morphisms into U",
					"onto the closed points of U")
				arrows := b.Have(
					"the members of S are morphisms of the site",
					"S ⊆ «etaleSite».morphisms",
					BySets(family[1]))
				overlaps := b.Have(
					"in every degree the overlaps of S have finitely many "+
						"components, which the closed points carry to fibre products",
					"∀p:num. "+
						"∃N:set(prod(num, "+
						"            num → "+
						"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). "+
						"    finite(N) ∧ "+
						"    overlap_fibre_decomposition(«etaleSite», "+
						"        λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W), "+
						"        etale_point_image, "+
						"        S, "+
						"        p, "+
						"        N)",
					b.ForEach(func(p *Expr[Nat]) Action {
						return By(family[0], family[1], curve_etale_site.OverlapComponents.Read(x).At(U, S, p))
					}))
				decomposed := b.Have(
					"in particular every degree has such a decomposition",
					"∀p:num. "+
						"∃N:set(prod(num, "+
						"            num → "+
						"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). "+
						"    overlap_fibre_decomposition(«etaleSite», "+
						"        λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W), "+
						"        etale_point_image, "+
						"        S, "+
						"        p, "+
						"        N)",
					By(overlaps))
				finiteSupport := b.Have(
					"a divisor is a finitely supported integer function on the closed points",
					"etale_divisors(«separableField») = "+
						"(λW:prod(set(A), prod(set(A), set(A))). "+
						"    restrict_module(indexed_product_module(etale_chart_points(«separableField», W), "+
						"            λQ:prod(set(A), set(A)). regular_module(int_ring)), "+
						"        {v:prod(set(A), set(A)) → int | "+
						"            v ∈ "+
						"            indexed_product_module(etale_chart_points(«separableField», W), "+
						"                λQ:prod(set(A), set(A)). regular_module(int_ring)).carrier ∧ "+
						"            finite({z:prod(set(A), set(A)) | "+
						"                    z ∈ etale_chart_points(«separableField», W) ∧ "+
						"                    v(z) ≠ regular_module(int_ring).zero})}))",
					Funext(),
					Simp(Fwd(curve_etale_sheaves.EtaleDivisorsDef)),
					Basic())
				b.Show(
					"finitely supported functions on points with finite fibres and "+
						"finite overlaps have no Čech cohomology in positive degrees",
					finiteSupport.Rw(),
					By(
						given[2],
						arrows,
						decomposed,
						overlaps,
						fibres,
						modules,
						int_real_lift.CommRingOn,
						curve_etale_objects.DivisorPointsCopresheaf.Read(x),
						pointed_presheaf.PointedPresheafCechAcyclic.At(ints, C, points, push, integers, S)))
			}))
		a.Show(
			"Čech acyclicity on a site with a conservative family of points gives acyclicity",
			By(
				cech,
				curve_etale_site.CurveEtaleSite.Read(x),
				curve_etale_site.EtalePlacesConservative.Read(x),
				curve_etale_sheaves.DivisorsSheaf.Read(x),
				sheaf_cech_comparison.CechAcyclicIsAcyclic))
	}),
})}
