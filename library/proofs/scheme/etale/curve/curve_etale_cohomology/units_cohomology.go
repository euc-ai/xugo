// units_cohomology.go — the units of the étale site of the geometric curve
// have no cohomology in degrees two and above: the divisor sequence places
// it between the cohomology of the rational units and that of the divisors,
// both zero there.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveCohomologyTrivialIffExact — the cohomology of a sheaf of modules on the
// étale site of the curve over an object vanishes in a degree exactly when
// the complex of sections of its Godement resolution over the object is exact
// there: those sections form a cochain complex (GodementComplexes), whose
// cohomology module has the classes as carrier and the coboundaries as zero
// (CohomologyClassCarrier), and a complex has the one class exactly when it is
// exact (cochain_complex.CohomologyTrivialIffExact).
var CurveCohomologyTrivialIffExact = curveCohomologyTrivialIffExactThm{family.Add(registry.ProofEntry{
	Name: "CurveCohomologyTrivialIffExact",
	Key:  "prop_bfe10383908ea6d0",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀G:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_site_sheaf(int_ring, «etaleSite», «etaleCovers», G, «pullback»)",
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "«cohomologyAt»(G, U, n).carrier = {«cohomologyAt»(G, U, n).zero} ⇔ " +
			"cocycles(«godement»(G, U), n) = coboundaries(«godement»(G, U), n)",
	}, func(
		a *Argument,
		x Fact,
		G *Expr[Fun[siteObject, ModuleOps[Int, A]]],
		U *Expr[siteObject],
		n *Expr[Nat],
		sheaf, object Fact,
	) {
		coverage := a.Have(
			"the étale site of the curve is a coverage",
			"coverage(«etaleSite», «etaleCovers»)",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		complex := a.Have(
			"the sections of the Godement resolution of G over U form a cochain complex",
			"cochain_complex(int_ring, «godement»(G, U))",
			By(
				coverage,
				object,
				sheaf,
				site.ModuleSiteSheafDef,
				site_points.ConservativePointsArePoints.Read(curve_etale_site.EtalePlacesConservative.Read(x)),
				At(
					godement_complex.GodementComplexes,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("«places»"),
					a.Term("«placeLifts»"),
					a.Term("«liftImage»"),
					G,
					a.Term("«pullback»"),
					U)))
		a.Show(
			"its cohomology module has the classes as carrier and "+
				"the coboundaries as zero, and exactness is the one class",
			By(
				sheaf_cohomology.SheafCohomologyDef,
				At(cochain_complex.CohomologyClassCarrier, a.Term("«godement»(G, U)"), n),
				cochain_complex.CohomologyTrivialIffExact.Read(complex).AsFact().At(n)))
	}),
})}

// EtaleCohomologyOfUnits — The units have no cohomology in degrees two and
// above over any object: the divisor sequence gives a short exact sequence of
// the complexes of sections of the Godement resolutions over the object
// (SheafCohomologyLongExact), and in degree n = m + 1 the units sit between
// the rational units in degree m + 1 and the divisors in degree m, both
// without cohomology there (RationalUnitsAcyclic, DivisorsAcyclic), so the
// complex of the units is exact in degree n (CurveCohomologyTrivialIffExact).
var EtaleCohomologyOfUnits = etaleCohomologyOfUnitsThm{family.Add(registry.ProofEntry{
	Name: "EtaleCohomologyOfUnits",
	Key:  "prop_7e4ae719241e673b",
	Reading: "In degree one the cohomology of the units is not zero: it is the classes " +
		"of pairs. The vanishing is stated over every object and not only the curve.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n:num.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"2 ≤ n",
		},
		Conclusion: "«cohomologyAt»(etale_units(«separableField»), U, n).carrier = " +
			"{«cohomologyAt»(etale_units(«separableField»), U, n).zero}",
		Abbrev: Abbrev{
			// The complex of sections over U of the Godement resolution of the divisors.
			{Name: "divisorComplex", Text: "godement_complex(int_ring, " +
				"    «etaleSite», " +
				"    «places», " +
				"    «placeLifts», " +
				"    «liftImage», " +
				"    etale_divisors(«separableField»), " +
				"    «divisorPullback», " +
				"    U)"},
		},
	}, func(a *Argument, x Fact, U *Expr[siteObject], n *Expr[Nat], object, two Fact) {
		points := curve_etale_site.EtalePlacesConservative.Read(x)
		coverage := a.Have(
			"the étale site of the curve is a coverage",
			"coverage(«etaleSite», «etaleCovers»)",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		short := a.Have(
			"the divisor sequence gives a short exact sequence of the "+
				"complexes of sections of the Godement resolutions over U",
			"short_exact_cochain_complexes(int_ring, "+
				"    «godement»(etale_units(«separableField»), U), "+
				"    «godement»(etale_rational_units(«separableField»), U), "+
				"    «divisorComplex», "+
				"    λd:num. "+
				"        godement_complex_map(int_ring, "+
				"            «etaleSite», "+
				"            «places», "+
				"            «placeLifts», "+
				"            «liftImage», "+
				"            etale_rational_units(«separableField»), "+
				"            «pullback», "+
				"            U, "+
				"            λW:prod(set(A), prod(set(A), set(A))). λu:A. u), "+
				"    λd:num. "+
				"        godement_complex_map(int_ring, "+
				"            «etaleSite», "+
				"            «places», "+
				"            «placeLifts», "+
				"            «liftImage», "+
				"            etale_divisors(«separableField»), "+
				"            «divisorPullback», "+
				"            U, "+
				"            etale_divisor_map(«separableField»)))",
			By(
				coverage,
				object,
				curve_etale_sheaves.DivisorSequenceExact.Read(x),
				site_points.ConservativePointsArePoints.Read(points),
				sheaf_cohomology.SheafCohomologyLongExact))
		m, mDef := a.LetAs[Nat]("m", "n - 1")
		degree := a.Have(
			"n is m + 1 with m positive",
			"n = m + 1 ∧ 0 < m ∧ 0 < m + 1",
			ByArith(two, mDef))
		rational := a.Have(
			"the units of the function field have no cohomology in degree m + 1",
			"cocycles(«godement»(etale_rational_units(«separableField»), U), m + 1) = "+
				"coboundaries(«godement»(etale_rational_units(«separableField»), U), m + 1)",
			By(object, degree, RationalUnitsAcyclic.Read(x), sheaf_cohomology.SheafAcyclicDef))
		divisors := a.Have(
			"the divisors have no cohomology in degree m",
			"cocycles(«divisorComplex», m) = coboundaries(«divisorComplex», m)",
			By(object, degree, DivisorsAcyclic.Read(x), sheaf_cohomology.SheafAcyclicDef))
		exact := a.Have(
			"so the complex of the units is exact in degree m + 1, which is n",
			"cocycles(«godement»(etale_units(«separableField»), U), n) = "+
				"coboundaries(«godement»(etale_units(«separableField»), U), n)",
			By(degree, divisors, rational, Read(cohomology_long_exact.SubcomplexVanishing, short).At(m)))
		a.Show(
			"and their cohomology in degree n is zero",
			By(
				exact,
				object,
				curve_etale_sheaves.UnitsSheaf.Read(x),
				CurveCohomologyTrivialIffExact.Read(x).At(a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
					"etale_units(«separableField»)"), U, n)))
	}),
})}
