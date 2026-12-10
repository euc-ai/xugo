// curve_site.go — the étale site of the geometric curve: a coverage whose
// overlaps decompose, with the curve as its terminal object.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveEtaleSite — The étale site of the geometric curve is a coverage whose overlaps decompose, the curve itself is its terminal object, and the function field and closed points of that object are the curve's.
var CurveEtaleSite = curveEtaleSiteThm{family.Add(registry.ProofEntry{
	Name: "CurveEtaleSite",
	Key:  "prop_30d3c35fc0909e4b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "decomposable_coverage(«etaleSite», «etaleCovers») ∧ " +
			"«geometricBase» ∈ «etaleSite».objects ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «etaleSite».objects ⇒ " +
			"    category_hom(«etaleSite», U, «geometricBase») = {«inclusion»(U, «geometricBase»)}) ∧ " +
			"etale_chart_field(«separableField», «geometricBase») = «geometricField» ∧ " +
			"etale_chart_points(«separableField», «geometricBase») = " +
			"{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}",
		Abbrev: Abbrev{
			// The families of morphisms into an object that are finite and onto its closed points,
			// read through the source and target operations of the site.
			{Name: "pointCovers", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
				"    {S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
				"        finite(S) ∧ " +
				"        (∀f. f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ «etaleSite».target(f) = U) ∧ " +
				"        (∀x. " +
				"            x ∈ etale_chart_points(«separableField», U) ⇒ " +
				"            (∃f y. " +
				"                f ∈ S ∧ " +
				"                y ∈ etale_chart_points(«separableField», «etaleSite».source(f)) ∧ " +
				"                etale_point_image(f, y) = x))}"},
		},
	}, func(a *Argument, curveFact Fact) {
		etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
		decompositions := a.Have(
			"the overlaps of a finite family of morphisms into an object decompose",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
					"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"∀p:num.",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"finite(S)",
					"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"    f ∈ S ⇒ f ∈ «etaleSite».morphisms ∧ «etaleSite».target(f) = U",
				},
				Conclusion: "∃N:set(prod(num, " +
					"            num → " +
					"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). " +
					"    finite(N) ∧ " +
					"    overlap_fibre_decomposition(«etaleSite», " +
					"        etale_chart_points(«separableField»), " +
					"        etale_point_image, " +
					"        S, " +
					"        p, " +
					"        N)",
			},
			By(OverlapComponents.Read(curveFact), curve_etale_objects.EtaleCategoryOperations))
		covers := a.Have(
			"a cover of an object is a finite family of morphisms into it, onto its closed points",
			"∀U:prod(set(A), prod(set(A), set(A))). «etaleCovers»(U) = «pointCovers»(U)",
			Derive(func(b *Argument) {
				b.FixAs[etaleChart]("U")
				b.Show(
					"the definition, read through the source and target of a morphism",
					Simp(Fwd(curve_etale_objects.CurveEtaleCoverageDef), Fwd(set_basic.Extension)),
					By(curve_etale_objects.EtaleCategoryOperations))
			}))
		equation := a.Have(
			"the covers are the families onto the closed points",
			"«etaleCovers» = «pointCovers»",
			By(covers))
		coverage := a.Have(
			"so the site is a coverage whose overlaps decompose: closed points are a copresheaf on it",
			"decomposable_coverage(«etaleSite», «etaleCovers»)",
			equation.Rw(),
			By(
				curve_etale_objects.DivisorPointsCopresheaf.Read(curveFact),
				decompositions,
				pointed_presheaf.PointSurjectiveCoverage.At(
					a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»"),
					a.TermAs[Fun[etaleChart, Set[etalePoint]]]("etale_chart_points(«separableField»)"),
					a.TermAs[Fun2[etaleArrow, etalePoint, etalePoint]]("etale_point_image"))))
		points := a.Have(
			"a closed point of the base is a closed point of the "+
				"curve: both read the ring operations of the ambient field",
			"etale_chart_points(«separableField», «geometricBase») = "+
				"{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}",
			Simp(
				Fwd(curve_etale_objects.EtaleChartPointsDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(smooth_curve.CurveClosedPointDef)),
			By(field.RestrictFieldRecords, module_record.RestrictRingTwice))
		a.Show(
			"the base is a biaffine base of the separable field, so it is the terminal object",
			By(
				coverage,
				points,
				etale.Field,
				etale.Biaffine,
				At(
					curve_etale_objects.BaseTerminal,
					etale.Separable,
					etale.Coordinate,
					etale.Chart0,
					etale.Chart1,
					etale.Overlap)))
	}),
	Reading: "The ambient field of the site is the separable closure of the geometric function " +
		"field in M, a subfield by SeparableClosureUnion; every object lies in it. The site has no " +
		"fibre products of its own: an overlap of connected objects is not connected, and its " +
		"components are what the decomposition names. The last two conjuncts let the theorems of " +
		"the geometric curve be read at the terminal object: its function field as the fractions " +
		"of its overlap ring, its closed points with the ring operations of the ambient field.",
})}

// EtaleSiteCoverage — the covering families of the étale site of the
// geometric curve are a coverage: a coverage whose overlaps decompose is a
// coverage (CurveEtaleSite).
var EtaleSiteCoverage = etaleSiteCoverageThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteCoverage",
	Key:  "prop_1fab4cfb99f2dc50",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). coverage(«etaleSite», «etaleCovers»)",
		func(a *Argument, x Fact) {
			a.Show(
				"the site is a coverage whose overlaps decompose",
				By(CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		}),
})}
