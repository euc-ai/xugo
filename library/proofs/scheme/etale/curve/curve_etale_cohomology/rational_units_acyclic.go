// rational_units_acyclic.go — the units of the function fields have no
// cohomology in positive degrees on the étale site of the geometric curve.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/quasi_closed_field"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalUnitsAcyclic — the units of the function fields have no cohomology
// in positive degrees over any object of the étale site of the geometric
// curve. The geometric function field is that of a curve over the
// algebraically closed constants, so it is quasi-algebraically closed
// (CurveFunctionFieldQuasiClosed), and the units on its own étale site are
// Čech acyclic (FieldUnitsAcyclic). Read
// through the generic fibre, so are the rational units on the curve's site
// (RationalUnitsCechExact), and a Čech acyclic sheaf on a site with a
// conservative family of points is acyclic (CechAcyclicIsAcyclic).
var RationalUnitsAcyclic = rationalUnitsAcyclicThm{family.Add(registry.ProofEntry{
	Name: "RationalUnitsAcyclic",
	Key:  "prop_9cb43cce968df7c4",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "sheaf_acyclic(int_ring, " +
			"    «etaleSite», " +
			"    «places», " +
			"    «placeLifts», " +
			"    «liftImage», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback»)",
	}, func(a *Argument, x Fact) {
		line := geometric_curve.ReadGeometricOverLine(a, x)
		curveX, M := line.Curve, line.Curve.Ambient
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		constantsSubfield := a.Conjuncts(
			GroupPremises(
				curveX.Subfield,
				curveX.Smooth,
				curve_constant_extension.CurveChartsInField.Read(M).At(
					curveX.Functions,
					curveX.Constants,
					curveX.Chart0,
					curveX.Chart1,
					curveX.Overlap,
					curveX.Coordinate)),
			"the constants are a subfield of M",
			"they lie in the first chart",
			"the first chart is a subring",
			"so is the overlap",
			"the overlap is a commutative ring",
			"the first chart lies in the overlap",
			"the coordinate lies in the first chart",
			"the coordinate is not zero",
			"its inverse lies in the overlap",
			"it is the inverse",
			"the overlap is the first chart with the coordinate inverted",
			"in M as well",
			"the powers of the coordinate and of its inverse",
			"the inverse coordinate presents the curve the other way")[0]
		closedConstants := a.Have(
			"the algebraic closure of the constants in M is algebraically closed",
			"algebraically_closed_field( "+
				"    restrict_field(«geometricFunctionField», algebraic_elements(X.ambient, X.constants)))",
			By(
				curveX.Closed,
				constantsSubfield,
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(curveX.Constants),
				algebraic_closure.AlgebraicallyClosedDef.At(
					a.TermAs[FieldOps[A]](
						"restrict_field(«geometricFunctionField», algebraic_elements(X.ambient, X.constants))")),
				field.RestrictFieldDef))
		quasiClosed := a.Have(
			"so the geometric function field, a curve over them, is quasi-algebraically closed",
			"quasi_closed_field(restrict_field(X.ambient, «geometricField»))",
			By(
				closedConstants,
				line.OverLine,
				quasi_closed_field.CurveFunctionFieldQuasiClosed.Read(line.Field).At(
					line.ClosedConstants, line.Chart0, line.Chart1, line.Overlap, line.Coordinate)))
		fieldAcyclic := a.Unfolded(
			a.Have(
				"so the units on the étale site of the geometric function field are Čech acyclic",
				"cech_acyclic(int_ring, "+
					"    «fieldSite», "+
					"    field_etale_coverage(X.ambient, «geometricField»), "+
					"    «fieldUnits», "+
					"    «fieldRestriction»)",
				By(
					M,
					curveX.Closed,
					line.Subfield,
					quasiClosed,
					At(field_etale_cohomology.FieldUnitsAcyclic, ambient, line.Geometric))),
			godement_germ_families.CechAcyclicDef)
		cechAcyclic := a.Have(
			"so the rational units are Čech acyclic on the curve's site, read through the generic fibre",
			"cech_acyclic(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_rational_units(«separableField»), "+
				"    «pullback»)",
			Unfold(godement_germ_families.CechAcyclicDef),
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				S := b.FixAs[Set[siteArrow]]("S")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"S covers U",
					"n is positive")
				fieldExactness := b.Have(
					"the units of the field's site have no Čech cohomology in degree n",
					Statement{
						Binders: "∀V:set(A). ∀T:set(morphism_triple(set(A), A → A)).",
						Hypotheses: []string{
							"V ∈ «fieldSite».objects",
							"T ∈ field_etale_coverage(X.ambient, «geometricField», V)",
						},
						Conclusion: "cocycles(«fieldCech»(T), n) = coboundaries(«fieldCech»(T), n)",
					},
					By(given[2], fieldAcyclic))
				b.Show(
					"so neither have the rational units on the curve's site",
					By(
						fieldExactness,
						given[0],
						given[1],
						At(Read(curve_etale_first_cohomology.RationalUnitsCechExact, x), n, U, S)))
			}))
		a.Show(
			"a Čech acyclic sheaf on a site with a conservative family of points is acyclic",
			By(
				curve_etale_site.CurveEtaleSite.Read(x),
				curve_etale_site.EtalePlacesConservative.Read(x),
				curve_etale_sheaves.RationalUnitsSheaf.Read(x),
				cechAcyclic,
				sheaf_cech_comparison.CechAcyclicIsAcyclic))
	}),
	Reading: "The cohomology is that of the Godement resolution along the " +
		"geometric points of the site. The algebraically closed field of constants " +
		"is essential: over a finite field of constants the second cohomology of " +
		"the units of the function field is the Brauer group, which is not zero.",
})}
