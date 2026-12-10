// frobenius_site.go — an automorphism of the separable closure that extends
// the geometric Frobenius maps the two charts of the geometric curve onto
// themselves, and an automorphism that does so commutes with the maps of
// functions of the morphisms of the étale site.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusExtensionKeepsCharts — an automorphism of the separable closure
// that agrees with the geometric Frobenius on the geometric function field
// keeps the two charts of the geometric curve: the charts lie in that field,
// where it is the Frobenius, which maps each chart onto itself
// (GeometricFrobenius).
var FrobeniusExtensionKeepsCharts = frobeniusExtensionKeepsChartsThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusExtensionKeepsCharts",
	Key:  "prop_7e91573c878e9729",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
		},
		Conclusion: "«chartAutomorphism»(p)",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
	) {
		given := a.Conjuncts(
			extends,
			"p is an automorphism of the separable closure",
			"which is the Frobenius on the geometric function field")
		line := geometric_curve.ReadGeometricOverLine(a, x)
		chart0, chart1 := line.Chart0, line.Chart1
		lift, frobenius :=
			a.TermAs[Fun[A, A]]("permutation_map(p)"),
			a.TermAs[Fun[A, A]]("permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))")
		inField := a.Have(
			"the charts lie in the geometric function field",
			"«geometricChart0» ⊆ «geometricField» ∧ «geometricChart1» ⊆ «geometricField»",
			By(
				line.Subfield,
				line.OverLine,
				algebraic_curve.CurveOverLineChartsInField.Read(line.Curve.Ambient).At(
					line.Geometric,
					line.ClosedConstants,
					chart0,
					chart1,
					line.Overlap,
					line.Coordinate)))
		agrees := a.Have(
			"on them the automorphism is the Frobenius",
			"(∀x:A. "+
				"    x ∈ «geometricChart0» ⇒ "+
				"    permutation_map(p, x) = "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), x)) ∧ "+
				"(∀x:A. "+
				"    x ∈ «geometricChart1» ⇒ "+
				"    permutation_map(p, x) = "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), x))",
			BySets(given[1], inField))
		a.Show(
			"so its images of the charts are the Frobenius's, the charts themselves",
			By(
				given[0],
				agrees,
				geometric_curve.GeometricFrobenius.Read(x),
				set_image.ImageCongruence.At(lift, frobenius, chart0),
				set_image.ImageCongruence.At(lift, frobenius, chart1)))
	}),
})}

// ChartAutomorphismPullbackNatural — the automorphism induced on the étale
// site by an automorphism of the separable closure that keeps the two charts
// carries the map of functions of each morphism to the map of functions of its
// image: on the function field of the target both send a function to the
// image under p of its image under the morphism, and off it both vanish, p
// fixing zero and carrying that function field onto the function field of the
// image (ChartAutomorphismActs).
var ChartAutomorphismPullbackNatural = chartAutomorphismPullbackNaturalThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismPullbackNatural",
	Key:  "prop_8b94e6b6519c0aa0",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀p:permutation(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀s:A.",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
			"f ∈ «etaleSite».morphisms",
		},
		Conclusion: "permutation_map(p, f.map(s)) = " +
			"curve_etale_automorphism(«separableField», p).map(f).map(permutation_map(p, s))",
	}, func(
		a *Argument,
		curveFact Fact,
		p *Expr[symmetric_group.Permutation[A]],
		chart Fact,
	) {
		etale := curve_etale_objects.ReadEtaleBase(a, curveFact)
		automorphism := a.Conjuncts(
			chart,
			"p is an automorphism of the separable closure",
			"which maps the first chart onto itself",
			"and the second")[0]
		acts := GroupPremises(chart, curve_etale_automorphism.ChartAutomorphismActs.Read(curveFact).At(p))
		zero := a.Have(
			"the automorphism fixes zero",
			"permutation_map(p, X.ambient.zero) = X.ambient.zero",
			By(
				etale.ClosureSubfield,
				automorphism,
				field_automorphism.AutomorphismFixesUnits.Read(etale.Curve.Ambient).At(
					a.TermAs[Set[A]]("∅"),
					etale.Closure,
					p)))
		a.Show(
			"on and off the target's function field the two maps agree",
			Derive(func(b *Argument) {
				b.FixAs[siteArrow]("f")
				b.FixAs[A]("s")
				morphismIn := b.Assume()
				morphism := b.Have(
					"f's target is an object, and its map of functions vanishes off the target's function field",
					"f.target ∈ «etaleSite».objects ∧ "+
						"f.map = normalize_on(etale_chart_field(«separableField», f.target), «separableField».zero, f.map)",
					By(
						b.Simplified(
							morphismIn,
							Fwd(curve_etale_objects.CurveEtaleCategoryDef),
							Fwd(category.CategoryFromHomDef),
							Fwd(curve_etale_objects.EtaleChartEmbeddingDef)),
						curve_etale_objects.CurveEtaleCategoryDef,
						category.CategoryFromHomDef))
				functionField := b.Have(
					"the function field of the image of the target is the image of the target's",
					"etale_chart_field(«separableField», etale_chart_image(permutation_map(p), f.target)) = "+
						"image(permutation_map(p), etale_chart_field(«separableField», f.target))",
					By(morphism, acts, curve_etale_automorphism.CurveEtaleAutomorphismDef))
				b.Show(
					"the image of f sends p(s) to the image under p of f's value at s",
					Simp(
						Fwd(curve_etale_automorphism.CurveEtaleAutomorphismDef),
						Fwd(functions.NormalizeOnDef),
						Fwd(functions.ComposeApply),
						Fwd(symmetric_group.MapInverse)),
					Derive(func(c *Argument) {
						c.Cases(c.Term("s ∈ etale_chart_field(«separableField», f.target)"))
						c.When(
							"on the target's function field p(s) lies in the image's",
							func(d *Argument, inside Fact) {
								d.Show(
									"so both are p of f's value at s",
									By(functionField, inside, set_basic.InImage))
							})
						c.Otherwise(
							"off it f vanishes at s, and p(s) lies off the image's",
							func(d *Argument, outside Fact) {
								vanishes := d.Have(
									"f vanishes at s",
									"f.map(s) = X.ambient.zero",
									By(outside, morphism, field.RestrictFieldDef, functions.NormalizeOnDef))
								missing := d.Have(
									"p(s) lies off the function field of the image of the target",
									"permutation_map(p, s) ∉ "+
										"etale_chart_field(«separableField», etale_chart_image(permutation_map(p), f.target))",
									Derive(func(e *Argument) {
										inImage := e.SupposeNot()
										x, preimage := e.ObtainAs[A](
											"p(s) would be p of a function of the target's function field",
											"∃x:A. "+
												"    permutation_map(p, s) = permutation_map(p, x) ∧ "+
												"    x ∈ etale_chart_field(«separableField», f.target)",
											By(inImage, functionField, set_basic.InImage))
										e.Show(
											"which, p being one-to-one, would be s",
											By(
												outside,
												preimage,
												set_basic.InUniv,
												symmetric_group.MapBijective.At(p),
												functions.InjectiveOnDef.At(
													e.TermAs[Set[A]]("𝕌"),
													e.TermAs[Fun[A, A]]("permutation_map(p)"))))
										_ = x
									}))
								d.Show(
									"so both are zero",
									By(vanishes, missing, zero, field.RestrictFieldDef))
							})
					}))
			}))
	}),
})}
