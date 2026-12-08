// divisor_connecting.go — the connecting map of the divisor sequence at the
// geometric curve: a homomorphism from the divisors onto the first cohomology
// of the units, whose kernel is the divisors of functions.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorConnectingOnto — on the geometric curve the connecting map of the
// divisor sequence is a homomorphism from the divisors onto the first
// cohomology of the units, whose kernel is the divisors of functions: the
// exact sequence of first cohomology (CechFirstSequence) of the divisor
// sequence gives the homomorphism and its kernel, and its image is the kernel
// of the map to the first cohomology of the rational units, which vanishes
// (RationalUnitsFirstVanishing).
var DivisorConnectingOnto = divisorConnectingOntoThm{family.Add(registry.ProofEntry{
	Name: "DivisorConnectingOnto",
	Key:  "prop_f646a0ae81afb6bd",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "module_homomorphism(int_ring, " +
			"    etale_divisors(«separableField», «geometricBase»), " +
			"    «unitsFirst», " +
			"    «divisorConnecting») ∧ " +
			"image(«divisorConnecting», etale_divisors(«separableField», «geometricBase»).carrier) = " +
			"«unitsFirst».carrier ∧ " +
			"group_kernel(«unitsFirst».zero, " +
			"    etale_divisors(«separableField», «geometricBase»).carrier, " +
			"    «divisorConnecting») = " +
			"image(etale_divisor_map(«separableField», «geometricBase»), " +
			"    etale_rational_units(«separableField», «geometricBase»).carrier)",
		Abbrev: Abbrev{
			// The first cohomology at the curve of the rational units, and the map from that of the units to it.
			{Name: "rationalFirst", Text: "«firstCohomology»(etale_rational_units(«separableField»), " +
				"    «geometricBase»)"},
			{Name: "toRational", Text: "site_first_cohomology_map(int_ring, " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    etale_rational_units(«separableField»), " +
				"    «pullback», " +
				"    «geometricBase», " +
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		exactOnto := ctx.Lemma(Statement{
			Binders: "∀z:D. ∀S:set(B). ∀X:set(C). ∀Y:set(D). ∀f:(B → C). ∀g:(C → D).",
			Hypotheses: []string{
				"exact_at(z, S, X, f, g)",
				"∀x:C. x ∈ X ⇒ g(x) ∈ Y",
				"Y = {z}",
			},
			Conclusion: "image(f, S) = X",
		}, func(
			a *Argument,
			z *Expr[D],
			S *Expr[Set[B]],
			X *Expr[Set[C]],
			Y *Expr[Set[D]],
			f *Arrow[B, C],
			g *Arrow[C, D],
			exact, into, zero Fact,
		) {
			a.Show(
				"the image of f is the kernel of g, all of X when g maps X into the zero module",
				BySets(
					into,
					zero,
					a.Unfolded(exact, module_homomorphism.ExactAtDef),
					group_homomorphism.GroupKernelDef))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
		) {
			base := a.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("«geometricBase»")
			site := a.Have(
				"the site is a coverage with the curve among its objects",
				"coverage(«etaleSite», «etaleCovers») ∧ «geometricBase» ∈ «etaleSite».objects",
				By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
			sequence := a.Have(
				"the divisor sequence gives an exact sequence of first cohomology at the curve",
				"module_homomorphism(int_ring, "+
					"    etale_divisors(«separableField», «geometricBase»), "+
					"    «unitsFirst», "+
					"    «divisorConnecting») ∧ "+
					"module_homomorphism(int_ring, «unitsFirst», «rationalFirst», «toRational») ∧ "+
					"exact_at(«unitsFirst».zero, "+
					"    etale_rational_units(«separableField», «geometricBase»).carrier, "+
					"    etale_divisors(«separableField», «geometricBase»).carrier, "+
					"    etale_divisor_map(«separableField», «geometricBase»), "+
					"    «divisorConnecting») ∧ "+
					"exact_at(«rationalFirst».zero, "+
					"    etale_divisors(«separableField», «geometricBase»).carrier, "+
					"    «unitsFirst».carrier, "+
					"    «divisorConnecting», "+
					"    «toRational»)",
				By(
					site,
					curve_etale_sheaves.DivisorSequenceExact.Read(x),
					At(
						first_cech_sequence.CechFirstSequence,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("etale_rational_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("etale_divisors(«separableField»)"),
						a.Term("«divisorPullback»"),
						a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
						a.Term("etale_divisor_map(«separableField»)"),
						base)))
			parts := a.Conjuncts(
				sequence,
				"the connecting map is a homomorphism",
				"so is the map to the rational units",
				"the kernel of the connecting map is the divisors of functions",
				"its image is the kernel of the map to the rational units")
			vanishing := a.Have(
				"the first cohomology of the rational units vanishes",
				"«rationalFirst».carrier = {«rationalFirst».zero}",
				By(site, RationalUnitsFirstVanishing.Read(x).At(base)))
			onto := a.Have(
				"so the connecting map is onto, the map to the rational units killing every class",
				"image(«divisorConnecting», etale_divisors(«separableField», «geometricBase»).carrier) = "+
					"«unitsFirst».carrier",
				By(
					parts[3],
					vanishing,
					module_homomorphism.HomIn.Read(parts[1]),
					At(
						exactOnto,
						a.Term("«rationalFirst».zero"),
						a.Term("etale_divisors(«separableField», «geometricBase»).carrier"),
						a.Term("«unitsFirst».carrier"),
						a.Term("«rationalFirst».carrier"),
						a.Term("«divisorConnecting»"),
						a.Term("«toRational»"))))
			a.Show(
				"the connecting map is a homomorphism onto, with the divisors of functions as its kernel",
				By(parts[0], onto, parts[2], module_homomorphism.ExactAtDef))
		})
	}),
})}
