// rational_units_first.go — Hilbert's Theorem 90 for the generic point of the
// geometric curve: the first cohomology of the rational units vanishes.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalUnitsFirstVanishing — the first cohomology of the units of the
// function fields vanishes over every object of the étale site of the
// geometric curve. On the étale site of the geometric function field every
// Čech 1-cocycle of the units on a covering family is a coboundary
// (FieldUnitsFirstVanishing, Hilbert90), so through the generic fibre every
// 1-cocycle of the rational units on a covering family of the curve's site is
// one (RationalUnitsCechExact), and its class is the zero class
// (FirstCechClassBoundary).
var RationalUnitsFirstVanishing = rationalUnitsFirstVanishingThm{family.Add(registry.ProofEntry{
	Name: "RationalUnitsFirstVanishing",
	Key:  "prop_586730460b728766",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "«firstCohomology»(etale_rational_units(«separableField»), U).carrier = " +
			"{«firstCohomology»(etale_rational_units(«separableField»), U).zero}",
	}, func(a *Argument, x Fact, U *Expr[siteObject], object Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		geometricField := a.TermAs[Set[A]]("«geometricField»")
		one := a.TermAs[Nat]("1")
		intRing := a.TermAs[RingOps[Int]]("int_ring")
		etaleSite := a.TermAs[category.CategoryOps[siteObject, siteArrow]]("«etaleSite»")
		etaleCovers := a.TermAs[Fun2[siteObject, Set[siteArrow], Bool]]("«etaleCovers»")
		rationalUnits := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
			"etale_rational_units(«separableField»)")
		pullback := a.TermAs[Fun2[siteArrow, A, A]]("«pullback»")
		subfield := a.Conjuncts(
			geometric_curve.GeometricCurveNormal.Read(x),
			"the geometric function field is a subfield of M",
			"it is a curve over the line of the coordinate, over the algebraic constants",
			"its first chart is integrally closed",
			"so is its second",
			"its genus is the curve's")[0]
		hilbert := a.Have(
			"by Hilbert's Theorem 90 the units of the field's site have no Čech cohomology in degree one",
			Statement{
				Binders: "∀V:set(A). ∀T:set(morphism_triple(set(A), A → A)).",
				Hypotheses: []string{
					"V ∈ «fieldSite».objects",
					"T ∈ field_etale_coverage(X.ambient, «geometricField», V)",
				},
				Conclusion: "cocycles(«fieldCech»(T), 1) = coboundaries(«fieldCech»(T), 1)",
			},
			By(
				M,
				curveX.Closed,
				subfield,
				At(field_etale_cohomology.FieldUnitsFirstVanishing, ambient, geometricField)))
		coverage := a.Have(
			"the covering families of the curve's site are a coverage",
			"coverage(«etaleSite», «etaleCovers»)",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		sheaf := curve_etale_sheaves.RationalUnitsSheaf.Read(x)
		onlyZero := a.Have(
			"every class is that of a 1-cocycle on a covering family, a coboundary, so it is the zero class",
			Statement{
				Binders: "∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
					"            prod(num, " +
					"                num → " +
					"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
					"            A)).",
				Hypotheses: []string{"γ ∈ «firstCohomology»(etale_rational_units(«separableField»), U).carrier"},
				Conclusion: "γ = «firstCohomology»(etale_rational_units(«separableField»), U).zero",
			},
			Derive(func(b *Argument) {
				γ := b.FixAs[Set[Prod[Set[siteArrow], Fun[Prod[Nat, Fun[Nat, Prod[siteArrow, siteArrow]]], A]]]](
					"γ")
				member := b.Assume()
				S, cocycle, represented := b.Obtain2As[Set[siteArrow], Fun[Prod[Nat, Fun[Nat, Prod[siteArrow, siteArrow]]], A]](
					"take a covering family and a cocycle representing the class",
					"∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
						"∃c:(prod(num, "+
						"            num → "+
						"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
						"        A). "+
						"    S ∈ «etaleCovers»(U) ∧ "+
						"    c ∈ cocycles(«rationalCech»(S), 1) ∧ "+
						"    γ = "+
						"    site_cech_class(int_ring, "+
						"        «etaleSite», "+
						"        «etaleCovers», "+
						"        etale_rational_units(«separableField»), "+
						"        «pullback», "+
						"        U, "+
						"        S, "+
						"        c)",
					By(
						member,
						At(
							first_cech.FirstCechRepresented, intRing, etaleSite, etaleCovers, rationalUnits, pullback, U, γ)))
				parts := b.Conjuncts(
					represented,
					"S covers U",
					"c is a cocycle",
					"it represents the class")
				exact := b.Have(
					"every 1-cocycle of the rational units on S is a coboundary",
					"cocycles(«rationalCech»(S), 1) = coboundaries(«rationalCech»(S), 1)",
					By(hilbert, object, parts[0], At(Read(RationalUnitsCechExact, x), one, U, S)))
				b.Show(
					"the class of a coboundary is the zero class",
					By(
						coverage,
						sheaf,
						object,
						parts[0],
						parts[1],
						parts[2],
						exact,
						At(
							first_cech.FirstCechClassBoundary,
							intRing,
							etaleSite,
							etaleCovers,
							rationalUnits,
							pullback,
							U,
							S,
							cocycle)))
			}))
		firstModule := a.Have(
			"the first cohomology is a module",
			"module_on(int_ring, «firstCohomology»(etale_rational_units(«separableField»), U))",
			By(
				coverage,
				curve_etale_sheaves.RationalUnitsPresheaf.Read(x),
				object,
				At(first_cech.FirstCechModuleOn, intRing, etaleSite, etaleCovers, rationalUnits, pullback, U)))
		zeroIn := a.Have(
			"its zero is an element of it",
			"«firstCohomology»(etale_rational_units(«separableField»), U).zero ∈ "+
				"«firstCohomology»(etale_rational_units(«separableField»), U).carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(firstModule))))
		a.Show(
			"so the zero class is the only class",
			BySets(onlyZero, zeroIn))
	}),
	Reading: "This is Hilbert's Theorem 90 for the generic point. Only degree one " +
		"is claimed and only the vanishing of H¹ of finite Galois groups is used; the " +
		"vanishing in higher degrees needs Tsen's theorem and is RationalUnitsAcyclic.",
})}
