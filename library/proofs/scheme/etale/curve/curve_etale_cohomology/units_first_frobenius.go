// units_first_frobenius.go — the units as a module over the integers, an
// integer acting by its power; and their first cohomology on the geometric
// curve: the comparison with Čech cohomology commutes with every automorphism
// of the separable closure that keeps the two geometric charts, and the first
// cohomology is the group of classes of invertible pairs, compatibly with the
// Frobenius.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitsScalarPower — on the units of an object, read as a module over the
// integers, a natural number n acts as the n-th power of the field: the
// integer module of a group acts by powers, and the units' group operations
// are the field's.
var UnitsScalarPower = unitsScalarPowerThm{family.Add(registry.ProofEntry{
	Name: "UnitsScalarPower",
	Key:  "prop_268630250701e7e",
	Build: family.Theorem(
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n:num. ∀s:A. "+
			"    etale_units(F, U).smul(int_of_num(n), s) = monoid_pow(F.mul, F.one, s, n)",
		func(a *Argument, F *Expr[FieldOps[A]], U *Expr[siteObject], n *Expr[Nat], s *Expr[A]) {
			a.Show(
				"the integer module of the units acts by the power at a nonnegative integer",
				Simp(
					Fwd(curve_etale_sheaves.EtaleUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(field.FieldUnitsDef)),
				By(Normalized, int_embed.EmbedNonneg.At(n), int_embed.OfNumRetract.At(n)))
		}),
})}

// UnitsComparisonTransport — on the first cohomology of the units at the
// curve, the comparison of Godement with Čech cohomology carries the
// transport along an automorphism of the separable closure that keeps the two
// geometric charts to the transport of Čech classes: the automorphism
// transports the units to themselves (ChartAutomorphismUnitsTransport), and on
// every sheaf it so transports the comparison commutes with the transport
// (ChartAutomorphismGodementTransport).
var UnitsComparisonTransport = unitsComparisonTransportThm{family.Add(registry.ProofEntry{
	Name: "UnitsComparisonTransport",
	Key:  "prop_9113328e1b7b6091",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀p:permutation(A). " +
			"∀κ:set(num → " +
			"        set(prod(num, num → prod(set(A), A → A)) → " +
			"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
			"κ ∈ «cohomology»(etale_units(«separableField»), 1).carrier",
		},
		Conclusion: "«comparison»(etale_units(«separableField»), " +
			"    «transportOnCohomology»(p, etale_units(«separableField»), 1, κ)) = " +
			"«transportOnFirst»(p, " +
			"    etale_units(«separableField»), " +
			"    «comparison»(etale_units(«separableField»), κ))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		chart Fact,
		κ *Expr[godementClass],
		class Fact,
	) {
		units := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]]("etale_units(«separableField»)")
		transports := a.Have(
			"p transports the units to themselves",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «transport»(p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(chart, curve_etale_sheaves.ChartAutomorphismUnitsTransport.Read(x).At(p)))
		transported := a.Conjuncts(
			GroupPremises(
				curve_etale_sheaves.UnitsSheaf.Read(x),
				chart,
				transports,
				ChartAutomorphismGodementTransport.Read(x).At(units, p)),
			"the transport is a cochain map of the complex at the curve",
			"an automorphism of the cohomology in every degree",
			"sending the class of a section to the class of its image",
			"commuting with the comparison with Čech cohomology",
			"and with the maps of sheaves p respects")
		a.Show(
			"the comparison commutes with the transport of the units, which p transports to themselves",
			By(class, transported[3].At(κ)))
	}),
})}

// UnitsGodementFirstCohomology — the first cohomology of the units on the
// geometric curve is the group of classes of invertible pairs, as modules over
// the integers and compatibly with every extension of the Frobenius: the
// first Godement cohomology is the first Čech cohomology through the
// comparison (FirstCohomologyIsCech), which FirstCohomologyOfUnits identifies
// with the classes, the transport along an extension going to the Frobenius on
// classes; the comparison carries the Godement transport to the Čech transport
// (UnitsComparisonTransport).
var UnitsGodementFirstCohomology = unitsGodementFirstCohomologyThm{family.Add(registry.ProofEntry{
	Name: "UnitsGodementFirstCohomology",
	Key:  "prop_3706c48a73695b8b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "∃Φ:(set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))) → " +
			"        set(prod(set(A), set(A)))). " +
			"    module_isomorphism(int_ring, " +
			"        «unitsCohomology»(1), " +
			"        group_integer_module(«geometricPic»), " +
			"        Φ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ∧ κ ∈ «unitsCohomology»(1).carrier ⇒ " +
			"        Φ(«transportOnCohomology»(p, etale_units(«separableField»), 1, κ)) = " +
			"        «frobeniusOnClasses»(Φ(κ)))",
	}, func(a *Argument, x Fact) {
		site := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		cech := a.Have(
			"the first Godement cohomology is the first Čech cohomology through the comparison",
			"module_isomorphism(int_ring, "+
				"    «unitsCohomology»(1), "+
				"    «unitsFirst», "+
				"    «comparison»(etale_units(«separableField»)))",
			By(
				site[0],
				site[1],
				curve_etale_site.EtalePlacesConservative.Read(x),
				curve_etale_sheaves.UnitsSheaf.Read(x),
				At(
					sheaf_cech_comparison.FirstCohomologyIsCech,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("«places»"),
					a.Term("«placeLifts»"),
					a.Term("«liftImage»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«geometricBase»"))))
		units := a.Conjuncts(
			curve_etale_first_cohomology.FirstCohomologyOfUnits.Read(x),
			"the units over the curve are the nonzero closed constants",
			"some ψ identifies the first Čech cohomology with the classes")
		_, classes := a.UnpackAs[Fun[firstClass, pairClassClass]](units[1], "ψ")
		identification := a.Conjuncts(
			classes,
			"ψ is an isomorphism onto the integer module of the classes",
			"ψ sends the connecting image of a divisor to the class of its pair",
			"ψ carries each transport to the Frobenius on classes")
		a.Take(
			a.TermAs[Fun[godementClass, pairClassClass]]("ψ ∘ «comparison»(etale_units(«separableField»))"))
		isomorphism := a.Have(
			"ψ after the comparison is an isomorphism onto the integer module of the classes",
			"module_isomorphism(int_ring, "+
				"    «unitsCohomology»(1), "+
				"    group_integer_module(«geometricPic»), "+
				"    ψ ∘ «comparison»(etale_units(«separableField»)))",
			By(cech, identification[0], module_homomorphism.IsomorphismCompose))
		frobenius := a.Have(
			"the composite carries each transport along a Frobenius extension to the Frobenius on classes",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"«frobeniusExtends»(p)",
					"κ ∈ «unitsCohomology»(1).carrier",
				},
				Conclusion: "(ψ ∘ «comparison»(etale_units(«separableField»)))( " +
					"    «transportOnCohomology»(p, etale_units(«separableField»), 1, κ)) = " +
					"«frobeniusOnClasses»((ψ ∘ «comparison»(etale_units(«separableField»)))(κ))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[symmetric_group.Permutation[A]]("p")
				κ := b.FixAs[godementClass]("κ")
				given := b.Conjuncts(
					b.Assume(),
					"p is an automorphism of the separable closure",
					"p is the Frobenius on the geometric field",
					"κ is a first Godement class")
				comparisonSquare := b.Have(
					"the comparison carries the Godement transport to the Čech transport",
					"«comparison»(etale_units(«separableField»), "+
						"    «transportOnCohomology»(p, etale_units(«separableField»), 1, κ)) = "+
						"«transportOnFirst»(p, "+
						"    etale_units(«separableField»), "+
						"    «comparison»(etale_units(«separableField»), κ))",
					By(
						given[0],
						given[1],
						given[2],
						curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p),
						UnitsComparisonTransport.Read(x).At(p, κ)))
				cechClass := b.Have(
					"the comparison of κ is a first Čech class",
					"«comparison»(etale_units(«separableField»), κ) ∈ «unitsFirst».carrier",
					By(given[2], cech, module_homomorphism.ModuleIsomorphismDef, module_homomorphism.HomIn))
				b.Show(
					"ψ carries the Čech transport to the Frobenius on classes",
					By(
						comparisonSquare,
						given[0],
						given[1],
						cechClass,
						identification[2].At(p, b.TermAs[firstClass]("«comparison»(etale_units(«separableField»), κ)")),
						functions.ComposeApply))
			}))
		a.Show(
			"the composite is the isomorphism",
			By(isomorphism, frobenius))
	}),
})}
