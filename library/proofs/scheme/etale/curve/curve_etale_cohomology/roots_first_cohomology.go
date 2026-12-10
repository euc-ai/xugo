// roots_first_cohomology.go — the first cohomology of the n-th roots of unity
// on the geometric curve: the comparison with Čech cohomology commutes with
// every automorphism of the separable closure that keeps the two geometric
// charts, and the first cohomology is the n-torsion of the classes of degree
// zero, compatibly with the Frobenius.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTree a tree of the Godement resolution on the étale site of the
// curve, read at chains of lifts of places; godementClass a class of
// cochains of such trees, an element of a Godement cohomology module.
type (
	godementTree  = Fun[Prod[Nat, Fun[Nat, Prod[Set[A], Fun[A, A]]]], Prod[siteObject, Prod[Fun[A, A], A]]]
	godementClass = Set[Fun[Nat, Set[godementTree]]]
)

// rootsTransportIsomorphism — an automorphism of the separable closure that
// keeps the two geometric charts acts on the cohomology of the n-th roots of
// unity at the curve by an automorphism in every degree: it transports the
// roots of unity to themselves (ChartAutomorphismRootsOfUnityTransport), and
// on every sheaf it so transports it acts on the cohomology at the curve by
// automorphisms (ChartAutomorphismGodementTransport).
var rootsTransportIsomorphism = rootsTransportIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "rootsTransportIsomorphism",
	Key:  "prop_ee3bc722895b6f65",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num. ∀p:permutation(A). ∀d:num.",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
		},
		Conclusion: "module_isomorphism(int_ring, " +
			"    «cohomology»(etale_roots_of_unity(«separableField», n), d), " +
			"    «cohomology»(etale_roots_of_unity(«separableField», n), d), " +
			"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), d))",
	}, func(a *Argument, x Fact, n *Expr[Nat], p *Expr[Permutation[A]], d *Expr[Nat], chart Fact) {
		roots := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
			"etale_roots_of_unity(«separableField», n)")
		transports := a.Have(
			"p transports the n-th roots of unity to themselves",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «transport»(p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(chart, curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, n)))
		transported := a.Conjuncts(
			GroupPremises(
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				chart,
				transports,
				ChartAutomorphismGodementTransport.Read(x).At(roots, p)),
			"the transport is a cochain map of the complex at the curve",
			"an automorphism of the cohomology in every degree",
			"sending the class of a section to the class of its image",
			"commuting with the comparison with Čech cohomology",
			"and with the maps of sheaves p respects")
		a.Show(
			"the transport is an automorphism of the cohomology in degree d",
			By(transported[1].At(d)))
	}),
})}

// RootsOfUnityComparisonTransport — on the first cohomology of the n-th roots
// of unity at the curve, the comparison of Godement with Čech cohomology
// carries the transport along an automorphism of the separable closure that
// keeps the two geometric charts to the transport of Čech classes: the
// automorphism transports the roots of unity to themselves
// (ChartAutomorphismRootsOfUnityTransport), and on every sheaf it so
// transports the comparison commutes with the transport
// (ChartAutomorphismGodementTransport).
var RootsOfUnityComparisonTransport = rootsOfUnityComparisonTransportThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityComparisonTransport",
	Key:  "prop_6d19465d74a44f31",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀p:permutation(A). " +
			"∀κ:set(num → " +
			"        set(prod(num, num → prod(set(A), A → A)) → " +
			"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
			"κ ∈ «cohomology»(etale_roots_of_unity(«separableField», n), 1).carrier",
		},
		Conclusion: "«comparison»(etale_roots_of_unity(«separableField», n), " +
			"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 1, κ)) = " +
			"«transportOnFirst»(p, " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «comparison»(etale_roots_of_unity(«separableField», n), κ))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		p *Expr[symmetric_group.Permutation[A]],
		chart Fact,
		κ *Expr[godementClass],
		class Fact,
	) {
		roots := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
			"etale_roots_of_unity(«separableField», n)")
		transports := a.Have(
			"p transports the n-th roots of unity to themselves",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «transport»(p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(chart, curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, n)))
		transported := a.Conjuncts(
			GroupPremises(
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				chart,
				transports,
				ChartAutomorphismGodementTransport.Read(x).At(roots, p)),
			"the transport is a cochain map of the complex at the curve",
			"an automorphism of the cohomology in every degree",
			"sending the class of a section to the class of its image",
			"commuting with the comparison with Čech cohomology",
			"and with the maps of sheaves p respects")
		a.Show(
			"the comparison commutes with the transport of the "+
				"roots of unity, which p transports to themselves",
			By(class, transported[3].At(κ)))
	}),
})}

// RootsOfUnityFirstCohomology — for n prime to the characteristic, the first
// cohomology of the n-th roots of unity is the n-torsion of the classes of
// degree zero, compatibly with every extension of the Frobenius. The first
// Godement cohomology is the first Čech cohomology through the comparison
// (FirstCohomologyIsCech), the Kummer classes identify the latter
// (KummerFirstCohomology), and their first components are the n-torsion of
// degree zero (GeometricKummerPic). The comparison carries the transport
// along a Frobenius extension to the Čech transport
// (RootsOfUnityComparisonTransport), the Kummer identification carries that
// to the Frobenius on Kummer classes, and first components carry that to the
// Frobenius on classes (KummerFrobenius).
var RootsOfUnityFirstCohomology = rootsOfUnityFirstCohomologyThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityFirstCohomology",
	Key:  "prop_d9c0181560b00c1c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
		},
		Conclusion: "∃ψ:(set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))) → " +
			"        set(prod(set(A), set(A)))). " +
			"    group_isomorphism(module_additive_group(«godementFirst»), " +
			"        «geometricPicZeroTorsion»(n), " +
			"        ψ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ∧ κ ∈ «godementFirst».carrier ⇒ " +
			"        ψ(«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 1, κ)) = " +
			"        «frobeniusOnClasses»(ψ(κ)))",
		Abbrev: Abbrev{
			// The first Godement cohomology of the n-th roots of unity and the first Čech cohomology.
			{Name: "godementFirst", Text: "«cohomology»(etale_roots_of_unity(«separableField», n), 1)"},
			{Name: "cechFirst", Text: "«firstCohomology»(etale_roots_of_unity(«separableField», n), " +
				"    «geometricBase»)"},
		},
	}, func(a *Argument, x Fact, n *Expr[Nat], prime Fact) {
		site := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		conservative := curve_etale_site.EtalePlacesConservative.Read(x)
		sheaf := curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n)
		roots := a.Term("etale_roots_of_unity(«separableField», n)")
		siteTerms := []TermLike{
			a.Term("int_ring"),
			a.Term("«etaleSite»"),
			a.Term("«etaleCovers»"),
			a.Term("«places»"),
			a.Term("«placeLifts»"),
			a.Term("«liftImage»"),
			roots,
			a.Term("«pullback»"),
		}
		cech := a.Have(
			"the first Godement cohomology is the first Čech cohomology through the comparison",
			"module_isomorphism(int_ring, "+
				"    «godementFirst», "+
				"    «cechFirst», "+
				"    «comparison»(etale_roots_of_unity(«separableField», n)))",
			By(
				site[0],
				site[1],
				conservative,
				sheaf,
				At(sheaf_cech_comparison.FirstCohomologyIsCech, append(siteTerms, a.Term("«geometricBase»"))...)))
		_, kummer := a.UnpackAs[Fun[Nat, Fun[firstClass, kummerClass]]](
			curve_etale_first_cohomology.KummerFirstCohomology.Read(x), "ψ")
		levels := a.Conjuncts(
			kummer,
			"at each level prime to the characteristic ψ identifies the Kummer classes",
			"ψ commutes with the transitions")
		identification := a.Conjuncts(
			GroupPremises(prime, levels[0].At(n)),
			"ψ(n) is an isomorphism onto the Kummer classes",
			"ψ(n) carries each transport to the Frobenius on Kummer classes")
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		pic := a.Have(
			"first components identify the Kummer classes with the n-torsion of degree zero",
			"group_isomorphism(«geometricKummer»(n), «geometricPicZeroTorsion»(n), image(fst))",
			By(positive, kummer_pair.GeometricKummerPic.Read(x).At(n)))
		cechParts := a.Conjuncts(
			a.Unfolded(cech, module_homomorphism.ModuleIsomorphismDef),
			"the comparison is linear",
			"the comparison is one-to-one",
			"the comparison is onto the first Čech cohomology")
		cechGroups := a.Have(
			"so the comparison is an isomorphism of the additive groups",
			"group_isomorphism(module_additive_group(«godementFirst»), "+
				"    module_additive_group(«cechFirst»), "+
				"    «comparison»(etale_roots_of_unity(«separableField», n)))",
			Unfold(group_homomorphism.GroupIsomorphismDef),
			By(
				cechParts[1],
				cechParts[2],
				module_homomorphism.HomGroup.Read(cechParts[0]),
				module_record.ModuleAdditiveGroupFields))
		kummerParts := a.Conjuncts(
			a.Unfolded(identification[0], module_homomorphism.ModuleIsomorphismDef),
			"ψ(n) is linear",
			"ψ(n) is one-to-one",
			"ψ(n) is onto the Kummer classes")
		kummerGroups := a.Have(
			"so ψ(n) is an isomorphism of the additive group of the Čech cohomology with the Kummer classes",
			"group_isomorphism(module_additive_group(«cechFirst»), «geometricKummer»(n), ψ(n))",
			By(
				identification[0],
				At(
					tate_module.IntegerModuleIsomorphismGroups,
					a.Term("«cechFirst»"),
					a.Term("«geometricKummer»(n)"),
					a.Term("ψ(n)"))))
		cechAdditive := a.TermAs[GroupOps[firstClass]]("module_additive_group(«cechFirst»)")
		kummerGroupOps := a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(n)")
		kummerMap := a.TermAs[Fun[firstClass, kummerClass]]("ψ(n)")
		godementAdditive := a.TermAs[GroupOps[godementClass]]("module_additive_group(«godementFirst»)")
		comparisonMap := a.TermAs[Fun[godementClass, firstClass]](
			"«comparison»(etale_roots_of_unity(«separableField», n))")
		composite := a.TermAs[Fun[godementClass, kummerClass]](
			"ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n))")
		firstComponents := a.TermAs[Fun[kummerClass, pairClassClass]]("image(fst)")
		kummerComposite := a.Have(
			"ψ(n) after the comparison is an isomorphism onto the Kummer classes",
			"group_isomorphism(module_additive_group(«godementFirst»), "+
				"    «geometricKummer»(n), "+
				"    ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n)))",
			By(
				cechGroups,
				kummerGroups,
				group_isomorphism.IsomorphismCompose.At(
					godementAdditive, cechAdditive, kummerGroupOps, comparisonMap, kummerMap)))
		a.Take(a.TermAs[Fun[godementClass, pairClassClass]](
			"image(fst) ∘ (ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n)))"))
		isomorphism := a.Have(
			"so is the composite with the first components onto the n-torsion of degree zero",
			"group_isomorphism(module_additive_group(«godementFirst»), "+
				"    «geometricPicZeroTorsion»(n), "+
				"    image(fst) ∘ (ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n))))",
			By(
				kummerComposite,
				pic,
				group_isomorphism.IsomorphismCompose.At(
					godementAdditive,
					kummerGroupOps,
					a.TermAs[GroupOps[pairClassClass]]("«geometricPicZeroTorsion»(n)"),
					composite,
					firstComponents)))
		composition := a.Have(
			"the composite sends a class to the first components of ψ(n) at its comparison",
			"image(fst) ∘ (ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n))) = "+
				"λκ. image(fst, ψ(n, «comparison»(etale_roots_of_unity(«separableField», n), κ)))",
			By(
				functions.ComposeApply.At(firstComponents, composite),
				functions.ComposeApply.At(kummerMap, comparisonMap)))
		frobenius := a.Have(
			"the composite carries each transport along a Frobenius extension to the Frobenius on classes",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"«frobeniusExtends»(p)",
					"κ ∈ «godementFirst».carrier",
				},
				Conclusion: "(image(fst) ∘ (ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n))))( " +
					"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 1, κ)) = " +
					"«frobeniusOnClasses»( " +
					"    (image(fst) ∘ (ψ(n) ∘ «comparison»(etale_roots_of_unity(«separableField», n))))(κ))",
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
					"«comparison»(etale_roots_of_unity(«separableField», n), "+
						"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 1, κ)) = "+
						"«transportOnFirst»(p, "+
						"    etale_roots_of_unity(«separableField», n), "+
						"    «comparison»(etale_roots_of_unity(«separableField», n), κ))",
					By(
						given[0],
						given[1],
						given[2],
						curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p),
						RootsOfUnityComparisonTransport.Read(x).At(n, p, κ)))
				cechClass := b.Have(
					"the comparison of κ is a first Čech class",
					"«comparison»(etale_roots_of_unity(«separableField», n), κ) ∈ «cechFirst».carrier",
					By(given[2], cech, module_homomorphism.ModuleIsomorphismDef, module_homomorphism.HomIn))
				kummerSquare := b.Have(
					"ψ(n) carries the Čech transport to the Frobenius on Kummer classes",
					"ψ(n, "+
						"    «transportOnFirst»(p, "+
						"        etale_roots_of_unity(«separableField», n), "+
						"        «comparison»(etale_roots_of_unity(«separableField», n), κ))) = "+
						"«frobeniusOnKummer»(ψ(n, «comparison»(etale_roots_of_unity(«separableField», n), κ)))",
					By(
						given[0],
						given[1],
						cechClass,
						identification[1].At(
							p, b.TermAs[firstClass]("«comparison»(etale_roots_of_unity(«separableField», n), κ)"))))
				kummerClassIn := b.Have(
					"ψ(n) of it is a Kummer class",
					"ψ(n, «comparison»(etale_roots_of_unity(«separableField», n), κ)) ∈ «geometricKummer»(n).carrier",
					By(
						cechClass,
						module_homomorphism.HomIn.Read(kummerParts[0]).AsFact().At(
							b.TermAs[firstClass]("«comparison»(etale_roots_of_unity(«separableField», n), κ)"))))
				picSquare := b.Have(
					"first components carry the Frobenius on Kummer classes to the Frobenius on classes",
					"image(fst, "+
						"    «frobeniusOnKummer»(ψ(n, «comparison»(etale_roots_of_unity(«separableField», n), κ)))) = "+
						"«frobeniusOnClasses»( "+
						"    image(fst, ψ(n, «comparison»(etale_roots_of_unity(«separableField», n), κ))))",
					By(kummerClassIn, kummer_pair.KummerFrobenius.Read(x).At(n, b.TermAs[Nat]("1"))))
				b.Show(
					"compose the three squares",
					composition.Rw(),
					By(comparisonSquare, kummerSquare, picSquare))
			}))
		a.Show(
			"the composite is the isomorphism",
			By(isomorphism, frobenius))
	}),
})}
