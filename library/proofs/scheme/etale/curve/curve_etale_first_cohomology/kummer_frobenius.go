// kummer_frobenius.go — an automorphism of the separable closure that keeps
// the two geometric charts acts on the first cohomology of the n-th roots of
// unity at the geometric curve compatibly with the inclusion in the units, and
// an extension of the Frobenius so acts, through the identification with the
// Kummer classes, as the Frobenius on them.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsOfUnityTransportInclusion — an automorphism p of the separable closure
// that keeps the two geometric charts carries the first cohomology of the n-th
// roots of unity at the geometric curve to itself, and the inclusion of the
// roots of unity in the units commutes with it: p transports the roots of
// unity and the units to themselves (ChartAutomorphismRootsOfUnityTransport,
// ChartAutomorphismUnitsTransport), fixing the curve (ChartAutomorphismActs),
// and on sections the inclusion commutes with p, so CechTransport's clauses
// for the transport and for maps apply.
var RootsOfUnityTransportInclusion = rootsOfUnityTransportInclusionThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityTransportInclusion",
	Key:  "prop_98d0d453e19c7e6b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀p:permutation(A). " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
			"«chartAutomorphism»(p)",
			"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier",
		},
		Conclusion: "«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ) ∈ " +
			"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier ∧ " +
			"«transportOnFirst»(p, etale_units(«separableField»), «inclusionOnFirst»(γ)) = " +
			"«inclusionOnFirst»(«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		p *Expr[symmetric_group.Permutation[A]],
		γ *Expr[firstClass],
		prime, chart, class Fact,
	) {
		fixes := a.Have(
			"the automorphism of the site p induces fixes the curve",
			"curve_etale_automorphism(«separableField», p).obj(«geometricBase») = «geometricBase»",
			By(chart, curve_etale_automorphism.ChartAutomorphismActs.Read(x).At(p)))
		exact := a.Have(
			"the Kummer sequence is exact",
			"site_short_exact(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
				"    «powerMap»(n))",
			By(prime, curve_etale_sheaves.KummerSequenceExact.Read(x).At(n)))
		site := a.Have(
			"the site is a coverage holding the curve, the roots of unity and "+
				"the units are presheaves, the inclusion a map, and p transports both",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"module_site_presheaf(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback») ∧ "+
				"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
				"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u) ∧ "+
				"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)) ∧ "+
				"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(
				chart,
				curve_etale_site.EtaleSiteCoverage.Read(x),
				curve_etale_site.CurveEtaleSite.Read(x),
				site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(exact)),
				site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(exact)),
				site.ShortExactInclusion.Read(exact),
				curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, n),
				curve_etale_sheaves.ChartAutomorphismUnitsTransport.Read(x).At(p)))
		transport := a.Conjuncts(
			GroupPremises(
				site,
				cech_transport.CechTransport.Inst(
					TypeBinder.BindB[Int](),
					TypeBinder.BindA[siteObject](),
					TypeBinder.BindM[siteArrow](),
					TypeBinder.BindD[A](),
					TypeBinder.BindE[A](),
					TypeBinder.BindH[A](),
					TypeBinder.BindI[A](),
					TypeBinder.BindZ[A](),
					TypeBinder.BindN[A](),
					TypeBinder.BindG[A]()).At(
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("«geometricBase»"))),
			"the transport is an isomorphism of first cohomology at the curve and at its image",
			"compatible with composition",
			"with maps of presheaves",
			"with connecting maps",
			"and trivial for an automorphism equivalent to the identity")
		linear := a.Conjuncts(
			a.Unfolded(transport[0], module_homomorphism.ModuleIsomorphismDef),
			"the transport is a homomorphism",
			"one-to-one",
			"onto")[0]
		a.Show(
			"the transport keeps the first cohomology at the "+
				"curve, which it fixes, and commutes with the inclusion",
			By(
				class,
				fixes,
				site,
				module_homomorphism.HomIn.Read(linear),
				transport[2].At(
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"))))
	}),
})}

// KummerFirstFrobenius — an isomorphism ψ of the first cohomology of the
// n-th roots of unity with the Kummer classes of level n whose first
// components are Φ of the induced class of units commutes with every
// extension p of the Frobenius, when Φ does: the first components of ψ of the
// transport of γ are Φ of the transport of the class of units of γ
// (RootsOfUnityTransportInclusion), the Frobenius image of Φ of that class,
// which is the first components of the Frobenius image of ψ(γ)
// (KummerFrobenius), and first components are one-to-one on the Kummer classes
// (GeometricKummerPic).
var KummerFirstFrobenius = kummerFirstFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstFrobenius",
	Key:  "prop_4777d3f4b2c2ddc2",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀Φ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(set(A), set(A)))). " +
			"∀ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(prod(set(A), set(A)), A))). " +
			"∀p:permutation(A). " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
			"∀q:permutation(A). " +
				"∀δ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
				"            prod(num, " +
				"                num → " +
				"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
				"            A)). " +
				"    «frobeniusExtends»(q) ∧ δ ∈ «unitsFirst».carrier ⇒ " +
				"    Φ(«transportOnFirst»(q, etale_units(«separableField»), δ)) = «frobeniusOnClasses»(Φ(δ))",
			"module_isomorphism(int_ring, " +
				"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), " +
				"    group_integer_module(«geometricKummer»(n)), " +
				"    ψ)",
			"∀δ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
				"            prod(num, " +
				"                num → " +
				"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
				"            A)). " +
				"    δ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier ⇒ " +
				"    image(fst, ψ(δ)) = Φ(«inclusionOnFirst»(δ))",
			"«frobeniusExtends»(p)",
			"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier",
		},
		Conclusion: "ψ(«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ)) = " +
			"«frobeniusOnKummer»(ψ(γ))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		Φ *Arrow[firstClass, pairClassClass],
		ψ *Arrow[firstClass, kummerClass],
		p *Expr[symmetric_group.Permutation[A]],
		γ *Expr[firstClass],
		prime, frobenius, iso, firsts, extends, class Fact,
	) {
		chart := a.Simplified(
			GroupPremises(extends, curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
		transported := a.Conjuncts(
			GroupPremises(prime, chart, class, RootsOfUnityTransportInclusion.Read(x).At(n, p, γ)),
			"p carries γ to a class of the roots of unity",
			"commuting with the inclusion in the units")
		transport := a.TermAs[firstClass](
			"«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ)")
		included := a.Conjuncts(
			GroupPremises(prime, RootsOfUnityFirstInclusion.Read(x).At(n)),
			"the inclusion induces a homomorphism",
			"which is one-to-one",
			"onto the classes the n-th power kills")
		unitsClass := a.Have(
			"γ induces a class of units",
			"«inclusionOnFirst»(γ) ∈ «unitsFirst».carrier",
			By(class, module_homomorphism.HomIn.Read(included[0])))
		kummerMap := a.Conjuncts(
			a.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"ψ is a homomorphism",
			"which is one-to-one",
			"onto the Kummer classes")
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		kummer := a.Conjuncts(
			a.Have(
				"the Frobenius permutes the Kummer classes of level n, "+
					"compatibly with first components, which are one-to-one on them",
				"group_isomorphism(«geometricKummer»(n), «geometricKummer»(n), «frobeniusOnKummer») ∧ "+
					"(∀C:set(prod(prod(set(A), set(A)), A)). "+
					"    C ∈ «geometricKummer»(n).carrier ⇒ "+
					"    image(fst, «frobeniusOnKummer»(C)) = «frobeniusOnClasses»(image(fst, C))) ∧ "+
					"injective_on(«geometricKummer»(n).carrier, image(fst))",
				By(
					positive,
					kummer_pair.KummerFrobenius.Read(x).At(n, n),
					kummer_pair.GeometricKummerPic.Read(x).At(n),
					group_homomorphism.GroupIsomorphismDef)),
			"the Frobenius permutes the Kummer classes",
			"compatibly with first components",
			"which are one-to-one on them")
		kummerN := a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(n)")
		frobeniusOnKummer := a.TermAs[Fun[kummerClass, kummerClass]]("«frobeniusOnKummer»")
		members := a.Have(
			"ψ(γ), ψ of the transport of γ and the Frobenius image of ψ(γ) are Kummer classes of level n",
			"ψ(γ) ∈ «geometricKummer»(n).carrier ∧ "+
				"ψ(«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ)) ∈ "+
				"«geometricKummer»(n).carrier ∧ "+
				"«frobeniusOnKummer»(ψ(γ)) ∈ «geometricKummer»(n).carrier",
			By(
				class,
				transported[0],
				module_homomorphism.HomIn.Read(kummerMap[0]),
				tate_module.GroupIntegerModuleDef,
				kummer[0],
				group_homomorphism.GroupIsomorphismDef.At(kummerN, kummerN, frobeniusOnKummer),
				group_homomorphism.GroupHomomorphism.At(kummerN, kummerN, frobeniusOnKummer)))
		first := a.Have(
			"their first components agree, both the Frobenius image of Φ of the class of units of γ",
			"image(fst, ψ(«transportOnFirst»(p, etale_roots_of_unity(«separableField», n), γ))) = "+
				"image(fst, «frobeniusOnKummer»(ψ(γ)))",
			By(
				class,
				transported[0],
				transported[1],
				extends,
				unitsClass,
				members,
				firsts.At(transport),
				firsts.At(γ),
				frobenius.At(p, a.TermAs[firstClass]("«inclusionOnFirst»(γ)")),
				kummer[1].At(ψ.Apply(γ))))
		a.Show(
			"first components are one-to-one on the Kummer classes",
			By(first, members, kummer[2], functions.InjectiveOnDef))
	}),
})}
