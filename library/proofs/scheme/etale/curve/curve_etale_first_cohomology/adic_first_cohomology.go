// adic_first_cohomology.go — the ℓ-adic first cohomology of the geometric
// curve, in its Čech form, is the Tate module of the classes of degree
// zero, compatibly with the Frobenius, and is free of rank twice the genus;
// with what its proof reads of the Čech levels: that n kills the first
// cohomology of the n-th roots of unity, that an automorphism keeping the two
// geometric charts commutes there with the l-th power, and that the levels l^j
// form a tower.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsOfUnityCechTorsion — for n prime to the characteristic, n kills the first Čech cohomology of the
// n-th roots of unity on the geometric curve: its additive group embeds, by ψ(n) of KummerFirstCohomology
// followed by the first components, in the n-torsion of the classes of degree zero.
var RootsOfUnityCechTorsion = rootsOfUnityCechTorsionThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityCechTorsion",
	Key:  "prop_e419b85051acc7b4",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
			"γ ∈ «cech».carrier",
		},
		Conclusion: "«cech».smul(int_of_num(n), γ) = «cech».zero",
		Abbrev: Abbrev{
			// The first Čech cohomology of the n-th roots of unity at the curve.
			{Name: "cech", Text: "«firstCohomology»(etale_roots_of_unity(«separableField», n), " +
				"    «geometricBase»)"},
		},
	}, func(a *Argument, x Fact, n *Expr[Nat], γ *Expr[firstClass], prime, class Fact) {
		_, kummer := a.UnpackAs[Fun[Nat, Fun[firstClass, kummerClass]]](KummerFirstCohomology.Read(x), "ψ")
		levels := a.Conjuncts(
			kummer,
			"at each level prime to the characteristic ψ identifies the Kummer classes",
			"ψ commutes with the transitions")
		identification := a.Conjuncts(
			GroupPremises(prime, levels[0].At(n)),
			"ψ(n) is an isomorphism onto the Kummer classes",
			"ψ(n) carries each transport to the Frobenius on Kummer classes")
		kummerParts := a.Conjuncts(
			a.Unfolded(identification[0], module_homomorphism.ModuleIsomorphismDef),
			"ψ(n) is linear",
			"ψ(n) is one-to-one",
			"ψ(n) is onto the Kummer classes")
		kummerGroups := a.Have(
			"so ψ(n) is an isomorphism of the additive group of the cohomology with the Kummer classes",
			"group_isomorphism(module_additive_group(«cech»), «geometricKummer»(n), ψ(n))",
			By(
				identification[0],
				At(
					tate_module.IntegerModuleIsomorphismGroups,
					a.Term("«cech»"),
					a.Term("«geometricKummer»(n)"),
					a.Term("ψ(n)"))))
		cechAdditive := a.TermAs[GroupOps[firstClass]]("module_additive_group(«cech»)")
		kummerGroupOps := a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(n)")
		torsion := a.TermAs[GroupOps[pairClassClass]]("«geometricPicZeroTorsion»(n)")
		kummerMap := a.TermAs[Fun[firstClass, kummerClass]]("ψ(n)")
		firstComponents := a.TermAs[Fun[kummerClass, pairClassClass]]("image(fst)")
		embedding := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"followed by the first components, an isomorphism of the Kummer classes "+
						"onto the n-torsion of degree zero, it embeds the cohomology there",
					"group_isomorphism(module_additive_group(«cech»), «geometricPicZeroTorsion»(n), image(fst) ∘ ψ(n))",
					By(
						kummerGroups,
						prime,
						comm_monoid.MonoidPowDef,
						nat_order.PosIffNonzero,
						kummer_pair.GeometricKummerPic.Read(x).At(n),
						group_isomorphism.IsomorphismCompose.At(
							cechAdditive, kummerGroupOps, torsion, kummerMap, firstComponents))),
				group_homomorphism.GroupIsomorphismDef),
			"the embedding is a homomorphism",
			"it is one-to-one",
			"onto the n-torsion")
		a.Show(
			"a module embedded in the n-torsion of a group is killed by n",
			By(
				class,
				embedding[0],
				embedding[1],
				module_homomorphism.HomSource.Read(kummerParts[0]),
				tate_module.TorsionEmbeddingAnnihilates.At(
					a.TermAs[ModuleOps[Int, firstClass]]("«cech»"),
					a.TermAs[GroupOps[pairClassClass]]("«geometricPicZero»"),
					a.TermAs[Fun[firstClass, pairClassClass]]("image(fst) ∘ ψ(n)"),
					n,
					γ)))
	}),
})}

// RootsOfUnityTransportPower — an automorphism p of the separable closure that keeps the two geometric
// charts commutes, on the first cohomology of the roots of unity at the geometric curve, with the map the
// l-th power induces from the l·n-th to the n-th roots of unity. Over every object p is linear on the
// l·n-th roots of unity, and the integer l acts on them by the l-th power, so p commutes with the l-th
// power section by section; the transport of first Čech cohomology is natural in such a map of sheaves,
// and it fixes the curve (ChartAutomorphismActs).
var RootsOfUnityTransportPower = rootsOfUnityTransportPowerThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityTransportPower",
	Key:  "prop_5a92afe768b53904",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n l:num. " +
			"∀p:permutation(A). " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"«chartAutomorphism»(p)",
			"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», l * n), «geometricBase»).carrier",
		},
		Conclusion: "«transportOnFirst»(p, " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «rootsPowerOnFirst»(γ)) = " +
			"«rootsPowerOnFirst»(«transportOnFirst»(p, etale_roots_of_unity(«separableField», l * n), γ))",
		Abbrev: Abbrev{
			// The map the l-th power induces on first cohomology, from the l·n-th to the n-th roots of unity.
			{Name: "rootsPowerOnFirst", Text: "site_first_cohomology_map(int_ring, " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    etale_roots_of_unity(«separableField», n), " +
				"    «pullback», " +
				"    «geometricBase», " +
				"    «powerMap»(l))"},
		},
	}, func(
		a *Argument,
		x Fact,
		n, l *Expr[Nat],
		p *Expr[Permutation[A]],
		chart Fact,
		γ *Expr[firstClass],
		class Fact,
	) {
		fixes := a.Have(
			"the automorphism of the site p induces fixes the curve",
			"curve_etale_automorphism(«separableField», p).obj(«geometricBase») = «geometricBase»",
			By(chart, curve_etale_automorphism.ChartAutomorphismActs.Read(x).At(p)))
		upper := a.TermAs[Nat]("l * n")
		transport := a.Have(
			"p transports the l·n-th roots of unity to themselves",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», l * n), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», l * n), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(chart, curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, upper)))
		power := a.Have(
			"the integer l acts on an l·n-th root of unity by its l-th power",
			"∀U:prod(set(A), prod(set(A), set(A))). ∀u:A. "+
				"    etale_roots_of_unity(«separableField», l * n, U).smul(int_of_num(l), u) = "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, u, l)",
			Derive(func(b *Argument) {
				b.FixAs[siteObject]("U")
				b.FixAs[A]("u")
				b.Show(
					"the roots of unity act as the units, where an integer acts by the power",
					Simp(
						Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef),
						Fwd(module_record.RestrictModuleDef),
						Fwd(curve_etale_sheaves.EtaleUnitsDef)),
					By(Normalized, int_embed.EmbedNonneg.At(l), int_embed.OfNumRetract.At(l)))
			}))
		commutes := a.Have(
			"p commutes with the l-th power on the sections over every object",
			Statement{
				Binders: "∀W:prod(set(A), prod(set(A), set(A))). ∀u:A.",
				Hypotheses: []string{
					"W ∈ «etaleSite».objects",
					"u ∈ etale_roots_of_unity(«separableField», l * n, W).carrier",
				},
				Conclusion: "permutation_map(p, monoid_pow(X.ambient.mul, X.ambient.one, u, l)) = " +
					"monoid_pow(X.ambient.mul, X.ambient.one, permutation_map(p, u), l)",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[siteObject]("W")
				u := b.FixAs[A]("u")
				given := b.Conjuncts(
					b.Assume(),
					"W is an object",
					"u is an l·n-th root of unity over W")
				linear := b.Conjuncts(
					b.Unfolded(
						b.Have(
							"over W, p is an isomorphism onto the l·n-th roots of unity over its image",
							"module_isomorphism(int_ring, "+
								"    etale_roots_of_unity(«separableField», l * n, W), "+
								"    etale_roots_of_unity(«separableField», "+
								"        l * n, "+
								"        curve_etale_automorphism(«separableField», p).obj(W)), "+
								"    permutation_map(p))",
							By(given[0], site_isomorphism.SiteTransportSections.Read(transport).AsFact().At(W))),
						module_homomorphism.ModuleIsomorphismDef),
					"p is linear over W",
					"one-to-one",
					"onto")
				image := b.TermAs[siteObject]("curve_etale_automorphism(«separableField», p).obj(W)")
				b.Show(
					"so p commutes with multiplication by the integer l, which is the l-th power",
					By(
						given[1],
						power.At(W, u),
						power.At(image, b.TermAs[A]("permutation_map(p, u)")),
						int_ring.IntegerRingCarrierUniversal,
						module_homomorphism.HomSmul.Read(linear[0]).AsFact().At(b.Term("int_of_num(l)"), u)))
			}))
		sites := a.Have(
			"the site is a coverage holding the curve, the two levels are presheaves, "+
				"the l-th power a map between them, and p transports the lower one",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"module_site_presheaf(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», l * n), "+
				"    «pullback») ∧ "+
				"module_site_presheaf(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback») ∧ "+
				"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», l * n), "+
				"    «pullback», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «powerMap»(l)) ∧ "+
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
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(
				chart,
				curve_etale_site.EtaleSiteCoverage.Read(x),
				curve_etale_site.CurveEtaleSite.Read(x),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(upper),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				site.ModuleSheafPresheaf,
				RootsOfUnityPowerSheafMap.Read(x).At(n, l),
				curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, n)))
		natural := a.Conjuncts(
			GroupPremises(
				sites,
				transport,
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
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("«geometricBase»"))),
			"the transport is an isomorphism of first cohomology at the curve and at its image",
			"compatible with composition",
			"with maps of presheaves",
			"with connecting maps",
			"and trivial for an automorphism equivalent to the identity")
		a.Show(
			"the transport is natural in the l-th power, and it fixes the curve",
			By(
				class,
				fixes,
				sites,
				commutes,
				natural[2].At(
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("«powerMap»(l)"),
					a.Term("«powerMap»(l)"))))
	}),
})}

// RootsOfUnityCechTower — the first Čech cohomology modules of the
// l^j-th roots of unity on the geometric curve form a tower under the maps the l-th power induces: each is
// a module, the l-th power is a map of sheaves from each level to the one below, and a map of sheaves
// induces a homomorphism on first Čech cohomology.
var RootsOfUnityCechTower = rootsOfUnityCechTowerThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityCechTower",
	Key:  "prop_6cf2db014e60d241",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀l:num.",
		Conclusion: "tower(int_ring, «cechLevel»(l), «cechStep»(l))",
	}, func(a *Argument, x Fact, l *Expr[Nat]) {
		cover := a.Have(
			"the étale site is a coverage holding the curve",
			"coverage(«etaleSite», «etaleCovers») ∧ «geometricBase» ∈ «etaleSite».objects",
			By(curve_etale_site.EtaleSiteCoverage.Read(x), curve_etale_site.CurveEtaleSite.Read(x)))
		sheafMaps := a.Have(
			"the l-th power maps the l^(j+1)-th roots of unity to the l^j-th",
			"∀j:num. "+
				"    site_sheaf_map(int_ring, "+
				"        «etaleSite», "+
				"        etale_roots_of_unity(«separableField», l ^ (j + 1)), "+
				"        «pullback», "+
				"        etale_roots_of_unity(«separableField», l ^ j), "+
				"        «pullback», "+
				"        «powerMap»(l))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"the level above l^j is l · l^j, and the l-th power maps it to l^j",
					By(
						nat_arith.NatPow,
						nat_arith.Add1,
						RootsOfUnityPowerSheafMap.Read(x).At(b.TermAs[Nat]("l ^ j"), l)))
			}))
		levels := a.Have(
			"each first Čech cohomology is a module",
			"∀k:num. module_on(int_ring, «cechLevel»(l, k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"the first Čech cohomology of a presheaf of modules is a module",
					By(
						cover,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(b.TermAs[Nat]("l ^ k")),
						site.ModuleSheafPresheaf,
						At(
							first_cech.FirstCechModuleOn,
							b.Term("int_ring"),
							b.Term("«etaleSite»"),
							b.Term("«etaleCovers»"),
							b.Term("etale_roots_of_unity(«separableField», l ^ k)"),
							b.Term("«pullback»"),
							b.Term("«geometricBase»"))))
			}))
		maps := a.Have(
			"and each transition is a homomorphism",
			"∀k:num. module_homomorphism(int_ring, «cechLevel»(l, k + 1), «cechLevel»(l, k), «cechStep»(l, k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"a map of sheaves induces a homomorphism on first Čech cohomology",
					By(
						cover,
						sheafMaps.At(k),
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(b.TermAs[Nat]("l ^ (k + 1)")),
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(b.TermAs[Nat]("l ^ k")),
						site.ModuleSheafPresheaf,
						At(
							first_cech.FirstCohomologyMapLinear,
							b.Term("int_ring"),
							b.Term("«etaleSite»"),
							b.Term("«etaleCovers»"),
							b.Term("etale_roots_of_unity(«separableField», l ^ (k + 1))"),
							b.Term("«pullback»"),
							b.Term("«geometricBase»"),
							b.Term("etale_roots_of_unity(«separableField», l ^ k)"),
							b.Term("«pullback»"),
							b.Term("«powerMap»(l)"))))
			}))
		a.Show(
			"so the first Čech cohomology modules form a tower",
			By(levels, maps, derived_limit.TowerDef))
	}),
})}

// CurveAdicFirstCohomology — For a prime ℓ other than the characteristic, the first cohomology of the
// geometric curve with ℓ-adic coefficients is the Tate module of its classes of degree zero, compatibly
// with the Frobenius, and is free of rank twice the genus. Every power of ℓ is prime to the
// characteristic, so KummerFirstCohomology identifies the first cohomology of the ℓ^j-th roots of unity
// with the Kummer classes of level ℓ^j, turning the ℓ-th power into the transition; both sides are towers
// and ℓ^j kills the first, so the identifications pass to the ℓ-adic limits, and KummerTateModule projects
// the limit of the Kummer classes onto the Tate module. The Frobenius acts level by level, where the
// transport commutes with the ℓ-th power maps; the basis of the Tate module (GeometricPicZeroTateRank) is
// carried back.
var CurveAdicFirstCohomology = curveAdicFirstCohomologyThm{family.Add(registry.ProofEntry{
	Name: "CurveAdicFirstCohomology",
	Key:  "prop_ab12dde6a27deb06",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∃ψ:((num → " +
			"            set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                    prod(num, " +
			"                        num → " +
			"                        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                    A))) → " +
			"        num → " +
			"        set(prod(set(A), set(A)))). " +
			"    module_isomorphism(adic_integer_ring(l), " +
			"        «adicFirst»(l), " +
			"        tate_module(«geometricPicZero», l), " +
			"        ψ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀s:(num → " +
			"            set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                    prod(num, " +
			"                        num → " +
			"                        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                    A))). " +
			"        «frobeniusExtends»(p) ∧ s ∈ «adicFirst»(l).carrier ⇒ " +
			"        «transportOnAdicFirst»(p, l, s) ∈ «adicFirst»(l).carrier ∧ " +
			"        ψ(«transportOnAdicFirst»(p, l, s)) = «frobeniusOnTate»(ψ(s)))) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicFirst»(l), 2 * «genus», e))",
		Abbrev: Abbrev{
			// The Kummer classes of level l^j as a module over the integers, their transition and their limit.
			{Name: "kummerLevel", Text: "λj:num. group_integer_module(«geometricKummer»(l ^ j))"},
			{Name: "bond", Text: "λj:num. «geometricKummerTransition»(l ^ j, l)"},
			{Name: "kummerLimit", Text: "adic_limit_module(«kummerLevel», «bond»)"},
			// A Kummer class to its class of pairs, coordinate by coordinate.
			{Name: "project", Text: "tate_module_map(image(fst))"},
		},
	}, func(a *Argument, x Fact, l *Expr[Nat], prime, coprime Fact) {
		powers := a.Have(
			"every power of l is prime to the characteristic",
			"∀j:num. «primeToCharacteristic»(l ^ j)",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(prime, coprime, PrimePowerPrimeToCharacteristic.Read(x).At(l, j))
			}))
		positive := a.Have(
			"a prime is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		_, kummer := a.UnpackAs[Fun[Nat, Fun[firstClass, kummerClass]]](KummerFirstCohomology.Read(x), "ψ")
		levels := a.Conjuncts(
			kummer,
			"at each level prime to the characteristic ψ identifies the first "+
				"cohomology with the Kummer classes, compatibly with the Frobenius",
			"and it turns the l-th power into the Kummer transition")
		isomorphisms := a.Have(
			"level by level ψ is an isomorphism onto the Kummer classes",
			"∀j:num. module_isomorphism(int_ring, «cechLevel»(l, j), «kummerLevel»(j), ψ(l ^ j))",
			By(powers, levels[0]))
		squares := a.Have(
			"and it carries the l-th power to the Kummer transition",
			Statement{
				Binders: "∀j:num. " +
					"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
					"            prod(num, " +
					"                num → " +
					"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
					"            A)).",
				Hypotheses: []string{
					"γ ∈ «cechLevel»(l, j + 1).carrier",
				},
				Conclusion: "ψ(l ^ j, «cechStep»(l, j, γ)) = «bond»(j, ψ(l ^ (j + 1), γ))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				γ := b.FixAs[firstClass]("γ")
				class := b.Assume()
				b.Show(
					"the level above l^j is l · l^j, from which ψ turns the l-th power into the transition",
					By(
						nat_arith.NatPow,
						nat_arith.Add1,
						class,
						powers.At(b.TermAs[Nat]("j + 1")),
						levels[1].At(b.TermAs[Nat]("l ^ j"), l, γ)))
			}))
		killed := a.Have(
			"the first cohomology of level j is killed by l^j",
			Statement{
				Binders: "∀j:num. " +
					"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
					"            prod(num, " +
					"                num → " +
					"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
					"            A)).",
				Hypotheses: []string{
					"γ ∈ «cechLevel»(l, j).carrier",
				},
				Conclusion: "«cechLevel»(l, j).smul(int_pow(int_of_num(l), j), γ) = «cechLevel»(l, j).zero",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				γ := b.FixAs[firstClass]("γ")
				class := b.Assume()
				b.Show(
					"the integer l^j kills the first cohomology of the l^j-th roots of unity",
					Simp(Rev(int_pow.OfNumPow)),
					By(class, powers.At(j), RootsOfUnityCechTorsion.Read(x).At(b.TermAs[Nat]("l ^ j"), γ)))
			}))
		limit := a.Have(
			"so ψ level by level is an isomorphism of the l-adic limits",
			"module_isomorphism(adic_integer_ring(l), "+
				"    «adicFirst»(l), "+
				"    «kummerLimit», "+
				"    λs:(num → "+
				"            set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
				"                    prod(num, "+
				"                        num → "+
				"                        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
				"                    A))). "+
				"    λj:num. "+
				"        ψ(l ^ j, s(j)))",
			By(
				positive,
				RootsOfUnityCechTower.Read(x).At(l),
				curve_tate_module.GeometricKummerTower.Read(x).At(l),
				killed,
				isomorphisms,
				squares,
				adic_integers.AdicLimitLevelwiseIsomorphism.At(
					a.TermAs[Fun[Nat, ModuleOps[Int, firstClass]]]("«cechLevel»(l)"),
					a.TermAs[Fun[Nat, ModuleOps[Int, kummerClass]]]("«kummerLevel»"),
					a.TermAs[Fun2[Nat, firstClass, firstClass]]("«cechStep»(l)"),
					a.TermAs[Fun2[Nat, kummerClass, kummerClass]]("«bond»"),
					a.TermAs[Fun2[Nat, firstClass, kummerClass]]("λj:num. ψ(l ^ j)"),
					l)))
		limitParts := a.Conjuncts(
			a.Unfolded(limit, module_homomorphism.ModuleIsomorphismDef),
			"ψ level by level is linear on the limits",
			"one-to-one",
			"onto the limit of the Kummer classes")
		tate := a.Conjuncts(
			GroupPremises(positive, curve_tate_module.KummerTateModule.Read(x).At(l)),
			"projection identifies the limit of the Kummer classes with the Tate module",
			"and carries the Frobenius on the Kummer classes to the Frobenius on the Tate module")
		levelwise := a.TermAs[Fun[Fun[Nat, firstClass], Fun[Nat, kummerClass]]](
			"λs:(num → " +
				"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
				"                prod(num, " +
				"                    num → " +
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
				"                A))). " +
				"λj:num. " +
				"    ψ(l ^ j, s(j))")
		Ψ, ΨDef := a.LetAs[Fun[Fun[Nat, firstClass], Fun[Nat, pairClassClass]]](
			"Ψ",
			"«project» ∘ "+
				"(λs:(num → "+
				"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
				"                prod(num, "+
				"                    num → "+
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
				"                A))). "+
				"λj:num. "+
				"    ψ(l ^ j, s(j)))")
		zl := a.TermAs[RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
		adicFirst := a.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, firstClass]]]("«adicFirst»(l)")
		tateModule := a.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, pairClassClass]]](
			"tate_module(«geometricPicZero», l)")
		isomorphism := a.Have(
			"so Ψ, ψ level by level and then the projection, is an isomorphism onto the Tate module",
			"module_isomorphism(adic_integer_ring(l), «adicFirst»(l), tate_module(«geometricPicZero», l), Ψ)",
			By(
				ΨDef,
				limit,
				tate[0],
				module_homomorphism.IsomorphismCompose.At(
					zl,
					adicFirst,
					a.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, kummerClass]]]("«kummerLimit»"),
					tateModule,
					levelwise,
					a.TermAs[Fun[Fun[Nat, kummerClass], Fun[Nat, pairClassClass]]]("«project»"))))
		frobenius := a.Have(
			"the Frobenius keeps the limit, and Ψ carries it to the Frobenius on the Tate module",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀s:(num → " +
					"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
					"                prod(num, " +
					"                    num → " +
					"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
					"                A))).",
				Hypotheses: []string{
					"«frobeniusExtends»(p)",
					"s ∈ «adicFirst»(l).carrier",
				},
				Conclusion: "«transportOnAdicFirst»(p, l, s) ∈ «adicFirst»(l).carrier ∧ " +
					"Ψ(«transportOnAdicFirst»(p, l, s)) = «frobeniusOnTate»(Ψ(s))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[A]]("p")
				s := b.FixAs[Fun[Nat, firstClass]]("s")
				given := b.Conjuncts(
					b.Assume(),
					"p is an automorphism of the separable closure",
					"p is the Frobenius on the geometric field",
					"s is a compatible sequence of classes")
				chart := b.Simplified(
					GroupPremises(given[0], given[1], curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
				cechLevel := b.TermAs[Fun[Nat, ModuleOps[Int, firstClass]]]("«cechLevel»(l)")
				cechStep := b.TermAs[Fun2[Nat, firstClass, firstClass]]("«cechStep»(l)")
				coordinates := b.Conjuncts(
					b.Have(
						"the coordinates of s are classes of their levels, each the image of the next",
						"(∀j:num. s(j) ∈ «cechLevel»(l, j).carrier) ∧ (∀j:num. s(j) = «cechStep»(l, j, s(j + 1)))",
						By(
							given[2],
							adic_integers.AdicLimitModuleDef.At(cechLevel, cechStep),
							derived_limit.InverseLimitMembership.At(cechLevel, cechStep, s))),
					"each coordinate of s is a class of its level",
					"each is the image of the next")
				transported := b.Have(
					"level by level p keeps the classes, and ψ carries it to the Frobenius on the Kummer classes",
					"∀j:num. "+
						"    «transportOnAdicFirst»(p, l, s, j) ∈ «cechLevel»(l, j).carrier ∧ "+
						"    ψ(l ^ j, «transportOnAdicFirst»(p, l, s, j)) = «frobeniusOnKummer»(ψ(l ^ j, s(j)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						n := c.TermAs[Nat]("l ^ j")
						coordinate := c.TermAs[firstClass]("s(j)")
						identification := c.Conjuncts(
							GroupPremises(powers.At(j), levels[0].At(n)),
							"ψ(l^j) is an isomorphism onto the Kummer classes",
							"ψ(l^j) carries each transport to the Frobenius on the Kummer classes")
						c.Show(
							"p carries s(j) to a class of its level, which ψ(l^j) carries to the Frobenius image",
							By(
								given[0],
								given[1],
								chart,
								powers.At(j),
								coordinates[0].At(j),
								RootsOfUnityTransportInclusion.Read(x).At(n, p, coordinate),
								identification[1].At(p, coordinate)))
					}))
				compatible := b.Have(
					"and the images are compatible, since p commutes with the l-th power maps",
					"∀j:num. "+
						"    «transportOnAdicFirst»(p, l, s, j) = «cechStep»(l, j, «transportOnAdicFirst»(p, l, s, j + 1))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						next := c.TermAs[Nat]("j + 1")
						c.Show(
							"the level above l^j is l · l^j, and p commutes with the l-th power from it",
							By(
								nat_arith.NatPow,
								nat_arith.Add1,
								chart,
								coordinates[0].At(next),
								coordinates[1].At(j),
								RootsOfUnityTransportPower.Read(x).At(
									c.TermAs[Nat]("l ^ j"), l, p, c.TermAs[firstClass]("s(j + 1)"))))
					}))
				inLimit := b.Have(
					"so the Frobenius image of s lies in the limit",
					"«transportOnAdicFirst»(p, l, s) ∈ «adicFirst»(l).carrier",
					By(
						transported,
						compatible,
						adic_integers.AdicLimitModuleDef.At(cechLevel, cechStep),
						derived_limit.InverseLimitMembership.At(
							cechLevel,
							cechStep,
							b.TermAs[Fun[Nat, firstClass]]("«transportOnAdicFirst»(p, l, s)"))))
				coordinatewise := b.Have(
					"coordinate by coordinate, ψ of the Frobenius image is the Frobenius on the Kummer classes",
					"(λj:num. ψ(l ^ j, «transportOnAdicFirst»(p, l, s, j))) = "+
						"tate_module_map(«frobeniusOnKummer», λj:num. ψ(l ^ j, s(j)))",
					Funext(),
					By(transported, tate_module.TateModuleMapDef))
				b.Show(
					"ψ carries s into the limit of the Kummer classes, where the "+
						"projection carries the Frobenius to the Frobenius: so does Ψ",
					By(
						inLimit,
						ΨDef,
						functions.ComposeApply,
						coordinatewise,
						given[2],
						module_homomorphism.HomIn.Read(limitParts[0]).AsFact().At(s),
						tate[1].At(b.TermAs[Fun[Nat, kummerClass]]("λj:num. ψ(l ^ j, s(j))"))))
			}))
		rank := a.Conjuncts(
			GroupPremises(prime, coprime, curve_tate_module.GeometricPicZeroTateRank.Read(x).At(l)),
			"the l-torsion of the classes of degree zero is finite",
			"and the Tate module has a basis of 2g members")
		e, tateBasis := a.UnpackAs[Fun[Nat, Fun[Nat, pairClassClass]]](rank[1], "e")
		inverse := a.TermAs[Fun[Fun[Nat, pairClassClass], Fun[Nat, firstClass]]](
			"inverse_on(«adicFirst»(l).carrier, Ψ)")
		a.Do(SplitConj(Case(
			"Ψ is the isomorphism, and it carries the Frobenius to the Frobenius",
			Derive(func(b *Argument) {
				b.Take(Ψ)
				b.Show(
					"Ψ is an isomorphism onto the Tate module that commutes with the Frobenius",
					By(isomorphism, frobenius))
			})), Case(
			"carried back by the inverse of Ψ, the basis of the Tate module is a basis of the limit",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Fun[Nat, firstClass]]]("inverse_on(«adicFirst»(l).carrier, Ψ) ∘ e"))
				b.Show(
					"an isomorphism carries a basis to a basis",
					By(
						tateBasis,
						isomorphism,
						module_homomorphism.IsomorphismInverse.At(zl, adicFirst, tateModule, Ψ),
						linear_independence.IndexedBasisTransport.At(
							zl, tateModule, adicFirst, inverse, b.TermAs[Nat]("2 * «genus»"), e)))
			}))))
	}),
	Reading: "The coefficients are the roots of unity, so this is cohomology with " +
		"coefficients in the ℓ-adic integers twisted once, and the Frobenius is the " +
		"arithmetic one acting by transport of structure. The cohomology of each level is " +
		"Čech cohomology; the limit is the module of compatible sequences of classes. The " +
		"first conjunct needs only ℓ ≥ 1 prime to the characteristic; the rank needs ℓ prime.",
})}
