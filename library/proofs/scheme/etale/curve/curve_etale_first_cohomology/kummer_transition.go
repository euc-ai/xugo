// kummer_transition.go — the l-th power carries the l·n-th roots of unity of
// the étale site of the geometric curve to the n-th roots of unity, and on first
// cohomology it is, through the identification with the Kummer classes, the
// transition of the Kummer classes.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsOfUnityPowerIn — the l-th power of an l·n-th root of unity among the
// functions regular on an object is an n-th root of unity: the integers act on
// the units by powers, and n·(l·u) = (l·n)·u.
var RootsOfUnityPowerIn = rootsOfUnityPowerInThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityPowerIn",
	Key:  "prop_5afd206c84779f30",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n l:num. ∀u:A.",
		Hypotheses: []string{
			"module_on(int_ring, etale_units(F, U))",
			"u ∈ etale_roots_of_unity(F, l * n, U).carrier",
		},
		Conclusion: "monoid_pow(F.mul, F.one, u, l) ∈ etale_roots_of_unity(F, n, U).carrier",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		U *Expr[siteObject],
		n, l *Expr[Nat],
		u *Expr[A],
		units, root Fact,
	) {
		unitsU := a.TermAs[ModuleOps[Int, A]]("etale_units(F, U)")
		ln := a.TermAs[Nat]("l * n")
		a.Show(
			"n times the l-th power of u is l·n times u, which is the one",
			Simp(Fwd(curve_etale_sheaves.RootsOfUnityTorsion), Fwd(module_record.RestrictModuleDef)),
			By(
				units,
				root,
				curve_etale_sheaves.RootsOfUnityTorsion.At(F, ln, U),
				At(module.SmulIn, a.Term("int_ring"), unitsU, a.Term("int_of_num(l)"), u),
				At(module.SmulMul, a.Term("int_ring"), unitsU, a.Term("int_of_num(n)"), a.Term("int_of_num(l)"), u),
				int_real_lift.IntegerRingCarrierUniversal,
				int_embed.OfNumMul.At(n, l),
				nat_arith.MulSym.At(n, l),
				int_embed.EmbedNonneg.At(l),
				int_embed.OfNumRetract.At(l),
				int_embed.EmbedNonneg.At(n),
				int_embed.OfNumRetract.At(n),
				int_embed.EmbedNonneg.At(ln),
				int_embed.OfNumRetract.At(ln)))
	}),
})}

// RootsOfUnityPowerSheafMap — the l-th power is a map of presheaves from the
// l·n-th roots of unity to the n-th roots of unity: it is one of the units to
// themselves (UnitsPowerSheafMap), and carries the l·n-th roots of unity of
// each object into the n-th roots of unity (RootsOfUnityPowerIn).
var RootsOfUnityPowerSheafMap = rootsOfUnityPowerSheafMapThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityPowerSheafMap",
	Key:  "prop_d386a141fd62c1eb",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n l:num.",
		Conclusion: "site_sheaf_map(int_ring, " +
			"    «etaleSite», " +
			"    etale_roots_of_unity(«separableField», l * n), " +
			"    «pullback», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    «powerMap»(l))",
	}, func(a *Argument, x Fact, n, l *Expr[Nat]) {
		ln := a.TermAs[Nat]("l * n")
		sheaves := a.Have(
			"the units and the roots of unity of both levels are presheaves, "+
				"and the l-th power is a map of the units to themselves",
			"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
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
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «powerMap»(l))",
			By(
				curve_etale_sheaves.UnitsSheaf.Read(x),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(ln),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				curve_etale_sheaves.UnitsPowerSheafMap.Read(x).At(l),
				site.ModuleSiteSheafDef))
		parts := a.Conjuncts(
			sheaves,
			"the units are a presheaf",
			"so are the l·n-th roots of unity",
			"and the n-th roots of unity",
			"the l-th power is a map of the units")
		power := a.Conjuncts(
			a.Unfolded(parts[3], site.SiteSheafMapDef),
			"the l-th power is linear on the units of each object",
			"and commutes with restriction")
		linear := a.Have(
			"on each object the l-th power is linear from the l·n-th to the n-th roots of unity",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_homomorphism(int_ring, " +
					"    etale_roots_of_unity(«separableField», l * n, U), " +
					"    etale_roots_of_unity(«separableField», n, U), " +
					"    «powerMap»(l, U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				modules := b.Have(
					"the units and the roots of unity of both levels over U are modules",
					"module_on(int_ring, etale_units(«separableField», U)) ∧ "+
						"module_on(int_ring, etale_roots_of_unity(«separableField», l * n, U)) ∧ "+
						"module_on(int_ring, etale_roots_of_unity(«separableField», n, U))",
					By(object, parts[0], parts[1], parts[2], site.ModuleSitePresheafDef))
				into := b.Have(
					"the l-th power of an l·n-th root of unity over U is an n-th root of unity",
					Statement{
						Binders:    "∀u:A.",
						Hypotheses: []string{"u ∈ etale_roots_of_unity(«separableField», l * n, U).carrier"},
						Conclusion: "«powerMap»(l, U, u) ∈ etale_roots_of_unity(«separableField», n, U).carrier",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[A]("u")
						root := c.Assume()
						c.Show(
							"the power is taken in the separable closure, whose product is that of M",
							By(
								modules,
								root,
								field.RestrictFieldDef,
								RootsOfUnityPowerIn.At(b.TermAs[FieldOps[A]]("«separableField»"), U, n, l, u)))
					}))
				rootsLN := b.TermAs[Set[A]]("{u:A | " +
					"    u ∈ etale_units(«separableField», U).carrier ∧ " +
					"    monoid_pow(«separableField».mul, «separableField».one, u, l * n) = «separableField».one}")
				rootsN := b.TermAs[Set[A]]("{u:A | " +
					"    u ∈ etale_units(«separableField», U).carrier ∧ " +
					"    monoid_pow(«separableField».mul, «separableField».one, u, n) = «separableField».one}")
				definitions := GroupPremises(
					curve_etale_sheaves.EtaleRootsOfUnityDef.At(b.TermAs[FieldOps[A]]("«separableField»"), ln, U),
					curve_etale_sheaves.EtaleRootsOfUnityDef.At(b.TermAs[FieldOps[A]]("«separableField»"), n, U))
				restricted := b.Have(
					"so read as the units n·l and n kill, they are modules among "+
						"the units and the l-th power carries the first into the second",
					"module_on(int_ring, "+
						"    restrict_module(etale_units(«separableField», U), "+
						"        {u:A | "+
						"            u ∈ etale_units(«separableField», U).carrier ∧ "+
						"            monoid_pow(«separableField».mul, «separableField».one, u, l * n) = "+
						"            «separableField».one})) ∧ "+
						"module_on(int_ring, "+
						"    restrict_module(etale_units(«separableField», U), "+
						"        {u:A | "+
						"            u ∈ etale_units(«separableField», U).carrier ∧ "+
						"            monoid_pow(«separableField».mul, «separableField».one, u, n) = "+
						"            «separableField».one})) ∧ "+
						"{u:A | "+
						"    u ∈ etale_units(«separableField», U).carrier ∧ "+
						"    monoid_pow(«separableField».mul, «separableField».one, u, l * n) = «separableField».one} ⊆ "+
						"etale_units(«separableField», U).carrier ∧ "+
						"(∀u:A. "+
						"    u ∈ "+
						"    {v:A | "+
						"        v ∈ etale_units(«separableField», U).carrier ∧ "+
						"        monoid_pow(«separableField».mul, «separableField».one, v, l * n) = "+
						"        «separableField».one} ⇒ "+
						"    «powerMap»(l, U, u) ∈ "+
						"    {v:A | "+
						"        v ∈ etale_units(«separableField», U).carrier ∧ "+
						"        monoid_pow(«separableField».mul, «separableField».one, v, n) = «separableField».one})",
					BySets(modules, into, definitions, module_record.RestrictModuleDef, field.RestrictFieldDef))
				b.Show(
					"the l-th power restricts to the roots of unity",
					By(
						restricted,
						GroupPremises(object, power[0].At(U)),
						definitions,
						At(
							module_homomorphism.HomomorphismRestricts,
							b.Term("int_ring"),
							b.Term("etale_units(«separableField», U)"),
							b.Term("etale_units(«separableField», U)"),
							b.Term("«powerMap»(l, U)"),
							rootsLN,
							rootsN)))
			}))
		natural := a.Have(
			"the l-th power commutes with restriction of the roots of unity, which are units",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"s ∈ etale_roots_of_unity(«separableField», l * n, «etaleSite».target(f)).carrier",
				},
				Conclusion: "«powerMap»(l, «etaleSite».source(f), f.map(s)) = " +
					"f.map(«powerMap»(l, «etaleSite».target(f), s))",
			},
			By(power[1], curve_etale_sheaves.EtaleRootsOfUnityDef, module_record.RestrictModuleDef))
		a.Show(
			"so the l-th power is a map of the presheaves of roots of unity",
			By(
				linear,
				natural,
				At(
					site.SiteSheafMapDef,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("«powerMap»(l)"))))
	}),
})}

// KummerFirstTransition — isomorphisms ψ(m) of the first cohomology of the
// m-th roots of unity with the Kummer classes of level m, for every m prime
// to the characteristic, whose first components are Φ of the induced class of
// units, turn the l-th power from level l·n to level n into the transition of
// the Kummer classes: the l-th power followed by the inclusion is the
// inclusion followed by the l-th power (FirstCohomologyMapCompose), which on
// the units is l times (UnitsFirstPower), so Φ of it is the l-th power in the
// Picard group, the first components of the transition (KummerTransition), and
// first components are one-to-one on the Kummer classes (GeometricKummerPic).
var KummerFirstTransition = kummerFirstTransitionThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstTransition",
	Key:  "prop_eda092700df59d43",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n l:num. " +
			"∀Φ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(set(A), set(A)))). " +
			"∀ψ:(num → " +
			"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(prod(set(A), set(A)), A))). " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"«primeToCharacteristic»(l * n)",
			"module_isomorphism(int_ring, «unitsFirst», group_integer_module(«geometricPic»), Φ)",
			"∀m:num. " +
				"    «primeToCharacteristic»(m) ⇒ " +
				"    module_isomorphism(int_ring, " +
				"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»), " +
				"        group_integer_module(«geometricKummer»(m)), " +
				"        ψ(m)) ∧ " +
				"    (∀δ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
				"                prod(num, " +
				"                    num → " +
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
				"                A)). " +
				"        δ ∈ " +
				"        «firstCohomology»(etale_roots_of_unity(«separableField», m), «geometricBase»).carrier ⇒ " +
				"        image(fst, ψ(m, δ)) = Φ(«inclusionOnFirst»(δ)))",
			"γ ∈ «firstCohomology»(etale_roots_of_unity(«separableField», l * n), «geometricBase»).carrier",
		},
		Conclusion: "ψ(n, " +
			"    site_first_cohomology_map(int_ring, " +
			"        «etaleSite», " +
			"        «etaleCovers», " +
			"        etale_roots_of_unity(«separableField», n), " +
			"        «pullback», " +
			"        «geometricBase», " +
			"        «powerMap»(l), " +
			"        γ)) = " +
			"«geometricKummerTransition»(n, l, ψ(l * n, γ))",
	}, func(
		a *Argument,
		x Fact,
		n, l *Expr[Nat],
		Φ *Arrow[firstClass, pairClassClass],
		ψ *Arrow2[Nat, firstClass, kummerClass],
		γ *Expr[firstClass],
		prime, units, identified, class Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		sub := curveX.Subfield
		curve := curveX.Smooth
		ln := a.TermAs[Nat]("l * n")
		factors := a.Conjuncts(
			GroupPremises(prime, field.PrimeToCharacteristicFactors.Read(curveX.Ambient).At(n, l)),
			"n is prime to the characteristic",
			"and so is l")
		atN := a.Conjuncts(
			GroupPremises(factors[0], identified.At(n)),
			"ψ(n) is an isomorphism",
			"whose first components are Φ of the induced class of units")
		atLN := a.Conjuncts(
			GroupPremises(prime, identified.At(ln)),
			"ψ(l·n) is an isomorphism",
			"whose first components are Φ of the induced class of units")
		sequences := a.Have(
			"the site is a coverage holding the curve, the units and the roots of "+
				"unity are presheaves, the inclusions and the l-th power maps of them",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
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
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u) ∧ "+
				"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u) ∧ "+
				"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «powerMap»(l))",
			By(
				curve_etale_site.CurveEtaleSite.Read(x),
				cech_complex.DecomposableCoverageDef,
				curve_etale_sheaves.UnitsSheaf.Read(x),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(ln),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				site.ModuleSiteSheafDef,
				curve_etale_sheaves.RootsOfUnityInclusionSheafMap.Read(x).At(ln),
				curve_etale_sheaves.RootsOfUnityInclusionSheafMap.Read(x).At(n),
				curve_etale_sheaves.UnitsPowerSheafMap.Read(x).At(l)))
		powers := RootsOfUnityPowerSheafMap.Read(x).At(n, l)
		power := a.TermAs[firstClass]("site_first_cohomology_map(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    «geometricBase», " +
			"    «powerMap»(l), " +
			"    γ)")
		landed := a.Have(
			"the l-th power carries γ to a class of the n-th roots of unity",
			"site_first_cohomology_map(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «geometricBase», "+
				"    «powerMap»(l), "+
				"    γ) ∈ "+
				"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier",
			By(
				sequences,
				powers,
				class,
				At(
					first_cech.FirstCohomologyMapInto,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("«powerMap»(l)"),
					a.Term("«geometricBase»"),
					γ)))
		composites := a.Have(
			"the inclusion after the l-th power and the l-th power after "+
				"the inclusion induce one map, the l-th power into the units",
			"«inclusionOnFirst»(site_first_cohomology_map(int_ring, "+
				"        «etaleSite», "+
				"        «etaleCovers», "+
				"        etale_roots_of_unity(«separableField», n), "+
				"        «pullback», "+
				"        «geometricBase», "+
				"        «powerMap»(l), "+
				"        γ)) = "+
				"«powerOnFirst»(l, «inclusionOnFirst»(γ))",
			By(
				sequences,
				powers,
				class,
				At(
					first_cech.FirstCohomologyMapCompose,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("etale_roots_of_unity(«separableField», n)"),
					a.Term("«pullback»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«powerMap»(l)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
					a.Term("«geometricBase»"),
					γ),
				At(
					first_cech.FirstCohomologyMapCompose,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_roots_of_unity(«separableField», l * n)"),
					a.Term("«pullback»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
					a.Term("«powerMap»(l)"),
					a.Term("«geometricBase»"),
					γ)))
		included := a.Conjuncts(
			GroupPremises(prime, RootsOfUnityFirstInclusion.Read(x).At(ln)),
			"the inclusion at level l·n induces a homomorphism",
			"which is one-to-one",
			"onto the classes the l·n-th power kills")
		unitsClass := a.Have(
			"γ induces a class of units",
			"«inclusionOnFirst»(γ) ∈ «unitsFirst».carrier",
			By(class, module_homomorphism.HomIn.Read(included[0])))
		induced := a.TermAs[firstClass]("«inclusionOnFirst»(γ)")
		phi := a.Conjuncts(
			a.Unfolded(units, module_homomorphism.ModuleIsomorphismDef),
			"Φ is a homomorphism",
			"which is one-to-one",
			"onto the classes of pairs")
		scalar := a.Have(
			"on the classes of units the l-th power is l times",
			"«powerOnFirst»(l, «inclusionOnFirst»(γ)) = "+
				"«unitsFirst».smul(int_of_num(l), «inclusionOnFirst»(γ))",
			By(unitsClass, UnitsFirstPower.Read(x).At(l, induced)))
		linear := a.Have(
			"Φ is linear",
			"Φ(«unitsFirst».smul(int_of_num(l), «inclusionOnFirst»(γ))) = "+
				"group_integer_module(«geometricPic»).smul(int_of_num(l), Φ(«inclusionOnFirst»(γ)))",
			By(
				unitsClass,
				int_real_lift.IntegerRingCarrierUniversal,
				a.Unfolded(phi[0], module_homomorphism.ModuleHomomorphismDef)))
		picPower := a.Have(
			"and an integer acts on a class of pairs by its power",
			"group_integer_module(«geometricPic»).smul(int_of_num(l), Φ(«inclusionOnFirst»(γ))) = "+
				"monoid_pow(«geometricPic».mul, «geometricPic».one, Φ(«inclusionOnFirst»(γ)), l)",
			Simp(Fwd(tate_module.GroupIntegerModuleDef)),
			By(int_embed.EmbedNonneg.At(l), int_embed.OfNumRetract.At(l)))
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(factors[0], comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		geo := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"the geometric function field is a field",
			"over it the geometric curve lies over its line",
			"the overlap lies in the geometric field",
			"the overlap is biaffine")
		ringG := a.Have(
			"the ring of the geometric function field is the geometric ring",
			"field_ring(«geometricFunctionField») = «geometricRing»",
			By(field.RestrictFieldRing.At(
				a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
		transition := a.Conjuncts(
			a.Have(
				"the transition maps level l·n to level n, raising first "+
					"components to the l-th power, which are one-to-one at level n",
				"group_homomorphism(«geometricKummer»(l * n), "+
					"    «geometricKummer»(n), "+
					"    «geometricKummerTransition»(n, l)) ∧ "+
					"(∀C:set(prod(prod(set(A), set(A)), A)). "+
					"    C ∈ «geometricKummer»(l * n).carrier ⇒ "+
					"    image(fst, «geometricKummerTransition»(n, l, C)) = "+
					"    monoid_pow(«geometricPic».mul, «geometricPic».one, image(fst, C), l)) ∧ "+
					"injective_on(«geometricKummer»(n).carrier, image(fst))",
				By(
					positive,
					geo[3],
					geo[4],
					ringG,
					kummer_pair.KummerTransition.Read(geo[1]).At(
						a.TermAs[Set[A]]("«geometricChart0»"),
						a.TermAs[Set[A]]("«geometricChart1»"),
						a.TermAs[Set[A]]("«geometricOverlap»"),
						t,
						n,
						l),
					kummer_pair.GeometricKummerPic.Read(x).At(n),
					group_homomorphism.GroupIsomorphismDef)),
			"the transition is a homomorphism",
			"whose first components are l-th powers",
			"and first components are one-to-one at level n")
		mapN := a.Conjuncts(
			a.Unfolded(atN[0], module_homomorphism.ModuleIsomorphismDef),
			"ψ(n) is a homomorphism",
			"which is one-to-one",
			"onto the Kummer classes of level n")
		mapLN := a.Conjuncts(
			a.Unfolded(atLN[0], module_homomorphism.ModuleIsomorphismDef),
			"ψ(l·n) is a homomorphism",
			"which is one-to-one",
			"onto the Kummer classes of level l·n")
		members := a.Have(
			"ψ(n) of the l-th power of γ and the transition of ψ(l·n, "+
				"γ) are Kummer classes of level n, ψ(l·n, γ) one of level l·n",
			"ψ(n, "+
				"    site_first_cohomology_map(int_ring, "+
				"        «etaleSite», "+
				"        «etaleCovers», "+
				"        etale_roots_of_unity(«separableField», n), "+
				"        «pullback», "+
				"        «geometricBase», "+
				"        «powerMap»(l), "+
				"        γ)) ∈ "+
				"«geometricKummer»(n).carrier ∧ "+
				"ψ(l * n, γ) ∈ «geometricKummer»(l * n).carrier ∧ "+
				"«geometricKummerTransition»(n, l, ψ(l * n, γ)) ∈ «geometricKummer»(n).carrier",
			By(
				landed,
				class,
				module_homomorphism.HomIn.Read(mapN[0]),
				module_homomorphism.HomIn.Read(mapLN[0]),
				tate_module.GroupIntegerModuleDef,
				transition[0],
				group_homomorphism.GroupHomomorphism.At(
					a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(l * n)"),
					a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(n)"),
					a.TermAs[Fun[kummerClass, kummerClass]]("«geometricKummerTransition»(n, l)"))))
		first := a.Have(
			"their first components agree, both the l-th power of Φ of the class of units of γ",
			"image(fst, "+
				"    ψ(n, "+
				"        site_first_cohomology_map(int_ring, "+
				"            «etaleSite», "+
				"            «etaleCovers», "+
				"            etale_roots_of_unity(«separableField», n), "+
				"            «pullback», "+
				"            «geometricBase», "+
				"            «powerMap»(l), "+
				"            γ))) = "+
				"image(fst, «geometricKummerTransition»(n, l, ψ(l * n, γ)))",
			By(
				landed,
				class,
				members,
				composites,
				scalar,
				linear,
				picPower,
				atN[1].At(power),
				atLN[1].At(γ),
				transition[1].At(a.TermAs[kummerClass]("ψ(l * n, γ)"))))
		a.Show(
			"first components are one-to-one on the Kummer classes of level n",
			By(first, members, transition[2], functions.InjectiveOnDef))
	}),
})}
