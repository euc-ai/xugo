// roots_of_unity_sequence.go — the roots of unity of two levels l and l·n of
// the étale site of the geometric curve: an l-th root of unity is an l·n-th
// one, a unit whose l-th power is an n-th root of unity is an l·n-th one, and
// the l-th roots of unity, the l·n-th roots of unity and the n-th roots of
// unity are a short exact sequence of sheaves, the second map the l-th power.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsOfUnityMultipleIn — an l-th root of unity among the functions regular
// on an object is an l·n-th root of unity: the integers act on the units, l·n
// times u is n times l·u, and l·u is the zero of the units.
var RootsOfUnityMultipleIn = rootsOfUnityMultipleInThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityMultipleIn",
	Key:  "prop_20c882aa8d52d4ba",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n l:num. ∀u:A.",
		Hypotheses: []string{
			"module_on(int_ring, etale_units(F, U))",
			"u ∈ etale_roots_of_unity(F, l, U).carrier",
		},
		Conclusion: "u ∈ etale_roots_of_unity(F, l * n, U).carrier",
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
			"l·n times u is n times l·u, and l·u is the zero of the units",
			Simp(Fwd(curve_etale_sheaves.RootsOfUnityTorsion), Fwd(module_record.RestrictModuleDef)),
			By(
				units,
				root,
				curve_etale_sheaves.RootsOfUnityTorsion.At(F, l, U),
				At(module.SmulMul, a.Term("int_ring"), unitsU, a.Term("int_of_num(n)"), a.Term("int_of_num(l)"), u),
				At(module.SmulZero, a.Term("int_ring"), unitsU, a.Term("int_of_num(n)")),
				int_real_lift.IntegerRingCarrierUniversal,
				int_embed.OfNumMul.At(n, l),
				nat_arith.MulSym.At(n, l),
				int_embed.EmbedNonneg.At(l),
				int_embed.OfNumRetract.At(l),
				int_embed.EmbedNonneg.At(ln),
				int_embed.OfNumRetract.At(ln)))
	}),
})}

// RootsOfUnityRootIn — a unit of an object whose l-th power is an n-th root of
// unity is an l·n-th root of unity: l·n times u is n times l·u, and l·u, the
// l-th power, is an n-th root of unity, which n annihilates. With
// RootsOfUnityPowerIn, the l·n-th roots of unity are exactly the units whose
// l-th power is an n-th root of unity.
var RootsOfUnityRootIn = rootsOfUnityRootInThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityRootIn",
	Key:  "prop_7e5b28a9b334e8e6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n l:num. ∀u:A.",
		Hypotheses: []string{
			"module_on(int_ring, etale_units(F, U))",
			"u ∈ etale_units(F, U).carrier",
			"monoid_pow(F.mul, F.one, u, l) ∈ etale_roots_of_unity(F, n, U).carrier",
		},
		Conclusion: "u ∈ etale_roots_of_unity(F, l * n, U).carrier",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		U *Expr[siteObject],
		n, l *Expr[Nat],
		u *Expr[A],
		units, unit, power Fact,
	) {
		unitsU := a.TermAs[ModuleOps[Int, A]]("etale_units(F, U)")
		ln := a.TermAs[Nat]("l * n")
		a.Show(
			"l·n times u is n times its l-th power, which n annihilates",
			Simp(Fwd(curve_etale_sheaves.RootsOfUnityTorsion), Fwd(module_record.RestrictModuleDef)),
			By(
				units,
				unit,
				power,
				curve_etale_sheaves.RootsOfUnityTorsion.At(F, n, U),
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

// RootsOfUnitySequenceExact — for l prime to the characteristic and every n,
// the l-th roots of unity, the l·n-th roots of unity and the n-th roots of
// unity form a short exact sequence of sheaves on the étale site of the
// geometric curve, the first map the inclusion and the second the l-th power:
// over each object an l-th root of unity is an l·n-th one and the l-th power
// kills exactly these, and an n-th root of unity is locally the l-th power of
// a unit (KummerSequenceExact at l), which is then an l·n-th root of unity
// (RootsOfUnityRootIn).
var RootsOfUnitySequenceExact = rootsOfUnitySequenceExactThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnitySequenceExact",
	Key:  "prop_2daeec371f7023b6",
	Reading: "Only l is asked to be prime to the characteristic: it is what makes the l-th " +
		"power locally onto, through the Kummer sequence at l; the kernel and the inclusion hold " +
		"for every l and n. At l = 1 the first sheaf is trivial and the second map the identity.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n l:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(l)",
		},
		Conclusion: "site_short_exact(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», l), " +
			"    «pullback», " +
			"    etale_roots_of_unity(«separableField», l * n), " +
			"    «pullback», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, " +
			"    «powerMap»(l))",
	}, func(a *Argument, x Fact, n, l *Expr[Nat], prime Fact) {
		ln := a.TermAs[Nat]("l * n")
		separable := a.TermAs[FieldOps[A]]("«separableField»")
		presheaves := a.Conjuncts(
			a.Have(
				"the units and the roots of unity of the three levels are presheaves of modules",
				"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
					"module_site_presheaf(int_ring, "+
					"    «etaleSite», "+
					"    etale_roots_of_unity(«separableField», l), "+
					"    «pullback») ∧ "+
					"module_site_presheaf(int_ring, "+
					"    «etaleSite», "+
					"    etale_roots_of_unity(«separableField», l * n), "+
					"    «pullback») ∧ "+
					"module_site_presheaf(int_ring, "+
					"    «etaleSite», "+
					"    etale_roots_of_unity(«separableField», n), "+
					"    «pullback»)",
				By(
					curve_etale_sheaves.UnitsSheaf.Read(x),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(l),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(ln),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
					site.ModuleSiteSheafDef)),
			"the units",
			"the l-th roots of unity",
			"the l·n-th roots of unity",
			"the n-th roots of unity")
		local := a.Have(
			"over each object the l-th roots of unity are a submodule "+
				"of the l·n-th ones, and the l-th power kills exactly them",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_homomorphism(int_ring, " +
					"    etale_roots_of_unity(«separableField», l, U), " +
					"    etale_roots_of_unity(«separableField», l * n, U), " +
					"    λu:A. u) ∧ " +
					"exact_at(etale_roots_of_unity(«separableField», n, U).zero, " +
					"    etale_roots_of_unity(«separableField», l, U).carrier, " +
					"    etale_roots_of_unity(«separableField», l * n, U).carrier, " +
					"    λu:A. u, " +
					"    «powerMap»(l, U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				modules := b.Have(
					"over U the units and the roots of unity of levels l and l·n are modules",
					"module_on(int_ring, etale_units(«separableField», U)) ∧ "+
						"module_on(int_ring, etale_roots_of_unity(«separableField», l, U)) ∧ "+
						"module_on(int_ring, etale_roots_of_unity(«separableField», l * n, U))",
					By(object, presheaves[0], presheaves[1], presheaves[2], site.ModuleSitePresheafDef))
				into := b.Have(
					"every l-th root of unity over U is an l·n-th root of unity",
					Statement{
						Binders:    "∀u:A.",
						Hypotheses: []string{"u ∈ etale_roots_of_unity(«separableField», l, U).carrier"},
						Conclusion: "u ∈ etale_roots_of_unity(«separableField», l * n, U).carrier",
					},
					By(modules, At(RootsOfUnityMultipleIn, separable, U, n, l)))
				b.Show(
					"the inclusion is linear, and the l-th power kills exactly the l-th roots of unity",
					SplitConj(
						Case(
							"the l-th roots of unity are a submodule of the l·n-th ones, with their operations",
							By(
								into,
								modules,
								module_homomorphism.ModuleHomomorphismDef,
								curve_etale_sheaves.EtaleRootsOfUnityDef,
								module_record.RestrictModuleDef)),
						Case(
							"an l·n-th root of unity whose l-th power is one is an l-th root of unity",
							Simp(
								Fwd(module_homomorphism.ExactAtDef),
								Fwd(group_homomorphism.GroupKernelDef),
								Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef),
								Fwd(module_record.RestrictModuleDef)),
							BySets(into))))
			}))
		inclusion := a.Have(
			"so the inclusion is a map of sheaves",
			"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», l), "+
				"    «pullback», "+
				"    etale_roots_of_unity(«separableField», l * n), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u)",
			By(local, site.SiteSheafMapDef))
		coverage := a.Have(
			"the étale site of the curve is a coverage",
			"coverage(«etaleSite», «etaleCovers»)",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		siteCategory := a.Have(
			"its underlying category",
			"category(«etaleSite»)",
			By(coverage, site.CoverageCategory))
		kummer := a.Conjuncts(
			a.Unfolded(
				GroupPremises(prime, curve_etale_sheaves.KummerSequenceExact.Read(x).At(l)),
				site.SiteShortExactDef),
			"the l-th roots of unity are a sheaf",
			"the units are a sheaf",
			"the units are a sheaf",
			"the inclusion is a map of sheaves",
			"the l-th power is a map of sheaves",
			"over each object the inclusion is one-to-one with image the kernel of the l-th power",
			"every unit is locally an l-th power")
		onto := a.Have(
			"every n-th root of unity is locally the l-th power of an l·n-th root of unity",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). ∀s:A.",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"s ∈ etale_roots_of_unity(«separableField», n, U).carrier",
				},
				Conclusion: "∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"    S ∈ «etaleCovers»(U) ∧ " +
					"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"        f ∈ S ⇒ " +
					"        (∃u:A. " +
					"            u ∈ etale_roots_of_unity(«separableField», l * n, «etaleSite».source(f)).carrier ∧ " +
					"            «powerMap»(l, «etaleSite».source(f), u) = f.map(s)))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				b.FixAs[A]("s")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"s is an n-th root of unity of U")
				object, root := given[0], given[1]
				S, cover := b.ObtainAs[Set[siteArrow]](
					"s is a unit of U, so on a covering family S of U it is an l-th power of units",
					"∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
						"    S ∈ «etaleCovers»(U) ∧ "+
						"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"        f ∈ S ⇒ "+
						"        (∃u:A. "+
						"            u ∈ etale_units(«separableField», «etaleSite».source(f)).carrier ∧ "+
						"            «powerMap»(l, «etaleSite».source(f), u) = f.map(s)))",
					By(
						object,
						root,
						kummer[6],
						curve_etale_sheaves.EtaleRootsOfUnityDef,
						module_record.RestrictModuleDef))
				lifts := b.Conjuncts(
					cover,
					"S covers U",
					"over each member s is the l-th power of a unit")
				b.Show(
					"the same family serves: each of those units is an l·n-th root of unity",
					Witness(S),
					SplitConj(
						Case(
							"S covers U",
							By(lifts[0])),
						Case(
							"over each member the unit whose l-th power is s is an l·n-th root of unity",
							Derive(func(c *Argument) {
								f := c.FixAs[siteArrow]("f")
								member := c.Assume()
								source := c.TermAs[siteObject]("«etaleSite».source(f)")
								arrow := c.Have(
									"f is a morphism into U from an object",
									"f ∈ «etaleSite».morphisms ∧ "+
										"«etaleSite».target(f) = U ∧ "+
										"«etaleSite».source(f) ∈ «etaleSite».objects",
									By(
										coverage,
										member,
										lifts[0],
										object,
										At(site.CoverageArrows, c.Term("«etaleSite»"), c.Term("«etaleCovers»"), U, S, f),
										category.MorphismEnds.Read(siteCategory).AsFact().At(f)))
								restricted := c.Have(
									"the restriction of s along f is an n-th root of unity of the source",
									"f.map(s) ∈ etale_roots_of_unity(«separableField», n, «etaleSite».source(f)).carrier",
									By(root, arrow, site.ModulePresheafSets.Read(presheaves[3]), site.SitePresheafDef))
								u, lift := c.ObtainAs[A](
									"an l-th root u of it among the units of the source",
									"∃u:A. "+
										"    u ∈ etale_units(«separableField», «etaleSite».source(f)).carrier ∧ "+
										"    «powerMap»(l, «etaleSite».source(f), u) = f.map(s)",
									By(member, lifts[1]))
								c.Show(
									"u is an l·n-th root of unity, its l-th power being an n-th root of unity",
									Witness(u),
									By(
										lift,
										restricted,
										GroupPremises(arrow, site.ModulePresheafModule.Read(presheaves[0]).AsFact().At(source)),
										field.RestrictFieldDef,
										At(RootsOfUnityRootIn, separable, source, n, l, u)))
							}))))
			}))
		a.Show(
			"the inclusion and the l-th power form a short exact sequence of sheaves",
			By(
				prime,
				onto,
				local,
				inclusion,
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(l),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(ln),
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				curve_etale_first_cohomology.RootsOfUnityPowerSheafMap.Read(x).At(n, l),
				functions.InjectiveOnDef,
				site.SiteShortExactDef))
	}),
})}
