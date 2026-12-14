// kummer_tower.go — the tower of Kummer sheaves of the powers of a prime: the step from each level to
// the one below is a map of sheaves, and their cohomology modules form a tower in every degree.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerTower — on a pointed site, let 0 → μ(r) → U →[pow(r)] U → 0 be
// short exact for every r, linked by step : μ(r+1) → μ(r) with
// incl(r) ∘ step = ℓ · incl(r+1). Then step is a map of sheaves, and in
// every degree the cohomology modules of the μ(r) over W, with the maps step
// induces, form a tower. Step is linear on the sections over each object, its
// composite with the one-to-one linear incl(r) being linear, and it commutes
// with restriction for the same reason; a map of sheaves induces a cochain map
// of the Godement complexes and so a homomorphism of cohomology.
var KummerTower = kummerTowerThm{family.Add(registry.ProofEntry{
	Name: "KummerTower",
	Key:  "prop_be293088812db20b",
	Build: family.Sections(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:(A → module_ops(int, D)). " +
			"∀resU:(M → D → D). " +
			"∀μ:(num → A → module_ops(int, D)). " +
			"∀resμ:(num → M → D → D). " +
			"∀incl:(num → A → D → D). " +
			"∀pow:(num → A → D → D). " +
			"∀step:(A → D → D). " +
			"∀W:A. " +
			"∀l:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"∀r:num. site_short_exact(int_ring, C, J, μ(r), resμ(r), U, resU, U, resU, incl(r), pow(r))",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ μ(r + 1, V).carrier ⇒ " +
				"    step(V, s) ∈ μ(r, V).carrier ∧ " +
				"    incl(r, V, step(V, s)) = U(V).smul(int_of_num(l), incl(r + 1, V, s))",
			"W ∈ C.objects",
		},
		Conclusion: "(∀r:num. site_sheaf_map(int_ring, C, μ(r + 1), resμ(r + 1), μ(r), resμ(r), step)) ∧ " +
			"(∀k:num. tower(int_ring, λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k)))",
		Abbrev: Abbrev{
			// The map step induces in degree k from level j + 1 to level j.
			{Name: "stepMap", Text: "λk:num. λj:num. " +
				"    cohomology_map(«godement»(μ(j), resμ(j), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step), " +
				"        k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A map whose composite with a one-to-one linear map is linear is itself linear.
		throughInjection := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀M:module_ops(A, B). " +
				"∀N:module_ops(A, C). " +
				"∀L:module_ops(A, D). " +
				"∀g:(B → C). " +
				"∀j:(C → D). " +
				"∀h:(B → D).",
			Hypotheses: []string{
				"module_homomorphism(R, N, L, j)",
				"injective_on(N.carrier, j)",
				"module_homomorphism(R, M, L, h)",
				"∀u:B. u ∈ M.carrier ⇒ g(u) ∈ N.carrier ∧ j(g(u)) = h(u)",
			},
			Conclusion: "module_homomorphism(R, M, N, g)",
		}, func(
			b *Argument,
			R *Expr[module_record.RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			L *Expr[ModuleOps[A, D]],
			g *Arrow[B, C],
			j *Arrow[C, D],
			h *Arrow[B, D],
			linearJ, oneToOne, linearH, factors Fact,
		) {
			modM := b.Have(
				"M is a module",
				"module_on(R, M)",
				By(module_homomorphism.HomSource.Read(linearH)))
			modN := b.Have(
				"N is a module",
				"module_on(R, N)",
				By(module_homomorphism.HomSource.Read(linearJ)))
			additiveN := module.AddGroupOn.Read(modN)
			additive := b.Have(
				"g is additive, j of either side being h of the sum",
				"∀u v:B. u ∈ M.carrier ∧ v ∈ M.carrier ⇒ g(M.add(u, v)) = N.add(g(u), g(v))",
				Derive(func(c *Argument) {
					u := c.FixAs[B]("u")
					v := c.FixAs[B]("v")
					given := c.Conjuncts(
						c.Assume(),
						"u lies in M",
						"v lies in M")
					sum := c.TermAs[B]("M.add(u, v)")
					inM := c.Have(
						"u + v lies in M",
						"M.add(u, v) ∈ M.carrier",
						By(
							given[0],
							given[1],
							group.MulIn.Read(module.AddGroupOn.Read(modM)).AsFact().At(u, v),
							module_record.ModuleAdditiveGroupFields.At(M)))
					gu, gv := c.TermAs[C]("g(u)"), c.TermAs[C]("g(v)")
					parts := c.Conjuncts(
						GroupPremises(given[0], factors.At(u)),
						"g(u) lies in N",
						"j(g(u)) is h(u)")
					partsV := c.Conjuncts(
						GroupPremises(given[1], factors.At(v)),
						"g(v) lies in N",
						"j(g(v)) is h(v)")
					partsSum := c.Conjuncts(
						GroupPremises(inM, factors.At(sum)),
						"g(u + v) lies in N",
						"j(g(u + v)) is h(u + v)")
					inN := c.Have(
						"g(u) + g(v) lies in N",
						"N.add(g(u), g(v)) ∈ N.carrier",
						By(
							parts[0],
							partsV[0],
							group.MulIn.Read(additiveN).AsFact().At(gu, gv),
							module_record.ModuleAdditiveGroupFields.At(N)))
					c.Show(
						"j is one-to-one and agrees on the two sides",
						By(
							given[0],
							given[1],
							parts[0],
							partsV[0],
							partsSum[0],
							inN,
							partsSum[1],
							parts[1],
							partsV[1],
							module_homomorphism.HomAdd.Read(linearH).AsFact().At(u, v),
							module_homomorphism.HomAdd.Read(linearJ).AsFact().At(gu, gv),
							oneToOne,
							At(functions.InjectiveOnDef, c.Term("N.carrier"), j)))
				}))
			scalar := b.Have(
				"g commutes with scalars, j of either side being h of the multiple",
				"∀c:A. ∀u:B. c ∈ R.carrier ∧ u ∈ M.carrier ⇒ g(M.smul(c, u)) = N.smul(c, g(u))",
				Derive(func(d *Argument) {
					c := d.FixAs[A]("c")
					u := d.FixAs[B]("u")
					given := d.Conjuncts(
						d.Assume(),
						"c is a scalar",
						"u lies in M")
					multiple := d.TermAs[B]("M.smul(c, u)")
					inM := d.Have(
						"c · u lies in M",
						"M.smul(c, u) ∈ M.carrier",
						By(given[0], given[1], module.SmulIn.Read(modM).AsFact().At(c, u)))
					parts := d.Conjuncts(
						GroupPremises(given[1], factors.At(u)),
						"g(u) lies in N",
						"j(g(u)) is h(u)")
					partsMultiple := d.Conjuncts(
						GroupPremises(inM, factors.At(multiple)),
						"g(c · u) lies in N",
						"j(g(c · u)) is h(c · u)")
					gu := d.TermAs[C]("g(u)")
					inN := d.Have(
						"c · g(u) lies in N",
						"N.smul(c, g(u)) ∈ N.carrier",
						By(given[0], parts[0], module.SmulIn.Read(modN).AsFact().At(c, gu)))
					d.Show(
						"j is one-to-one and agrees on the two sides",
						By(
							given[1],
							parts[0],
							partsMultiple[0],
							inN,
							partsMultiple[1],
							parts[1],
							module_homomorphism.HomSmul.Read(linearH).AsFact().At(c, u),
							module_homomorphism.HomSmul.Read(linearJ).AsFact().At(c, gu),
							given[0],
							oneToOne,
							At(functions.InjectiveOnDef, d.Term("N.carrier"), j)))
				}))
			b.Show(
				"so g is linear",
				By(modM, modN, factors, additive, scalar, module_homomorphism.ModuleHomomorphismDef.At(R, M, N, g)))
		})

		return ctx.Theorem(headline, func(
			b *Argument,
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			U *Arrow[A, ModuleOps[Int, D]],
			resU *Arrow2[M, D, D],
			μ *Arrow2[Nat, A, ModuleOps[Int, D]],
			resμ *Expr[Fun3[Nat, M, D, D]],
			incl *Expr[Fun3[Nat, A, D, D]],
			pow *Expr[Fun3[Nat, A, D, D]],
			step *Arrow2[A, D, D],
			W *Expr[A],
			l *Expr[Nat],
			coverage, points, exact, divides, base Fact,
		) {
			category := b.Have(
				"C is a category",
				"category(C)",
				By(coverage, site.CoverageCategory.At(C, J)))
			presheaves := b.Have(
				"every level and U are presheaves of modules",
				"(∀r:num. module_site_presheaf(int_ring, C, μ(r), resμ(r))) ∧ "+
					"module_site_presheaf(int_ring, C, U, resU)",
				By(exact, site.ShortExactSubSheaf, site.ShortExactSheaf, site.ModuleSheafPresheaf))
			sheafMaps := b.Have(
				"step is a map of sheaves from each level to the one below",
				"∀r:num. site_sheaf_map(int_ring, C, μ(r + 1), resμ(r + 1), μ(r), resμ(r), step)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("r")
					inclusions := c.Conjuncts(
						c.Have(
							"incl(r) and incl(r + 1) are maps of sheaves into U",
							"site_sheaf_map(int_ring, C, μ(r), resμ(r), U, resU, incl(r)) ∧ "+
								"site_sheaf_map(int_ring, C, μ(r + 1), resμ(r + 1), U, resU, incl(r + 1))",
							By(exact, site.ShortExactInclusion)),
						"incl(r) is a map of sheaves",
						"and so is incl(r + 1)")
					scaled := c.Have(
						"so is ℓ times incl(r + 1)",
						"site_sheaf_map(int_ring, "+
							"    C, "+
							"    μ(r + 1), "+
							"    resμ(r + 1), "+
							"    U, "+
							"    resU, "+
							"    λV:A. λs:D. U(V).smul(int_of_num(l), incl(r + 1, V, s)))",
						By(
							category,
							inclusions[1],
							presheaves,
							int_ring.IntegerRingCarrierUniversal,
							site.ScalingSheafMap,
							site.SiteSheafMapCompose))
					levels := c.Have(
						"over every object step is linear and incl(r) one-to-one",
						Statement{
							Binders: "∀V:A.",
							Hypotheses: []string{
								"V ∈ C.objects",
							},
							Conclusion: "module_homomorphism(int_ring, μ(r + 1, V), μ(r, V), step(V)) ∧ " +
								"injective_on(μ(r, V).carrier, incl(r, V))",
						},
						Derive(func(d *Argument) {
							V := d.FixAs[A]("V")
							object := d.Assume()
							oneToOne := d.Have(
								"incl(r) is one-to-one over V",
								"injective_on(μ(r, V).carrier, incl(r, V))",
								By(object, exact, site.ShortExactAtObjects))
							factors := d.Have(
								"step lands in μ(r) and incl(r) ∘ step is ℓ times incl(r + 1)",
								Statement{
									Binders: "∀u:D.",
									Hypotheses: []string{
										"u ∈ μ(r + 1, V).carrier",
									},
									Conclusion: "step(V, u) ∈ μ(r, V).carrier ∧ " +
										"incl(r, V, step(V, u)) = U(V).smul(int_of_num(l), incl(r + 1, V, u))",
								},
								By(object, divides))
							linearIncl := site.SheafMapLinear.Read(inclusions[0]).AsFact().At(V)
							d.Show(
								"step is linear through the one-to-one incl(r)",
								By(
									object,
									oneToOne,
									factors,
									site.SheafMapLinear.Read(scaled).AsFact().At(V),
									linearIncl,
									At(
										throughInjection,
										d.Term("int_ring"),
										d.Term("μ(r + 1, V)"),
										d.Term("μ(r, V)"),
										d.Term("U(V)"),
										d.Term("step(V)"),
										d.Term("incl(r, V)"),
										d.Term("λs:D. U(V).smul(int_of_num(l), incl(r + 1, V, s))"))))
						}))
					c.Show(
						"a map whose composite with a one-to-one map of sheaves is a map of sheaves is one",
						By(
							category,
							presheaves,
							inclusions[0],
							scaled,
							levels,
							divides,
							At(
								site.SiteSheafMapThroughInjection,
								c.Term("int_ring"),
								C,
								c.Term("μ(r + 1)"),
								c.Term("resμ(r + 1)"),
								c.Term("μ(r)"),
								c.Term("resμ(r)"),
								U,
								resU,
								step,
								c.Term("incl(r)"),
								c.Term("λV:A. λs:D. U(V).smul(int_of_num(l), incl(r + 1, V, s))"))))
				}))
			towers := b.Have(
				"in every degree the cohomology modules form a tower under step",
				"∀k:num. tower(int_ring, λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k))",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					complexes := c.Have(
						"the Godement sections of every level over W form a cochain complex",
						"∀j:num. cochain_complex(int_ring, «godement»(μ(j), resμ(j), W))",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"each level is a presheaf of modules",
								By(coverage, points, presheaves, base, godement_complex.GodementComplexes))
						}))
					levels := c.Have(
						"each level is a module",
						"∀j:num. module_on(int_ring, «cohom»(μ(j), resμ(j), W, k))",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"the cohomology of a presheaf of modules is a module",
								By(coverage, points, presheaves, base, sheaf_cohomology.SheafCohomologyModuleOn))
						}))
					maps := c.Have(
						"each map step induces is a homomorphism",
						"∀j:num. "+
							"    module_homomorphism(int_ring, "+
							"        «cohom»(μ(j + 1), resμ(j + 1), W, k), "+
							"        «cohom»(μ(j), resμ(j), W, k), "+
							"        «stepMap»(k, j))",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							next := d.TermAs[Nat]("j + 1")
							cochainMap := d.Have(
								"step induces a cochain map of the Godement complexes",
								"cochain_map(int_ring, "+
									"    «godement»(μ(j + 1), resμ(j + 1), W), "+
									"    «godement»(μ(j), resμ(j), W), "+
									"    λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step))",
								By(
									coverage,
									points,
									presheaves,
									sheafMaps.At(j),
									base,
									At(
										godement_coefficients.GodementCoefficientMap,
										d.Term("int_ring"),
										C,
										J,
										X,
										P,
										a,
										d.Term("μ(j + 1)"),
										d.Term("resμ(j + 1)"),
										d.Term("μ(j)"),
										d.Term("resμ(j)"),
										step,
										W)))
							d.Show(
								"a cochain map induces homomorphisms on cohomology",
								By(
									complexes.At(next),
									complexes.At(j),
									cochainMap,
									At(
										cochain_complex.CohomologyMapHom,
										d.Term("int_ring"),
										d.Term("«godement»(μ(j + 1), resμ(j + 1), W)"),
										d.Term("«godement»(μ(j), resμ(j), W)"),
										d.Term("λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step)"),
										k),
									sheaf_cohomology.SheafCohomologyDef))
						}))
					c.Show(
						"the levels and the maps form a tower",
						By(levels, maps, derived_limit.TowerDef))
				}))
			b.Show(
				"both",
				By(sheafMaps, towers))
		})
	}),
})}

// KummerStepSquares — the Kummer sequences of two neighbouring levels, linked
// by step on the kernels and by ℓ on U, commute on Godement cochains over W:
// the inclusions turn step into ℓ, and the powers pow(j + 1) and pow(j) ∘ ℓ
// agree. Each side is the cochain map of one composite map of sheaves
// (GodementCoefficientComposition), and the two composites agree on every
// section, incl(j) ∘ step being ℓ · incl(j + 1) and ℓ^j · ℓ being ℓ^(j + 1), so
// they induce one map of cochains (godement_coefficients.GodementMapCongruence).
var KummerStepSquares = kummerStepSquaresThm{family.Add(registry.ProofEntry{
	Name: "KummerStepSquares",
	Key:  "prop_8c2309f13ffbd151",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:(A → module_ops(int, D)). " +
			"∀resU:(M → D → D). " +
			"∀μ:(num → A → module_ops(int, D)). " +
			"∀resμ:(num → M → D → D). " +
			"∀incl:(num → A → D → D). " +
			"∀pow:(num → A → D → D). " +
			"∀step:(A → D → D). " +
			"∀W:A. " +
			"∀l j m:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"∀r:num. site_short_exact(int_ring, C, J, μ(r), resμ(r), U, resU, U, resU, incl(r), pow(r))",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(r, V, s) = U(V).smul(int_of_num(l ^ r), s)",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ μ(r + 1, V).carrier ⇒ " +
				"    step(V, s) ∈ μ(r, V).carrier ∧ " +
				"    incl(r, V, step(V, s)) = U(V).smul(int_of_num(l), incl(r + 1, V, s))",
			"W ∈ C.objects",
		},
		Conclusion: "(∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    x ∈ «godement»(μ(j + 1), resμ(j + 1), W).terms(m) ⇒ " +
			"    «onU»(«scale», «onU»(incl(j + 1), x)) = " +
			"    «onU»(incl(j), godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x))) ∧ " +
			"(∀y:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    y ∈ «godement»(U, resU, W).terms(m) ⇒ " +
			"    «onU»(pow(j), «onU»(«scale», y)) = «onU»(pow(j + 1), y))",
		Abbrev: Abbrev{
			// The cochain map over W into the Godement complex of U that a map of sheaves φ induces,
			// and multiplication by ℓ on U.
			{Name: "onU", Text: "λφ:(A → D → D). godement_complex_map(int_ring, C, X, P, a, U, resU, W, φ)"},
			{Name: "scale", Text: "λV:A. λs:D. U(V).smul(int_of_num(l), s)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Arrow[A, ModuleOps[Int, D]],
		resU *Arrow2[M, D, D],
		μ *Arrow2[Nat, A, ModuleOps[Int, D]],
		resμ *Expr[Fun3[Nat, M, D, D]],
		incl *Expr[Fun3[Nat, A, D, D]],
		pow *Expr[Fun3[Nat, A, D, D]],
		step *Arrow2[A, D, D],
		W *Expr[A],
		l, j, m *Expr[Nat],
		coverage, points, exact, powers, divides, base Fact,
	) {
		category := b.Have(
			"C is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		presheaves := b.Have(
			"every level and U are presheaves of modules",
			"(∀r:num. module_site_presheaf(int_ring, C, μ(r), resμ(r))) ∧ "+
				"module_site_presheaf(int_ring, C, U, resU)",
			By(exact, site.ShortExactSubSheaf, site.ShortExactSheaf, site.ModuleSheafPresheaf))
		maps := b.Have(
			"the inclusions and the powers of levels j and j + 1, ℓ on U, and step are maps of sheaves",
			"site_sheaf_map(int_ring, C, μ(j), resμ(j), U, resU, incl(j)) ∧ "+
				"site_sheaf_map(int_ring, C, μ(j + 1), resμ(j + 1), U, resU, incl(j + 1)) ∧ "+
				"site_sheaf_map(int_ring, C, U, resU, U, resU, pow(j)) ∧ "+
				"site_sheaf_map(int_ring, C, U, resU, U, resU, pow(j + 1)) ∧ "+
				"site_sheaf_map(int_ring, C, U, resU, U, resU, «scale») ∧ "+
				"site_sheaf_map(int_ring, C, μ(j + 1), resμ(j + 1), μ(j), resμ(j), step)",
			By(
				exact,
				site.ShortExactInclusion,
				site.ShortExactProjection,
				presheaves,
				int_ring.IntegerRingCarrierUniversal,
				site.ScalingSheafMap,
				coverage,
				points,
				divides,
				base,
				At(KummerTower, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l)))
		composites := b.Have(
			"so are the composites the two sides of each square read as one map",
			"site_sheaf_map(int_ring, "+
				"    C, "+
				"    μ(j + 1), "+
				"    resμ(j + 1), "+
				"    U, "+
				"    resU, "+
				"    λV:A. λs:D. incl(j, V, step(V, s))) ∧ "+
				"site_sheaf_map(int_ring, "+
				"    C, "+
				"    μ(j + 1), "+
				"    resμ(j + 1), "+
				"    U, "+
				"    resU, "+
				"    λV:A. λs:D. «scale»(V, incl(j + 1, V, s))) ∧ "+
				"site_sheaf_map(int_ring, C, U, resU, U, resU, λV:A. λs:D. pow(j, V, «scale»(V, s)))",
			By(category, maps, site.SiteSheafMapCompose))
		inclusionsAgree := b.Have(
			"incl(j) ∘ step is ℓ · incl(j + 1) on every section",
			Statement{
				Binders: "∀V:A. ∀s:D.",
				Hypotheses: []string{
					"V ∈ C.objects",
					"s ∈ μ(j + 1, V).carrier",
				},
				Conclusion: "incl(j, V, step(V, s)) = «scale»(V, incl(j + 1, V, s))",
			},
			By(divides))
		powersAgree := b.Have(
			"pow(j) ∘ ℓ is pow(j + 1) on every section, ℓ^j · ℓ being ℓ^(j + 1)",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(j, V, «scale»(V, s)) = pow(j + 1, V, s)",
			Derive(func(c *Argument) {
				c.FixAs[A]("V")
				s := c.FixAs[D]("s")
				given := c.Conjuncts(
					c.Assume(),
					"V is an object",
					"s is a section of U over V")
				mod := c.Have(
					"the sections of U over V form a module",
					"module_on(int_ring, U(V))",
					By(given[0], presheaves, site.ModulePresheafModule))
				ell := c.TermAs[Int]("int_of_num(l)")
				lj := c.TermAs[Int]("int_of_num(l ^ j)")
				scaled := c.Have(
					"ℓ · s is a section of U over V",
					"U(V).smul(int_of_num(l), s) ∈ U(V).carrier",
					By(given[1], int_ring.IntegerRingCarrierUniversal, module.SmulIn.Read(mod).AsFact().At(ell, s)))
				product := c.Have(
					"ℓ^j · ℓ is ℓ^(j + 1) as integers",
					"int_of_num(l ^ j) * int_of_num(l) = int_of_num(l ^ (j + 1))",
					ByArith(
						nat_arith.PowAdd.At(l, j, c.TermAs[Nat]("1")),
						nat_arith.PowOne.At(l),
						int_embed.OfNumMul.At(c.TermAs[Nat]("l ^ j"), l)))
				c.Show(
					"both are ℓ^(j + 1) · s",
					By(
						given[0],
						given[1],
						scaled,
						powers,
						product,
						int_ring.IntegerRingCarrierUniversal,
						module.SmulMul.Read(mod).AsFact().At(lj, ell, s)))
			}))
		b.Do(SplitConj(Case(
			"the inclusions turn step into ℓ",
			Derive(func(c *Argument) {
				x := c.FixAs[sheafCochain]("x")
				cochain := c.Assume()
				c.Show(
					"each side is the cochain map of a composite, and the two composites agree on sections",
					By(
						coverage,
						points,
						presheaves,
						maps,
						composites,
						inclusionsAgree,
						base,
						cochain,
						At(
							godement_coefficients.GodementCoefficientComposition,
							c.Term("int_ring"),
							C,
							X,
							P,
							a,
							c.Term("μ(j + 1)"),
							c.Term("resμ(j + 1)"),
							U,
							resU,
							c.Term("incl(j + 1)"),
							J,
							U,
							resU,
							c.Term("«scale»"),
							W,
							m,
							x),
						At(
							godement_coefficients.GodementCoefficientComposition,
							c.Term("int_ring"),
							C,
							X,
							P,
							a,
							c.Term("μ(j + 1)"),
							c.Term("resμ(j + 1)"),
							c.Term("μ(j)"),
							c.Term("resμ(j)"),
							step,
							J,
							U,
							resU,
							c.Term("incl(j)"),
							W,
							m,
							x),
						At(
							godement_coefficients.GodementMapCongruence,
							c.Term("int_ring"),
							C,
							J,
							X,
							P,
							a,
							c.Term("μ(j + 1)"),
							c.Term("resμ(j + 1)"),
							U,
							resU,
							c.Term("λV:A. λs:D. incl(j, V, step(V, s))"),
							c.Term("λV:A. λs:D. «scale»(V, incl(j + 1, V, s))"),
							W,
							m,
							x)))
			})), Case(
			"the powers agree",
			Derive(func(c *Argument) {
				y := c.FixAs[sheafCochain]("y")
				cochain := c.Assume()
				c.Show(
					"the left side is the cochain map of pow(j) ∘ ℓ, which agrees with pow(j + 1) on sections",
					By(
						coverage,
						points,
						presheaves,
						maps,
						composites,
						powersAgree,
						base,
						cochain,
						At(
							godement_coefficients.GodementCoefficientComposition,
							c.Term("int_ring"),
							C,
							X,
							P,
							a,
							U,
							resU,
							U,
							resU,
							c.Term("«scale»"),
							J,
							U,
							resU,
							c.Term("pow(j)"),
							W,
							m,
							y),
						At(
							godement_coefficients.GodementMapCongruence,
							c.Term("int_ring"),
							C,
							J,
							X,
							P,
							a,
							U,
							resU,
							U,
							resU,
							c.Term("λV:A. λs:D. pow(j, V, «scale»(V, s))"),
							c.Term("pow(j + 1)"),
							W,
							m,
							y)))
			}))))
	}),
})}

// KummerLevelsKilled — ℓ^j kills the cohomology of μ(j) over W in every
// degree: it kills every section of μ(j), whose inclusion into U it carries to
// the ℓ^j-th power, which vanishes on the kernel of pow(j); and a scalar that
// kills every section kills the cohomology (SheafCohomologyTorsion).
var KummerLevelsKilled = kummerLevelsKilledThm{family.Add(registry.ProofEntry{
	Name: "KummerLevelsKilled",
	Key:  "prop_e05612dfda01bdfa",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:(A → module_ops(int, D)). " +
			"∀resU:(M → D → D). " +
			"∀μ:(num → A → module_ops(int, D)). " +
			"∀resμ:(num → M → D → D). " +
			"∀incl:(num → A → D → D). " +
			"∀pow:(num → A → D → D). " +
			"∀W:A. " +
			"∀l j n:num. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"∀r:num. site_short_exact(int_ring, C, J, μ(r), resμ(r), U, resU, U, resU, incl(r), pow(r))",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(r, V, s) = U(V).smul(int_of_num(l ^ r), s)",
			"W ∈ C.objects",
			"κ ∈ «cohom»(μ(j), resμ(j), W, n).carrier",
		},
		Conclusion: "«cohom»(μ(j), resμ(j), W, n).smul(int_pow(int_of_num(l), j), κ) = " +
			"«cohom»(μ(j), resμ(j), W, n).zero",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Arrow[A, ModuleOps[Int, D]],
		resU *Arrow2[M, D, D],
		μ *Arrow2[Nat, A, ModuleOps[Int, D]],
		resμ *Expr[Fun3[Nat, M, D, D]],
		incl *Expr[Fun3[Nat, A, D, D]],
		pow *Expr[Fun3[Nat, A, D, D]],
		W *Expr[A],
		l, j, n *Expr[Nat],
		κ *Expr[kummerClass],
		coverage, points, exact, powers, base, class Fact,
	) {
		presheaves := b.Have(
			"μ(j) and U are presheaves of modules",
			"module_site_presheaf(int_ring, C, μ(j), resμ(j)) ∧ module_site_presheaf(int_ring, C, U, resU)",
			By(exact, site.ShortExactSubSheaf, site.ShortExactSheaf, site.ModuleSheafPresheaf))
		power := b.Have(
			"ℓ^j read in the integers",
			"int_pow(int_of_num(l), j) = int_of_num(l ^ j)",
			By(int_pow.OfNumPow.At(l, j)))
		sections := b.Have(
			"ℓ^j kills every section of μ(j)",
			Statement{
				Binders: "∀V:A. ∀s:D.",
				Hypotheses: []string{
					"V ∈ C.objects",
					"s ∈ μ(j, V).carrier",
				},
				Conclusion: "μ(j, V).smul(int_pow(int_of_num(l), j), s) = μ(j, V).zero",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				s := c.FixAs[D]("s")
				given := c.Conjuncts(
					c.Assume(),
					"V is an object",
					"s is a section of μ(j) over V")
				level := c.Have(
					"the sections of μ(j) over V form a module",
					"module_on(int_ring, μ(j, V))",
					By(given[0], presheaves, site.ModulePresheafModule))
				exactness := c.Conjuncts(
					GroupPremises(
						given[0],
						exact.At(j),
						At(
							site.ShortExactAtObjects,
							c.Term("int_ring"),
							C,
							J,
							c.Term("μ(j)"),
							c.Term("resμ(j)"),
							U,
							resU,
							U,
							resU,
							c.Term("incl(j)"),
							c.Term("pow(j)"),
							V)),
					"incl(j) is one-to-one over V",
					"with image the kernel of pow(j)")
				kernel := c.Unfolded(exactness[1], module_homomorphism.ExactAtDef)
				linear := c.Have(
					"incl(j) is linear over V",
					"module_homomorphism(int_ring, μ(j, V), U(V), incl(j, V))",
					By(given[0], exact, site.ShortExactInclusion, site.SheafMapLinear))
				killed := c.Conjuncts(
					c.Unfolded(
						c.Have(
							"incl(j)(s) lies in the kernel of pow(j)",
							"incl(j, V, s) ∈ group_kernel(U(V).zero, U(V).carrier, pow(j, V))",
							kernel.RwRev(),
							By(given[1], set_basic.InImage)),
						group_homomorphism.GroupKernelDef),
					"incl(j)(s) is a section of U",
					"pow(j) kills it")
				scalar := c.TermAs[Int]("int_pow(int_of_num(l), j)")
				inLevel := c.Have(
					"ℓ^j · s and zero are sections of μ(j)",
					"μ(j, V).smul(int_pow(int_of_num(l), j), s) ∈ μ(j, V).carrier ∧ μ(j, V).zero ∈ μ(j, V).carrier",
					By(
						given[1],
						int_ring.IntegerRingCarrierUniversal,
						module.SmulIn.Read(level).AsFact().At(scalar, s),
						group.OneIn.Read(module.AddGroupOn.Read(level)),
						module_record.ModuleAdditiveGroupFields.At(c.TermAs[ModuleOps[Int, D]]("μ(j, V)"))))
				sameImage := c.Have(
					"incl(j) sends ℓ^j · s to pow(j)(incl(j)(s)), which is zero, the image of zero",
					"incl(j, V, μ(j, V).smul(int_pow(int_of_num(l), j), s)) = incl(j, V, μ(j, V).zero)",
					By(
						given[0],
						given[1],
						killed[0],
						killed[1],
						power,
						powers,
						int_ring.IntegerRingCarrierUniversal,
						module_homomorphism.HomSmul.Read(linear).AsFact().At(scalar, s),
						module_homomorphism.HomZero.Read(linear)))
				c.Show(
					"incl(j) is one-to-one over V",
					By(
						inLevel,
						sameImage,
						exactness[0],
						At(functions.InjectiveOnDef, c.Term("μ(j, V).carrier"), c.Term("incl(j, V)"))))
			}))
		b.Show(
			"a scalar that kills every section kills the cohomology",
			By(
				coverage,
				points,
				presheaves,
				int_ring.IntegerRingCarrierUniversal,
				sections,
				base,
				class,
				At(
					sheaf_cohomology.SheafCohomologyTorsion,
					b.Term("int_ring"),
					C,
					J,
					X,
					P,
					a,
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					b.TermAs[Int]("int_pow(int_of_num(l), j)"),
					W,
					n,
					κ)))
	}),
})}
