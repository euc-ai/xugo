// kummer_first_levels.go — the first cohomology of each level of the Kummer tower is the ℓ^j-torsion of
// the classes of degree zero, through the inclusion and the identification of H¹(W, U) with Pic, and
// the step maps become the ℓ-th power.

package site_kummer_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// A class of Godement cochains of a sheaf with values in D.
type kummerClass = Set[sheafCochain]

// KummerFirstLevels — in the Kummer tower 0 → μ(j) → U →[ℓ^j] U → 0 over a
// pointed site, with U(W) divisible, H²(W, U) = 0 and Φ : H¹(W, U) ≅ Pic, the
// inclusion followed by Φ is an isomorphism of H¹(W, μ(j)) onto the ℓ^j-torsion
// of the kernel Pic₀ of a degree map Pic → ℤ, and it turns the map step induces
// into the ℓ-th power. The inclusion is one-to-one onto the ℓ^j-torsion of
// H¹(W, U) (KummerTorsionCokernel), which Φ carries onto the ℓ^j-torsion of
// Pic, all of degree zero since ℤ has no torsion. Since incl(j) ∘ step is
// ℓ · incl(j + 1), the inclusion of level j after the step is ℓ times the
// inclusion of level j + 1 (KummerStepSquares, SheafCohomologyScaling), and Φ
// turns ℓ times into the ℓ-th power.
var KummerFirstLevels = kummerFirstLevelsThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstLevels",
	Key:  "prop_a61e0044bca12b0e",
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
			"∀l j:num. " +
			"∀Pic:group_ops(G). " +
			"∀Pic₀:set(G). " +
			"∀deg:(G → int). " +
			"∀Φ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G).",
		Hypotheses: []string{
			"nat_prime(l)",
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"∀r:num. site_short_exact(int_ring, C, J, μ(r), resμ(r), U, resU, U, resU, incl(r), pow(r))",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(r, V, s) = U(V).smul(int_of_num(l ^ r), s)",
			"∀r:num. ∀V:A. ∀s:D. " +
				"    V ∈ C.objects ∧ s ∈ μ(r + 1, V).carrier ⇒ " +
				"    step(V, s) ∈ μ(r, V).carrier ∧ " +
				"    incl(r, V, step(V, s)) = U(V).smul(int_of_num(l), incl(r + 1, V, s))",
			"W ∈ C.objects",
			"∀r:num. ∀s:D. s ∈ U(W).carrier ⇒ (∃t:D. t ∈ U(W).carrier ∧ pow(r, W, t) = s)",
			"«cohom»(U, resU, W, 2).carrier = {«cohom»(U, resU, W, 2).zero}",
			"group_homomorphism(Pic, additive_group(int_ring), deg)",
			"Pic₀ = {x:G | x ∈ Pic.carrier ∧ deg(x) = 0}",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "module_isomorphism(int_ring, " +
			"    «cohom»(μ(j), resμ(j), W, 1), " +
			"    group_integer_module(«torsion»(j)), " +
			"    «levelIso»(j)) ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 1).carrier ⇒ " +
			"    «levelIso»(j, «stepMap»(1, j, κ)) = monoid_pow(Pic.mul, Pic.one, «levelIso»(j + 1, κ), l))",
		Abbrev: Abbrev{
			// The ℓ^r-torsion of the classes of degree zero.
			{Name: "torsion", Text: "λr:num. " +
				"    restrict_group(restrict_group(Pic, Pic₀), group_torsion(restrict_group(Pic, Pic₀), l ^ r))"},
			// The cochain maps incl(r) induces into the Godement complex of U, the map they induce in degree
			// one, and that map followed by Φ.
			{Name: "inclMaps", Text: "λr:num. λm:num. " +
				"    godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r))"},
			{Name: "inclOnFirst", Text: "λr:num. cohomology_map(«godement»(U, resU, W), «inclMaps»(r), 1)"},
			{Name: "levelIso", Text: "λr:num. Φ ∘ «inclOnFirst»(r)"},
			// The map step induces in degree k from level r + 1 to level r.
			{Name: "stepMap", Text: "λk:num. λr:num. " +
				"    cohomology_map(«godement»(μ(r), resμ(r), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(r), resμ(r), W, step), " +
				"        k)"},
			// Multiplication by ℓ on U and the cochain map it induces.
			{Name: "scale", Text: "λV:A. λs:D. U(V).smul(int_of_num(l), s)"},
			{Name: "scaleMaps", Text: "λm:num. " +
				"    godement_complex_map(int_ring, C, X, P, a, U, resU, W, «scale»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// m copies of an integer a add up to m · a.
		multiples := ctx.Lemma(
			"∀a:int. ∀m:num. monoid_pow(int_add, &0, a, m) = &m * a",
			func(arg *Argument, a *Expr[Int]) {
				arg.Induct("m")
				arg.Base(
					"no copies of a add up to zero",
					ByArith(comm_monoid.MonoidPowDef))
				arg.Step(
					"one more copy of a adds a",
					func(b *Argument, ih Fact) {
						b.Show(
							"a + m·a = (m + 1)·a",
							ByArith(ih, comm_monoid.MonoidPowDef))
					})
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
			l, j *Expr[Nat],
			Pic *Expr[GroupOps[G]],
			Pic0 *Expr[Set[G]],
			deg *Arrow[G, Int],
			Φ *Arrow[kummerClass, G],
			prime, coverage, conservative, exact, powers, divides, base, divisible, vanishing Fact,
			degree, kernel, identification Fact,
		) {
			points := b.Have(
				"the family consists of points",
				"«sitePoints»",
				By(conservative, site_points.ConservativePointsArePoints))
			presheaves := b.Have(
				"U and every level are presheaves of modules",
				"module_site_presheaf(int_ring, C, U, resU) ∧ "+
					"(∀r:num. module_site_presheaf(int_ring, C, μ(r), resμ(r)))",
				By(exact, site.ShortExactSheaf, site.ShortExactSubSheaf, site.ModuleSheafPresheaf))
			complexes := b.Have(
				"the Godement sections over W of U and of every level form cochain complexes",
				"cochain_complex(int_ring, «godement»(U, resU, W)) ∧ "+
					"(∀r:num. cochain_complex(int_ring, «godement»(μ(r), resμ(r), W)))",
				By(coverage, points, presheaves, base, godement_complex.GodementComplexes))
			inclusions := b.Have(
				"each inclusion induces a homomorphism into the first cohomology of U",
				"∀r:num. "+
					"    cochain_map(int_ring, "+
					"        «godement»(μ(r), resμ(r), W), "+
					"        «godement»(U, resU, W), "+
					"        «inclMaps»(r)) ∧ "+
					"    module_homomorphism(int_ring, "+
					"        «cohom»(μ(r), resμ(r), W, 1), "+
					"        «cohom»(U, resU, W, 1), "+
					"        «inclOnFirst»(r))",
				Derive(func(c *Argument) {
					r := c.FixAs[Nat]("r")
					cochainMap := c.Have(
						"incl(r) is a map of sheaves, so it induces a cochain map",
						"cochain_map(int_ring, «godement»(μ(r), resμ(r), W), «godement»(U, resU, W), «inclMaps»(r))",
						By(
							coverage,
							points,
							presheaves,
							exact.At(r),
							site.ShortExactInclusion,
							base,
							At(
								godement_coefficients.GodementCoefficientMap,
								c.Term("int_ring"),
								C,
								J,
								X,
								P,
								a,
								c.Term("μ(r)"),
								c.Term("resμ(r)"),
								U,
								resU,
								c.Term("incl(r)"),
								W)))
					c.Show(
						"a cochain map induces homomorphisms on cohomology",
						By(
							cochainMap,
							complexes,
							At(
								cochain_complex.CohomologyMapHom,
								c.Term("int_ring"),
								c.Term("«godement»(μ(r), resμ(r), W)"),
								c.Term("«godement»(U, resU, W)"),
								c.Term("«inclMaps»(r)"),
								c.TermAs[Nat]("1")),
							sheaf_cohomology.SheafCohomologyDef))
				}))
			n := b.TermAs[Nat]("l ^ j")
			positive := b.Have(
				"ℓ^j is positive, ℓ being prime",
				"0 < l ^ j",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
			kummer := b.Conjuncts(
				b.Have(
					"the inclusion is one-to-one on H¹(W, μ(j)) onto the ℓ^j-torsion of H¹(W, U)",
					"injective_on(«cohom»(μ(j), resμ(j), W, 1).carrier, «inclOnFirst»(j)) ∧ "+
						"image(«inclOnFirst»(j), «cohom»(μ(j), resμ(j), W, 1).carrier) = "+
						"{κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) | "+
						"    κ ∈ «cohom»(U, resU, W, 1).carrier ∧ "+
						"    «cohom»(U, resU, W, 1).smul(int_of_num(l ^ j), κ) = «cohom»(U, resU, W, 1).zero}",
					By(
						coverage,
						conservative,
						exact,
						powers,
						base,
						divisible,
						vanishing,
						At(
							KummerTorsionCokernel,
							C,
							J,
							X,
							P,
							a,
							U,
							resU,
							b.Term("μ(j)"),
							b.Term("resμ(j)"),
							b.Term("incl(j)"),
							b.Term("pow(j)"),
							W,
							n))),
				"the inclusion is one-to-one on H¹(W, μ(j))",
				"onto the ℓ^j-torsion of H¹(W, U)")
			phi := b.Conjuncts(
				b.Unfolded(identification, module_homomorphism.ModuleIsomorphismDef),
				"Φ is linear",
				"Φ is one-to-one",
				"Φ is onto Pic")
			inclusion := b.Conjuncts(
				inclusions.At(j),
				"incl(j) induces a cochain map",
				"and so a homomorphism in degree one")
			first := b.TermAs[ModuleOps[Int, kummerClass]]("«cohom»(μ(j), resμ(j), W, 1)")
			unitsFirst := b.TermAs[ModuleOps[Int, kummerClass]]("«cohom»(U, resU, W, 1)")
			picModule := b.TermAs[ModuleOps[Int, G]]("group_integer_module(Pic)")
			inclOnFirst := b.TermAs[Fun[kummerClass, kummerClass]]("«inclOnFirst»(j)")
			levelIso := b.TermAs[Fun[kummerClass, G]]("«levelIso»(j)")
			ring := b.TermAs[module_record.RingOps[Int]]("int_ring")
			linear := b.Have(
				"the inclusion followed by Φ is linear",
				"module_homomorphism(int_ring, "+
					"    «cohom»(μ(j), resμ(j), W, 1), "+
					"    group_integer_module(Pic), "+
					"    «levelIso»(j))",
				By(
					inclusion[1],
					phi[0],
					module_homomorphism.HomCompose.At(ring, first, unitsFirst, picModule, inclOnFirst, Φ)))
			oneToOne := b.Have(
				"and one-to-one",
				"injective_on(«cohom»(μ(j), resμ(j), W, 1).carrier, «levelIso»(j))",
				By(
					kummer[0],
					phi[1],
					module_homomorphism.HomIn.Read(inclusion[1]),
					functions.InjectiveOnCompose.At(
						Φ,
						inclOnFirst,
						b.TermAs[Set[kummerClass]]("«cohom»(μ(j), resμ(j), W, 1).carrier"),
						b.TermAs[Set[kummerClass]]("«cohom»(U, resU, W, 1).carrier"))))
			degreeOfPower := b.Have(
				"the degree of an ℓ^j-th power is ℓ^j times the degree",
				"∀y:G. y ∈ Pic.carrier ⇒ deg(monoid_pow(Pic.mul, Pic.one, y, l ^ j)) = &(l ^ j) * deg(y)",
				Derive(func(c *Argument) {
					y := c.FixAs[G]("y")
					ym := c.MemberOf[on.Any](y, c.Assume())
					c.Show(
						"deg(yⁿ) is the n-th power of deg(y) in the additive integers",
						By(
							degree,
							group_homomorphism.MapPow.Read(degree).At(ym, n),
							At(multiples, deg.Apply(y), n),
							module_record.AdditiveGroupDef))
				}))
			degreeZero := b.Have(
				"every ℓ^j-torsion class has degree zero, ℤ having no torsion",
				"∀x:G. x ∈ group_torsion(Pic, l ^ j) ⇒ x ∈ Pic₀",
				Derive(func(c *Argument) {
					x := c.FixAs[G]("x")
					torsion := c.Assume()
					parts := c.Conjuncts(
						c.Unfolded(torsion, abelian_torsion.GroupTorsionDef),
						"x is a class",
						"its ℓ^j-th power is one")
					multiple := c.Have(
						"so ℓ^j times its degree is the degree of one, zero",
						"&(l ^ j) * deg(x) = &0",
						By(
							parts[0],
							parts[1],
							degreeOfPower.At(x),
							group_homomorphism.MapOne.Read(degree),
							module_record.AdditiveGroupDef))
					zero := c.Have(
						"so its degree is zero",
						"deg(x) = &0",
						ByArith(multiple, positive))
					c.Show(
						"x is of degree zero",
						kernel.Rw(),
						By(parts[0], zero))
				}))
			torsionDegreeZero := b.Have(
				"the ℓ^j-torsion of Pic lies in Pic₀",
				"group_torsion(Pic, l ^ j) ⊆ Pic₀",
				BySets(degreeZero))
			kernelInPic := b.Have(
				"the classes of degree zero are classes",
				"Pic₀ ⊆ Pic.carrier",
				BySets(kernel))
			sameTorsion := b.Have(
				"so the ℓ^j-torsion of Pic₀ is that of Pic",
				"group_torsion(restrict_group(Pic, Pic₀), l ^ j) = group_torsion(Pic, l ^ j)",
				By(kernelInPic, torsionDegreeZero, abelian_torsion.RestrictGroupTorsion.At(Pic, Pic0, n)))
			picTorsion := b.Have(
				"the ℓ^j-torsion of Pic read as an integer module is its ℓ^j-torsion as a group",
				"{y:G | "+
					"    y ∈ group_integer_module(Pic).carrier ∧ "+
					"    group_integer_module(Pic).smul(int_of_num(l ^ j), y) = group_integer_module(Pic).zero} = "+
					"group_torsion(Pic, l ^ j)",
				By(
					tate_module.GroupIntegerModuleNaturalPower,
					tate_module.GroupIntegerModuleDef,
					abelian_torsion.GroupTorsionDef))
			image := b.Have(
				"the inclusion followed by Φ is onto the ℓ^j-torsion of Pic₀",
				"image(«levelIso»(j), «cohom»(μ(j), resμ(j), W, 1).carrier) = "+
					"group_torsion(restrict_group(Pic, Pic₀), l ^ j)",
				By(
					set_image.ImageCompose.At(
						Φ, inclOnFirst, b.TermAs[Set[kummerClass]]("«cohom»(μ(j), resμ(j), W, 1).carrier")),
					kummer[1],
					identification,
					int_ring.IntegerRingCarrierUniversal,
					module_homomorphism.IsomorphismKeepsTorsion.At(
						ring, unitsFirst, picModule, Φ, b.TermAs[Int]("int_of_num(l ^ j)")),
					picTorsion,
					sameTorsion))
			record := b.Have(
				"the integer module of Pic cut down to that torsion is the integer module of the torsion",
				"restrict_module(group_integer_module(Pic), group_torsion(restrict_group(Pic, Pic₀), l ^ j)) = "+
					"group_integer_module(«torsion»(j))",
				Simp(
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(group.RestrictGroupDef)),
				Refl())
			isomorphism := b.Have(
				"so it is an isomorphism onto the integer module of the torsion",
				"module_isomorphism(int_ring, "+
					"    «cohom»(μ(j), resμ(j), W, 1), "+
					"    group_integer_module(«torsion»(j)), "+
					"    «levelIso»(j))",
				By(
					linear,
					oneToOne,
					image,
					record,
					module_homomorphism.IsomorphismOntoImage.At(ring, first, picModule, levelIso)))
			next := b.TermAs[Nat]("j + 1")
			inclusionNext := b.Conjuncts(
				inclusions.At(next),
				"incl(j + 1) induces a cochain map",
				"and so a homomorphism in degree one")
			stepCochain := b.Have(
				"step induces a cochain map from the complex of level j + 1 to that of level j",
				"cochain_map(int_ring, "+
					"    «godement»(μ(j + 1), resμ(j + 1), W), "+
					"    «godement»(μ(j), resμ(j), W), "+
					"    λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step))",
				By(
					coverage,
					points,
					presheaves,
					exact,
					divides,
					base,
					At(KummerTower, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l),
					At(
						godement_coefficients.GodementCoefficientMap,
						b.Term("int_ring"),
						C,
						J,
						X,
						P,
						a,
						b.Term("μ(j + 1)"),
						b.Term("resμ(j + 1)"),
						b.Term("μ(j)"),
						b.Term("resμ(j)"),
						step,
						W)))
			scaleCochain := b.Have(
				"ℓ induces a cochain map of the complex of U",
				"cochain_map(int_ring, «godement»(U, resU, W), «godement»(U, resU, W), «scaleMaps»)",
				By(
					coverage,
					points,
					presheaves,
					int_ring.IntegerRingCarrierUniversal,
					site.ScalingSheafMap,
					base,
					At(
						godement_coefficients.GodementCoefficientMap,
						b.Term("int_ring"),
						C,
						J,
						X,
						P,
						a,
						U,
						resU,
						U,
						resU,
						b.Term("«scale»"),
						W)))
			squares := b.Have(
				"on cochains the inclusions turn step into ℓ",
				Statement{
					Binders: "∀m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
					Hypotheses: []string{
						"x ∈ «godement»(μ(j + 1), resμ(j + 1), W).terms(m)",
					},
					Conclusion: "«scaleMaps»(m, «inclMaps»(j + 1, m, x)) = " +
						"«inclMaps»(j, m, godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x))",
				},
				Derive(func(c *Argument) {
					m := c.FixAs[Nat]("m")
					c.Show(
						"the squares of neighbouring levels",
						By(
							coverage,
							points,
							exact,
							powers,
							divides,
							base,
							At(KummerStepSquares, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, j, m)))
				}))
			godementNext := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](
				"«godement»(μ(j + 1), resμ(j + 1), W)")
			godementLevel := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](
				"«godement»(μ(j), resμ(j), W)")
			godementUnits := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](
				"«godement»(U, resU, W)")
			stepMaps := b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]](
				"λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step)")
			inclMaps := b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]]("«inclMaps»(j)")
			inclMapsNext := b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]]("«inclMaps»(j + 1)")
			scaleMaps := b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]]("«scaleMaps»")
			one := b.TermAs[Nat]("1")
			bond := b.Have(
				"after the step, the inclusion of level j is ℓ times the inclusion of level j + 1",
				Statement{
					Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
					Hypotheses: []string{
						"κ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 1).carrier",
					},
					Conclusion: "«inclOnFirst»(j, «stepMap»(1, j, κ)) = " +
						"«cohom»(U, resU, W, 1).smul(int_of_num(l), «inclOnFirst»(j + 1, κ))",
				},
				Derive(func(c *Argument) {
					κ := c.FixAs[kummerClass]("κ")
					class := c.Assume()
					inCohomology := c.Have(
						"κ is a class of the complex of level j + 1",
						"κ ∈ cohomology(«godement»(μ(j + 1), resμ(j + 1), W), 1)",
						By(
							class,
							At(
								sheaf_cohomology.SheafCohomologyDef,
								c.Term("int_ring"),
								C,
								X,
								P,
								a,
								c.Term("μ(j + 1)"),
								c.Term("resμ(j + 1)"),
								W,
								one),
							cochain_complex.CohomologyClassCarrier.At(godementNext, one)))
					stepThenInclusion := c.Have(
						"the step followed by the inclusion of level j is the map of the composite cochain map",
						"«inclOnFirst»(j, «stepMap»(1, j, κ)) = "+
							"cohomology_map(«godement»(U, resU, W), "+
							"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
							"        «inclMaps»(j, "+
							"            m, "+
							"            godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x)), "+
							"    1, "+
							"    κ)",
						By(
							complexes,
							stepCochain,
							inclusion[0],
							inCohomology,
							cochain_complex.CohomologyMapCompose.At(
								ring, godementNext, godementLevel, godementUnits, stepMaps, inclMaps, one, κ)))
					congruent := c.Have(
						"which the squares make the map of ℓ after the inclusion of level j + 1",
						"cohomology_map(«godement»(U, resU, W), "+
							"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
							"        «inclMaps»(j, "+
							"            m, "+
							"            godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x)), "+
							"    1, "+
							"    κ) = "+
							"cohomology_map(«godement»(U, resU, W), "+
							"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
							"        «scaleMaps»(m, «inclMaps»(j + 1, m, x)), "+
							"    1, "+
							"    κ)",
						By(
							complexes,
							squares,
							inCohomology,
							cochain_complex.CohomologyMapCongruence.At(
								ring,
								godementNext,
								godementUnits,
								c.TermAs[Fun2[Nat, sheafCochain, sheafCochain]](
									"λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
										"    «scaleMaps»(m, «inclMaps»(j + 1, m, x))"),
								c.TermAs[Fun2[Nat, sheafCochain, sheafCochain]](
									"λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
										"    «inclMaps»(j, m, godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x))"),
								one,
								κ)))
					inclusionThenScale := c.Have(
						"and that is ℓ applied to the inclusion of level j + 1",
						"cohomology_map(«godement»(U, resU, W), "+
							"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
							"        «scaleMaps»(m, «inclMaps»(j + 1, m, x)), "+
							"    1, "+
							"    κ) = "+
							"cohomology_map(«godement»(U, resU, W), «scaleMaps», 1, «inclOnFirst»(j + 1, κ))",
						By(
							complexes,
							inclusionNext[0],
							scaleCochain,
							inCohomology,
							cochain_complex.CohomologyMapCompose.At(
								ring, godementNext, godementUnits, godementUnits, inclMapsNext, scaleMaps, one, κ)))
					image := c.TermAs[kummerClass]("«inclOnFirst»(j + 1, κ)")
					inUnits := c.Have(
						"the inclusion of level j + 1 lands in H¹(W, U)",
						"«inclOnFirst»(j + 1, κ) ∈ «cohom»(U, resU, W, 1).carrier",
						By(class, module_homomorphism.HomIn.Read(inclusionNext[1]).AsFact().At(κ)))
					scaled := c.Have(
						"ℓ on U induces ℓ times on H¹(W, U)",
						"cohomology_map(«godement»(U, resU, W), «scaleMaps», 1, «inclOnFirst»(j + 1, κ)) = "+
							"«cohom»(U, resU, W, 1).smul(int_of_num(l), «inclOnFirst»(j + 1, κ))",
						By(
							coverage,
							points,
							presheaves,
							int_ring.IntegerRingCarrierUniversal,
							base,
							inUnits,
							At(
								sheaf_cohomology.SheafCohomologyScaling,
								c.Term("int_ring"),
								C,
								J,
								X,
								P,
								a,
								U,
								resU,
								c.Term("«scale»"),
								c.TermAs[Int]("int_of_num(l)"),
								W,
								one,
								image)))
					c.Show(
						"chaining the three",
						By(stepThenInclusion, congruent, inclusionThenScale, scaled))
				}))
			steps := b.Have(
				"so after the step the isomorphism of level j is the ℓ-th power of that of level j + 1",
				Statement{
					Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
					Hypotheses: []string{
						"κ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 1).carrier",
					},
					Conclusion: "«levelIso»(j, «stepMap»(1, j, κ)) = " +
						"monoid_pow(Pic.mul, Pic.one, «levelIso»(j + 1, κ), l)",
				},
				Derive(func(c *Argument) {
					κ := c.FixAs[kummerClass]("κ")
					class := c.Assume()
					image := c.TermAs[kummerClass]("«inclOnFirst»(j + 1, κ)")
					inUnits := c.Have(
						"the inclusion of level j + 1 lands in H¹(W, U)",
						"«inclOnFirst»(j + 1, κ) ∈ «cohom»(U, resU, W, 1).carrier",
						By(class, module_homomorphism.HomIn.Read(inclusionNext[1]).AsFact().At(κ)))
					c.Show(
						"Φ turns ℓ times into the ℓ-th power",
						By(
							class,
							bond.At(κ),
							inUnits,
							functions.ComposeApply,
							int_ring.IntegerRingCarrierUniversal,
							module_homomorphism.HomSmul.Read(phi[0]).AsFact().At(c.TermAs[Int]("int_of_num(l)"), image),
							tate_module.GroupIntegerModuleNaturalPower.At(Pic, Φ.Apply(image), l)))
				}))
			b.Show(
				"the isomorphism, and the step",
				By(isomorphism, steps))
		})
	}),
})}

// KummerFirstTransport — an automorphism of the pointed site compatible with
// the Kummer tower acts on H¹(W, μ(j)) as fPic acts on Pic, through the
// inclusion followed by Φ. The transport is a cochain map of each Godement
// complex over W commuting with the maps of sheaves it respects
// (SheafCohomologyTransport), here incl(j), so on first cohomology it commutes
// with the inclusion; and Φ carries the transport on H¹(W, U) to fPic.
var KummerFirstTransport = kummerFirstTransportThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstTransport",
	Key:  "prop_45d005aef70bbb2e",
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
			"∀q j:num. " +
			"∀Φ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). " +
			"∀fPic:(G → G). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → D). " +
			"∀β:(I → I). " +
			"∀ν:(I → A → Z → Z). " +
			"∀ξ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"∀r:num. site_short_exact(int_ring, C, J, μ(r), resμ(r), U, resU, U, resU, incl(r), pow(r))",
			"W ∈ C.objects",
			"«compatTowerAuto»(Θ, θ, β, ν)",
			"ξ ∈ «cohom»(μ(j), resμ(j), W, 1).carrier",
		},
		Conclusion: "«levelIso»(j, «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, ξ)) = " +
			"fPic(«levelIso»(j, ξ))",
		Abbrev: Abbrev{
			{Name: "inclMaps", Text: "λr:num. λm:num. " +
				"    godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r))"},
			{Name: "inclOnFirst", Text: "λr:num. cohomology_map(«godement»(U, resU, W), «inclMaps»(r), 1)"},
			{Name: "levelIso", Text: "λr:num. Φ ∘ «inclOnFirst»(r)"},
			// The transport along (Θ, θ, β, ν) on the Godement cochains over W of a sheaf F.
			{Name: "transportMaps", Text: "λF:(A → module_ops(int, D)). λres:(M → D → D). λm:num. " +
				"    godement_complex_transport(int_ring, C, X, P, a, F, res, X, P, Θ, θ, β, ν, W)"},
			{Name: "compatTowerAuto", Text: "λΘ:functor_ops(A, M, A, M). " +
				"λθ:(A → D → D). " +
				"λβ:(I → I). " +
				"λν:(I → A → Z → Z). " +
				"    Θ.obj(W) = W ∧ " +
				"    site_transport(int_ring, C, J, U, resU, C, J, U, resU, Θ, θ) ∧ " +
				"    (∀r:num. site_transport(int_ring, C, J, μ(r), resμ(r), C, J, μ(r), resμ(r), Θ, θ)) ∧ " +
				"    site_points_transport(C, X, P, a, X, P, a, Θ, β, ν) ∧ " +
				"    (∀r:num. ∀V:A. ∀s:D. " +
				"        V ∈ C.objects ∧ s ∈ μ(r, V).carrier ⇒ " +
				"        θ(V, incl(r, V, s)) = incl(r, Θ.obj(V), θ(V, s))) ∧ " +
				"    (∀r:num. ∀V:A. ∀s:D. " +
				"        V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ θ(V, pow(r, V, s)) = pow(r, Θ.obj(V), θ(V, s))) ∧ " +
				"    (∀r:num. ∀V:A. ∀s:D. " +
				"        V ∈ C.objects ∧ s ∈ μ(r + 1, V).carrier ⇒ θ(V, step(V, s)) = step(Θ.obj(V), θ(V, s))) ∧ " +
				"    (∀r:num. ∀s:D. s ∈ μ(r, W).carrier ⇒ θ(W, s) = μ(r, W).smul(int_of_num(q), s)) ∧ " +
				"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"        κ ∈ «cohom»(U, resU, W, 1).carrier ⇒ " +
				"        Φ(«transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ)) = fPic(Φ(κ)))"},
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
		q, j *Expr[Nat],
		Φ *Arrow[kummerClass, G],
		fPic *Arrow[G, G],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, D],
		β *Arrow[I, I],
		ν *Expr[Fun3[I, A, Z, Z]],
		ξ *Expr[kummerClass],
		decomposable, conservative, exact, base, compatible, class Fact,
	) {
		compat := b.Conjuncts(
			compatible,
			"Θ fixes W",
			"θ transports U",
			"and every level",
			"(β, ν) transports the points",
			"θ commutes with the inclusions",
			"with the powers",
			"and with step",
			"θ is q times on the sections of each level over W",
			"Φ carries the transport on H¹(W, U) to fPic")
		coverage := b.Have(
			"C carries a coverage",
			"coverage(C, J)",
			By(decomposable, At(cech_complex.DecomposableCoverageCoverage, C, J)))
		points := b.Have(
			"the family consists of points",
			"«sitePoints»",
			By(conservative, site_points.ConservativePointsArePoints))
		sheafU := b.Have(
			"U is a sheaf of modules",
			"module_site_sheaf(int_ring, C, J, U, resU)",
			By(exact, site.ShortExactSheaf))
		sheafLevel := b.Have(
			"and so is μ(j)",
			"module_site_sheaf(int_ring, C, J, μ(j), resμ(j))",
			By(exact, site.ShortExactSubSheaf))
		presheaves := b.Have(
			"U and μ(j) are presheaves of modules",
			"module_site_presheaf(int_ring, C, U, resU) ∧ module_site_presheaf(int_ring, C, μ(j), resμ(j))",
			By(sheafU, sheafLevel, site.ModuleSheafPresheaf))
		transportsLevel := b.Have(
			"θ transports μ(j)",
			"site_transport(int_ring, C, J, μ(j), resμ(j), C, J, μ(j), resμ(j), Θ, θ)",
			By(compat[2]))
		alongLevel := b.Conjuncts(
			GroupPremises(
				decomposable,
				conservative,
				sheafLevel,
				transportsLevel,
				compat[3],
				base,
				At(
					sheaf_cohomology_transport.SheafCohomologyTransport,
					b.Term("int_ring"),
					C,
					J,
					X,
					P,
					a,
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					C,
					J,
					X,
					P,
					a,
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					Θ,
					θ,
					β,
					ν,
					W)),
			"the transport of μ(j) is a cochain map",
			"sending the class of a section to the class of its image",
			"an isomorphism in every degree",
			"commuting with the comparison",
			"compatible with composition",
			"commuting with the maps of sheaves it respects",
			"and trivial along an automorphism equivalent to the identity")
		alongUnits := b.Conjuncts(
			GroupPremises(
				decomposable,
				conservative,
				sheafU,
				compat[1],
				compat[3],
				base,
				At(
					sheaf_cohomology_transport.SheafCohomologyTransport,
					b.Term("int_ring"),
					C,
					J,
					X,
					P,
					a,
					U,
					resU,
					C,
					J,
					X,
					P,
					a,
					U,
					resU,
					Θ,
					θ,
					β,
					ν,
					W)),
			"the transport of U is a cochain map",
			"sending the class of a section to the class of its image",
			"an isomorphism in every degree",
			"commuting with the comparison",
			"compatible with composition",
			"commuting with the maps of sheaves it respects",
			"and trivial along an automorphism equivalent to the identity")
		complexes := b.Have(
			"the Godement sections over W of U and of μ(j) form cochain complexes",
			"cochain_complex(int_ring, «godement»(U, resU, W)) ∧ "+
				"cochain_complex(int_ring, «godement»(μ(j), resμ(j), W))",
			By(coverage, points, presheaves, base, godement_complex.GodementComplexes))
		levelTransport := b.Have(
			"the transport of μ(j) is a cochain map of its complex over W",
			"cochain_map(int_ring, "+
				"    «godement»(μ(j), resμ(j), W), "+
				"    «godement»(μ(j), resμ(j), W), "+
				"    «transportMaps»(μ(j), resμ(j)))",
			By(Normalized, compat[0], alongLevel[0]))
		unitsTransport := b.Have(
			"and that of U of its complex over W",
			"cochain_map(int_ring, «godement»(U, resU, W), «godement»(U, resU, W), «transportMaps»(U, resU))",
			By(Normalized, compat[0], alongUnits[0]))
		inclusion := b.Have(
			"incl(j) is a map of sheaves, inducing a cochain map into the complex of U",
			"site_sheaf_map(int_ring, C, μ(j), resμ(j), U, resU, incl(j)) ∧ "+
				"cochain_map(int_ring, «godement»(μ(j), resμ(j), W), «godement»(U, resU, W), «inclMaps»(j))",
			By(
				coverage,
				points,
				presheaves,
				exact,
				site.ShortExactInclusion,
				base,
				At(
					godement_coefficients.GodementCoefficientMap,
					b.Term("int_ring"),
					C,
					J,
					X,
					P,
					a,
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					U,
					resU,
					b.Term("incl(j)"),
					W)))
		inclusionParts := b.Conjuncts(
			inclusion,
			"incl(j) is a map of sheaves",
			"inducing a cochain map")
		square := b.Have(
			"on cochains the transports commute with the inclusion",
			Statement{
				Binders: "∀m:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «godement»(μ(j), resμ(j), W).terms(m)",
				},
				Conclusion: "«transportMaps»(U, resU, m, «inclMaps»(j, m, γ)) = " +
					"«inclMaps»(j, m, «transportMaps»(μ(j), resμ(j), m, γ))",
			},
			By(
				compat[0],
				presheaves,
				compat[1],
				inclusionParts[0],
				compat[4].At(j),
				alongLevel[5].At(U, resU, U, resU, θ, b.Term("incl(j)"), b.Term("incl(j)"))))
		inCohomology := b.Have(
			"ξ is a class of the complex of μ(j)",
			"ξ ∈ cohomology(«godement»(μ(j), resμ(j), W), 1)",
			By(
				class,
				At(
					sheaf_cohomology.SheafCohomologyDef,
					b.Term("int_ring"),
					C,
					X,
					P,
					a,
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					W,
					b.TermAs[Nat]("1")),
				cochain_complex.CohomologyClassCarrier.At(
					b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]]("«godement»(μ(j), resμ(j), W)"),
					b.TermAs[Nat]("1"))))
		ring := b.TermAs[module_record.RingOps[Int]]("int_ring")
		godementLevel := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](
			"«godement»(μ(j), resμ(j), W)")
		godementUnits := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](
			"«godement»(U, resU, W)")
		maps := func(text string) *Expr[Fun2[Nat, sheafCochain, sheafCochain]] {
			return b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]](text)
		}
		one := b.TermAs[Nat]("1")
		transportThenInclusion := b.Have(
			"the transport followed by the inclusion is the map of the composite cochain map",
			"«inclOnFirst»(j, «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, ξ)) = "+
				"cohomology_map(«godement»(U, resU, W), "+
				"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        «inclMaps»(j, m, «transportMaps»(μ(j), resμ(j), m, x)), "+
				"    1, "+
				"    ξ)",
			By(
				complexes,
				levelTransport,
				inclusionParts[1],
				inCohomology,
				cochain_complex.CohomologyMapCompose.At(
					ring,
					godementLevel,
					godementLevel,
					godementUnits,
					maps("«transportMaps»(μ(j), resμ(j))"),
					maps("«inclMaps»(j)"),
					one,
					ξ)))
		congruent := b.Have(
			"which the square makes the map of the inclusion followed by the transport of U",
			"cohomology_map(«godement»(U, resU, W), "+
				"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        «inclMaps»(j, m, «transportMaps»(μ(j), resμ(j), m, x)), "+
				"    1, "+
				"    ξ) = "+
				"cohomology_map(«godement»(U, resU, W), "+
				"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        «transportMaps»(U, resU, m, «inclMaps»(j, m, x)), "+
				"    1, "+
				"    ξ)",
			By(
				complexes,
				square,
				inCohomology,
				cochain_complex.CohomologyMapCongruence.At(
					ring,
					godementLevel,
					godementUnits,
					maps("λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, "+
						"prod(Z, D)))). «transportMaps»(U, resU, m, «inclMaps»(j, m, x))"),
					maps("λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, "+
						"prod(Z, D)))). «inclMaps»(j, m, «transportMaps»(μ(j), resμ(j), m, x))"),
					one,
					ξ)))
		inclusionThenTransport := b.Have(
			"and that is the transport of U applied to the inclusion",
			"cohomology_map(«godement»(U, resU, W), "+
				"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        «transportMaps»(U, resU, m, «inclMaps»(j, m, x)), "+
				"    1, "+
				"    ξ) = "+
				"«transportAt»(U, resU, Θ, θ, β, ν, W, 1, «inclOnFirst»(j, ξ))",
			By(
				complexes,
				inclusionParts[1],
				unitsTransport,
				inCohomology,
				cochain_complex.CohomologyMapCompose.At(
					ring,
					godementLevel,
					godementUnits,
					godementUnits,
					maps("«inclMaps»(j)"),
					maps("«transportMaps»(U, resU)"),
					one,
					ξ)))
		image := b.TermAs[kummerClass]("«inclOnFirst»(j, ξ)")
		inUnits := b.Have(
			"the inclusion lands in H¹(W, U)",
			"«inclOnFirst»(j, ξ) ∈ «cohom»(U, resU, W, 1).carrier",
			By(
				class,
				complexes,
				inclusionParts[1],
				sheaf_cohomology.SheafCohomologyDef,
				module_homomorphism.HomIn,
				At(
					cochain_complex.CohomologyMapHom,
					b.Term("int_ring"),
					b.Term("«godement»(μ(j), resμ(j), W)"),
					b.Term("«godement»(U, resU, W)"),
					b.Term("«inclMaps»(j)"),
					one)))
		b.Show(
			"Φ carries the transport of U to fPic",
			By(
				transportThenInclusion,
				congruent,
				inclusionThenTransport,
				inUnits,
				compat[8].At(image),
				functions.ComposeApply))
	}),
})}
