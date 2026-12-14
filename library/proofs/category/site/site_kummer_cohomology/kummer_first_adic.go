// kummer_first_adic.go — the ℓ-adic first cohomology of the Kummer tower is the Tate module of the
// classes of degree zero, compatibly with every compatible automorphism, and free of its rank.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerFirstAdic — in the Kummer tower over a pointed site, with the data of
// KummerFirstLevels and a Tate module of Pic₀ free of rank d, the ℓ-adic limit
// of H¹(W, μ(j)) is isomorphic to the Tate module of Pic₀, an automorphism
// compatible with the tower acting on it coordinate by coordinate as fPic on
// the Tate module, and it is free of rank d. Level by level, the inclusion
// followed by Φ identifies H¹(W, μ(j)) with the ℓ^j-torsion of Pic₀, turning
// the step into the ℓ-th power (KummerFirstLevels), and the levels are killed
// by ℓ^j (KummerLevelsKilled), so the identifications pass to the limits
// (AdicLimitLevelwiseIsomorphism), the limit of the torsion layers under the
// ℓ-th power being the Tate module; the automorphism acts level by level as
// fPic (KummerFirstTransport), and the basis of the Tate module is carried back.
var KummerFirstAdic = kummerFirstAdicThm{family.Add(registry.ProofEntry{
	Name: "KummerFirstAdic",
	Key:  "prop_533ac993d6233432",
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
			"∀l q d:num. " +
			"∀Pic:group_ops(G). " +
			"∀Pic₀:set(G). " +
			"∀deg:(G → int). " +
			"∀Φ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). " +
			"∀fPic:(G → G).",
		Hypotheses: []string{
			"nat_prime(l)",
			"decomposable_coverage(C, J)",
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
			"abelian_group_on(Pic)",
			"group_homomorphism(Pic, Pic, fPic)",
			"group_homomorphism(Pic, additive_group(int_ring), deg)",
			"Pic₀ = {x:G | x ∈ Pic.carrier ∧ deg(x) = 0}",
			"∃e:(num → num → G). " +
				"    indexed_module_basis(adic_integer_ring(l), tate_module(restrict_group(Pic, Pic₀), l), d, e)",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "(∃ψ:((num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))) → " +
			"        num → " +
			"        G). " +
			"    module_isomorphism(adic_integer_ring(l), " +
			"        «adic»(1), " +
			"        tate_module(restrict_group(Pic, Pic₀), l), " +
			"        ψ) ∧ " +
			"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"        «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"        (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"            s ∈ «adic»(1).carrier ⇒ " +
			"            «transported»(Θ, θ, β, ν, s) ∈ «adic»(1).carrier ∧ " +
			"            ψ(«transported»(Θ, θ, β, ν, s)) = tate_module_map(fPic, ψ(s))))) ∧ " +
			"(∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(1), d, e))",
		Abbrev: Abbrev{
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
			{Name: "stepMap", Text: "λk:num. λj:num. " +
				"    cohomology_map(«godement»(μ(j), resμ(j), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step), " +
				"        k)"},
			{Name: "adic", Text: "λk:num. " +
				"    adic_limit_module(λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k))"},
			// A sequence of classes of first cohomology transported level by level.
			{Name: "transported", Text: "λΘ:functor_ops(A, M, A, M). " +
				"λθ:(A → D → D). " +
				"λβ:(I → I). " +
				"λν:(I → A → Z → Z). " +
				"λs:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
				"λj:num. " +
				"    «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j))"},
			// The ℓ^r-torsion of Pic₀, the ℓ-th power on it, and the identification of H¹(W, μ(r)) with it.
			{Name: "torsion", Text: "λr:num. " +
				"    restrict_group(restrict_group(Pic, Pic₀), group_torsion(restrict_group(Pic, Pic₀), l ^ r))"},
			{Name: "power", Text: "λx:G. monoid_pow(Pic.mul, Pic.one, x, l)"},
			{Name: "levelIso", Text: "λr:num. " +
				"    Φ ∘ " +
				"    cohomology_map(«godement»(U, resU, W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r)), " +
				"        1)"},
			{Name: "levelwise", Text: "λs:(num → " +
				"        set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
				"λj:num. " +
				"    «levelIso»(j, s(j))"},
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
		l, q, d *Expr[Nat],
		Pic *Expr[GroupOps[G]],
		Pic0 *Expr[Set[G]],
		deg *Arrow[G, Int],
		Φ *Arrow[kummerClass, G],
		fPic *Arrow[G, G],
		prime, decomposable, conservative, exact, powers, divides, base, divisible, vanishing Fact,
		abelian, endomorphism, degree, kernel, tateBasis, identification Fact,
	) {
		coverage := b.Have(
			"C carries a coverage",
			"coverage(C, J)",
			By(decomposable, At(cech_complex.DecomposableCoverageCoverage, C, J)))
		points := b.Have(
			"the family consists of points",
			"«sitePoints»",
			By(conservative, site_points.ConservativePointsArePoints))
		positive := b.Have(
			"ℓ is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		levels := b.Have(
			"level by level the inclusion followed by Φ identifies H¹(W, μ(j)) "+
				"with the ℓ^j-torsion of Pic₀, turning the step into the ℓ-th power",
			"∀j:num. "+
				"    module_isomorphism(int_ring, "+
				"        «cohom»(μ(j), resμ(j), W, 1), "+
				"        group_integer_module(«torsion»(j)), "+
				"        «levelIso»(j)) ∧ "+
				"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        κ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 1).carrier ⇒ "+
				"        «levelIso»(j, «stepMap»(1, j, κ)) = «power»(«levelIso»(j + 1, κ)))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"KummerFirstLevels at j",
					By(
						prime,
						coverage,
						conservative,
						exact,
						powers,
						divides,
						base,
						divisible,
						vanishing,
						degree,
						kernel,
						identification,
						At(
							KummerFirstLevels, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, j, Pic, Pic0, deg, Φ)))
			}))
		towers := b.Conjuncts(
			b.Have(
				"step is a map of sheaves, and the cohomology modules form towers",
				"(∀r:num. site_sheaf_map(int_ring, C, μ(r + 1), resμ(r + 1), μ(r), resμ(r), step)) ∧ "+
					"(∀k:num. tower(int_ring, λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k)))",
				By(
					coverage,
					points,
					exact,
					divides,
					base,
					At(KummerTower, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l))),
			"step is a map of sheaves",
			"the cohomology modules form towers")
		one := b.TermAs[Nat]("1")
		killed := b.Have(
			"ℓ^j kills H¹(W, μ(j))",
			Statement{
				Binders: "∀j:num. ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «cohom»(μ(j), resμ(j), W, 1).carrier",
				},
				Conclusion: "«cohom»(μ(j), resμ(j), W, 1).smul(int_pow(int_of_num(l), j), κ) = " +
					"«cohom»(μ(j), resμ(j), W, 1).zero",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				κ := c.FixAs[kummerClass]("κ")
				class := c.Assume()
				c.Show(
					"KummerLevelsKilled",
					By(
						coverage,
						points,
						exact,
						powers,
						base,
						class,
						At(KummerLevelsKilled, C, J, X, P, a, U, resU, μ, resμ, incl, pow, W, l, j, one, κ)))
			}))
		zero := b.TermAs[GroupOps[G]]("restrict_group(Pic, Pic₀)")
		kernelSet := b.Have(
			"Pic₀ is the kernel of the degree",
			"Pic₀ = group_kernel(additive_group(int_ring).one, Pic.carrier, deg)",
			kernel.Rw(),
			Unfold(group_homomorphism.GroupKernelDef))
		abelianZero := b.Have(
			"Pic₀ is an abelian group",
			"abelian_group_on(restrict_group(Pic, Pic₀))",
			By(
				Normalized,
				kernelSet,
				degree,
				group_homomorphism.KernelSubgroup,
				abelian_group.SubgroupAbelian.Read(abelian).AsFact().At(Pic0)))
		layers := b.Have(
			"so is each of its ℓ^j-torsion layers",
			"∀j:num. abelian_group_on(«torsion»(j))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				layer := c.TermAs[Set[G]]("group_torsion(restrict_group(Pic, Pic₀), l ^ j)")
				c.Show(
					"a torsion layer is a subgroup of an abelian group",
					By(
						abelianZero,
						abelian_torsion.GroupTorsionSubgroup.At(zero, c.TermAs[Nat]("l ^ j")),
						abelian_group.SubgroupAbelian.Read(abelianZero).AsFact().At(layer)))
			}))
		groupZero := abelian_group.GroupOn.Read(abelianZero)
		powerHom := b.Have(
			"the ℓ-th power maps each layer homomorphically to the one below",
			"∀j:num. group_homomorphism(«torsion»(j + 1), «torsion»(j), «power»)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				next := c.TermAs[Nat]("j + 1")
				into := c.Have(
					"the ℓ-th power of an element killed by ℓ^(j + 1) is killed by ℓ^j",
					"∀x:G. x ∈ «torsion»(j + 1).carrier ⇒ «power»(x) ∈ «torsion»(j).carrier",
					Derive(func(e *Argument) {
						x := e.FixAs[G]("x")
						torsion := e.Simplified(e.Assume(), Fwd(group.RestrictGroupDef))
						parts := e.Conjuncts(
							e.Unfolded(torsion, abelian_torsion.GroupTorsionDef),
							"x lies in Pic₀",
							"its ℓ^(j + 1)-th power is one")
						e.Show(
							"(x^ℓ)^(ℓ^j) is x^(ℓ^(j + 1))",
							Simp(Fwd(group.RestrictGroupDef), Fwd(abelian_torsion.GroupTorsionDef)),
							By(
								parts[0],
								parts[1],
								group.PowIn.Read(groupZero).AsFact().At(x, l),
								group.PowPow.Read(groupZero).AsFact().At(x, l, e.TermAs[Nat]("l ^ j")),
								nat_arith.PowAdd.At(l, j, e.TermAs[Nat]("1")),
								nat_arith.PowOne.At(l),
								nat_arith.MulSym.At(l, e.TermAs[Nat]("l ^ j"))))
					}))
				multiplicative := c.Have(
					"and the ℓ-th power is multiplicative, Pic₀ being abelian",
					Statement{
						Binders: "∀x y:G.",
						Hypotheses: []string{
							"x ∈ «torsion»(j + 1).carrier",
							"y ∈ «torsion»(j + 1).carrier",
						},
						Conclusion: "«power»(«torsion»(j + 1).mul(x, y)) = «torsion»(j).mul(«power»(x), «power»(y))",
					},
					Derive(func(e *Argument) {
						x := e.FixAs[G]("x")
						y := e.FixAs[G]("y")
						given := e.Conjuncts(
							e.Assume(),
							"x lies in the layer j + 1",
							"and so does y")
						inZero := func(fact Fact, label string) Fact {
							return e.Conjuncts(
								e.Unfolded(e.Simplified(fact, Fwd(group.RestrictGroupDef)), abelian_torsion.GroupTorsionDef),
								label,
								"killed by ℓ^(j + 1)")[0]
						}
						xIn := inZero(given[0], "x lies in Pic₀")
						yIn := inZero(given[1], "y lies in Pic₀")
						powerMap := e.TermAs[Fun[G, G]](
							"λx:G. monoid_pow(restrict_group(Pic, Pic₀).mul, restrict_group(Pic, Pic₀).one, x, l)")
						e.Show(
							"the ℓ-th power is a homomorphism of the abelian Pic₀",
							Simp(Fwd(group.RestrictGroupDef)),
							By(
								xIn,
								yIn,
								group_homomorphism.PowerHomomorphism.Read(abelianZero).AsFact().At(l),
								group_homomorphism.MapMul.At(zero, zero, powerMap, x, y),
								group.RestrictGroupDef))
					}))
				c.Show(
					"a map of groups",
					By(
						layers.At(next),
						layers.At(j),
						abelian_group.GroupOn,
						into,
						multiplicative,
						group_homomorphism.GroupHomomorphism.At(
							c.TermAs[GroupOps[G]]("«torsion»(j + 1)"),
							c.TermAs[GroupOps[G]]("«torsion»(j)"),
							c.TermAs[Fun[G, G]]("«power»"))))
			}))
		torsionTower := b.Have(
			"the integer modules of the layers form a tower under the ℓ-th power",
			"tower(int_ring, λj:num. group_integer_module(«torsion»(j)), λj:num. «power»)",
			By(
				layers,
				powerHom,
				tate_module.GroupIntegerModuleOn,
				tate_module.GroupIntegerModuleHom,
				derived_limit.TowerDef))
		tate := b.Have(
			"the Tate module of Pic₀ is the limit of its layers under the ℓ-th power",
			"tate_module(restrict_group(Pic, Pic₀), l) = "+
				"adic_limit_module(λj:num. group_integer_module(«torsion»(j)), λj:num. «power»)",
			Unfold(tate_module.TateModuleDef),
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(tate_module.GroupIntegerModuleDef),
				Fwd(group.RestrictGroupDef)),
			Refl())
		firstLevels := b.TermAs[Fun[Nat, ModuleOps[Int, kummerClass]]](
			"λj:num. «cohom»(μ(j), resμ(j), W, 1)")
		isomorphism := b.Have(
			"so level by level the identifications are an isomorphism of the ℓ-adic limit with the Tate module",
			"module_isomorphism(adic_integer_ring(l), "+
				"    «adic»(1), "+
				"    tate_module(restrict_group(Pic, Pic₀), l), "+
				"    «levelwise»)",
			By(
				positive,
				towers[1].At(one),
				torsionTower,
				killed,
				levels,
				tate,
				adic_integers.AdicLimitLevelwiseIsomorphism.At(
					firstLevels,
					b.TermAs[Fun[Nat, ModuleOps[Int, G]]]("λj:num. group_integer_module(«torsion»(j))"),
					b.TermAs[Fun2[Nat, kummerClass, kummerClass]]("«stepMap»(1)"),
					b.TermAs[Fun2[Nat, G, G]]("λj:num. «power»"),
					b.TermAs[Fun2[Nat, kummerClass, G]]("«levelIso»"),
					l)))
		limitModule := b.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, kummerClass]]]("«adic»(1)")
		tateModule := b.TermAs[ModuleOps[Fun[Nat, Int], Fun[Nat, G]]](
			"tate_module(restrict_group(Pic, Pic₀), l)")
		zl := b.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
		levelwise := b.TermAs[Fun[Fun[Nat, kummerClass], Fun[Nat, G]]]("«levelwise»")
		stepLevels := b.TermAs[Fun2[Nat, kummerClass, kummerClass]]("«stepMap»(1)")
		intoPic := b.Have(
			"the identification of each level lands in Pic",
			Statement{
				Binders: "∀j:num. ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «cohom»(μ(j), resμ(j), W, 1).carrier",
				},
				Conclusion: "«levelIso»(j, κ) ∈ Pic.carrier",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				κ := c.FixAs[kummerClass]("κ")
				class := c.Assume()
				isoParts := c.Conjuncts(
					c.Unfolded(c.Conjuncts(
						levels.At(j),
						"the identification",
						"and the step")[0],
						module_homomorphism.ModuleIsomorphismDef),
					"the identification is linear",
					"one-to-one",
					"and onto")
				layer := c.Simplified(
					GroupPremises(class, module_homomorphism.HomIn.Read(isoParts[0]).AsFact().At(κ)),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef))
				inZero := c.Conjuncts(
					c.Unfolded(layer, abelian_torsion.GroupTorsionDef),
					"the identification of κ lies in Pic₀",
					"and is killed by ℓ^j")
				c.Show(
					"Pic₀ lies in Pic",
					BySets(inZero[0], kernel))
			}))
		equivariant := b.Have(
			"a compatible automorphism keeps the limit, and the "+
				"identification carries it to fPic on the Tate module",
			"∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
				"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
				"    (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). "+
				"        s ∈ «adic»(1).carrier ⇒ "+
				"        «transported»(Θ, θ, β, ν, s) ∈ «adic»(1).carrier ∧ "+
				"        «levelwise»(«transported»(Θ, θ, β, ν, s)) = tate_module_map(fPic, «levelwise»(s)))",
			Derive(func(c *Argument) {
				Θ := c.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
				θ := c.FixAs[Fun2[A, D, D]]("θ")
				β := c.FixAs[Fun[I, I]]("β")
				ν := c.FixAs[Fun3[I, A, Z, Z]]("ν")
				compatible := c.Assume()
				compat := c.Conjuncts(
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
				s := c.FixAs[Fun[Nat, kummerClass]]("s")
				inLimit := c.Assume()
				coordinates := c.Conjuncts(
					c.Have(
						"the coordinates of s are classes of their levels, each the step of the next",
						"(∀j:num. s(j) ∈ «cohom»(μ(j), resμ(j), W, 1).carrier) ∧ "+
							"(∀j:num. s(j) = «stepMap»(1, j, s(j + 1)))",
						By(
							inLimit,
							adic_integers.AdicLimitModuleDef,
							At(derived_limit.InverseLimitMembership, firstLevels, stepLevels, s))),
					"each coordinate of s is a class of its level",
					"each is the step of the next")
				kept := c.Have(
					"the automorphism keeps each level",
					"∀j:num. "+
						"    «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j)) ∈ «cohom»(μ(j), resμ(j), W, 1).carrier",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						levelSheaf := d.Have(
							"μ(j) is a sheaf, transported by θ",
							"module_site_sheaf(int_ring, C, J, μ(j), resμ(j)) ∧ "+
								"site_transport(int_ring, C, J, μ(j), resμ(j), C, J, μ(j), resμ(j), Θ, θ)",
							By(exact, site.ShortExactSubSheaf, compat[2]))
						along := d.Conjuncts(
							GroupPremises(
								decomposable,
								conservative,
								levelSheaf,
								compat[3],
								base,
								At(
									sheaf_cohomology_transport.SheafCohomologyTransport,
									d.Term("int_ring"),
									C,
									J,
									X,
									P,
									a,
									d.Term("μ(j)"),
									d.Term("resμ(j)"),
									C,
									J,
									X,
									P,
									a,
									d.Term("μ(j)"),
									d.Term("resμ(j)"),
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
						d.Show(
							"the transport is an automorphism of H¹(W, μ(j))",
							By(
								coordinates[0].At(j),
								compat[0],
								along[2].At(one),
								module_homomorphism.ModuleIsomorphismDef,
								module_homomorphism.HomIn))
					}))
				levelsTransported := c.Have(
					"level by level the identification carries the automorphism to fPic",
					"∀j:num. "+
						"    «levelIso»(j, «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j))) = "+
						"    fPic(«levelIso»(j, s(j)))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"KummerFirstTransport at j",
							By(
								decomposable,
								conservative,
								exact,
								base,
								compatible,
								coordinates[0].At(j),
								At(
									KummerFirstTransport,
									C,
									J,
									X,
									P,
									a,
									U,
									resU,
									μ,
									resμ,
									incl,
									pow,
									step,
									W,
									q,
									j,
									Φ,
									fPic,
									Θ,
									θ,
									β,
									ν,
									d.TermAs[kummerClass]("s(j)"))))
					}))
				compatibleImages := c.Have(
					"the transported coordinates are each the step of the next",
					"∀j:num. "+
						"    «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j)) = "+
						"    «stepMap»(1, j, «transportAt»(μ(j + 1), resμ(j + 1), Θ, θ, β, ν, W, 1, s(j + 1)))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						next := d.TermAs[Nat]("j + 1")
						level := d.Conjuncts(
							levels.At(j),
							"the identification of level j",
							"turning the step into the ℓ-th power")
						isoParts := d.Conjuncts(
							d.Unfolded(level[0], module_homomorphism.ModuleIsomorphismDef),
							"the identification is linear",
							"one-to-one",
							"and onto")
						upper := d.TermAs[kummerClass]("s(j + 1)")
						movedUpper := d.TermAs[kummerClass](
							"«transportAt»(μ(j + 1), resμ(j + 1), Θ, θ, β, ν, W, 1, s(j + 1))")
						stepped := d.Have(
							"the step of the transported coordinate j + 1 is a class of level j",
							"«stepMap»(1, j, «transportAt»(μ(j + 1), resμ(j + 1), Θ, θ, β, ν, W, 1, s(j + 1))) ∈ "+
								"«cohom»(μ(j), resμ(j), W, 1).carrier",
							By(
								kept.At(next),
								module_homomorphism.HomIn.Read(
									d.Have(
										"the step is linear from level j + 1 to level j",
										"module_homomorphism(int_ring, "+
											"    «cohom»(μ(j + 1), resμ(j + 1), W, 1), "+
											"    «cohom»(μ(j), resμ(j), W, 1), "+
											"    «stepMap»(1, j))",
										By(towers[1].At(one), derived_limit.TowerDef))).AsFact().At(movedUpper)))
						fPicPower := d.Have(
							"fPic commutes with the ℓ-th power",
							"fPic(«power»(«levelIso»(j + 1, s(j + 1)))) = «power»(fPic(«levelIso»(j + 1, s(j + 1))))",
							By(coordinates[0].At(next), intoPic.At(next, upper), endomorphism, group_homomorphism.MapPow))
						sameImage := d.Have(
							"the identification of level j agrees on the two",
							"«levelIso»(j, «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j))) = "+
								"«levelIso»(j, «stepMap»(1, j, «transportAt»(μ(j + 1), resμ(j + 1), Θ, θ, β, ν, W, 1, s(j + 1))))",
							By(
								levelsTransported.At(j),
								coordinates[1].At(j),
								coordinates[0].At(next),
								level[1].At(upper),
								fPicPower,
								levelsTransported.At(next),
								kept.At(next),
								level[1].At(movedUpper)))
						d.Show(
							"the identification of level j is one-to-one",
							By(
								kept.At(j),
								stepped,
								sameImage,
								isoParts[1],
								At(
									functions.InjectiveOnDef,
									d.Term("«cohom»(μ(j), resμ(j), W, 1).carrier"),
									d.Term("«levelIso»(j)"))))
					}))
				movedSequence := c.TermAs[Fun[Nat, kummerClass]]("«transported»(Θ, θ, β, ν, s)")
				inLimitMoved := c.Have(
					"so the transported sequence lies in the limit",
					"«transported»(Θ, θ, β, ν, s) ∈ «adic»(1).carrier",
					By(
						kept,
						compatibleImages,
						adic_integers.AdicLimitModuleDef,
						At(derived_limit.InverseLimitMembership, firstLevels, stepLevels, movedSequence)))
				value := c.Have(
					"and coordinate by coordinate its identification is fPic of that of s",
					"«levelwise»(«transported»(Θ, θ, β, ν, s)) = tate_module_map(fPic, «levelwise»(s))",
					Funext(),
					By(levelsTransported, tate_module.TateModuleMapDef))
				c.Show(
					"both",
					By(inLimitMoved, value))
			}))
		e, basis := b.UnpackAs[Fun[Nat, Fun[Nat, G]]](tateBasis, "e")
		inverse := b.TermAs[Fun[Fun[Nat, G], Fun[Nat, kummerClass]]](
			"inverse_on(«adic»(1).carrier, «levelwise»)")
		b.Do(SplitConj(Case(
			"the levelwise identification is the isomorphism, carrying the automorphism to fPic",
			Derive(func(c *Argument) {
				c.Take(levelwise)
				c.Show(
					"both",
					By(isomorphism, equivariant))
			})), Case(
			"carried back by the inverse, the basis of the Tate module is a basis of the limit",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Fun[Nat, Fun[Nat, kummerClass]]]("inverse_on(«adic»(1).carrier, «levelwise») ∘ e"))
				c.Show(
					"an isomorphism carries a basis to a basis",
					By(
						basis,
						isomorphism,
						module_homomorphism.IsomorphismInverse.At(zl, limitModule, tateModule, levelwise),
						linear_independence.IndexedBasisTransport.At(zl, tateModule, limitModule, inverse, d, e)))
			}))))
	}),
})}
