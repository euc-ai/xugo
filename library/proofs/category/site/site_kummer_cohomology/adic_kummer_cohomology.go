// adic_kummer_cohomology.go — the cohomology of the tower of Kummer sheaves of the powers of a prime, and its ℓ-adic limits.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteAdicKummerCohomology — on a pointed site with a sheaf of units U whose
// cohomology vanishes in degrees ≥ 2 and whose H^1(W, U) ≅ Pic splits by a
// degree map onto ℤ with ℓ-divisible kernel Pic⁰ of Tate rank d, the tower of
// Kummer sheaves μ(r) = U[ℓ^r] has cohomology (ℤ/ℓ^r)^1, (ℤ/ℓ^r)^d, (ℤ/ℓ^r)^1
// in degrees 0, 1, 2 and zero above, and its ℓ-adic limits are free of ranks
// 1, d, 1 with H^1_ℓ equivariantly isomorphic to T_ℓ(Pic⁰). Degree zero is the
// sections of μ(r) over W (KummerZeroLevels, KummerZeroTransport); degree one is
// the ℓ^r-torsion of Pic⁰ through the inclusion and Φ, the steps becoming the
// ℓ-th power, so its limit is the Tate module (KummerFirstLevels,
// KummerFirstTransport, KummerFirstAdic); degree two is Pic modulo ℓ^r-th
// powers, cyclic through the degree and fixed by the automorphism, with onto
// steps through the connecting maps (KummerSecondLevels, KummerSecondTower);
// above degree two the cohomology vanishes (SiteKummerCohomology).
var SiteAdicKummerCohomology = siteAdicKummerCohomologyThm{family.Add(registry.ProofEntry{
	Name: "SiteAdicKummerCohomology",
	Key:  "prop_a853972ac63ce5a9",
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
			"∀r:num. group_isomorphic(module_additive_group(μ(r, W)), cyclic_power_group(l ^ r, 1))",
			"∀i:num. 2 ≤ i ⇒ «cohom»(U, resU, W, i).carrier = {«cohom»(U, resU, W, i).zero}",
			"abelian_group_on(Pic)",
			"group_homomorphism(Pic, Pic, fPic)",
			"group_homomorphism(Pic, additive_group(int_ring), deg)",
			"∀z:int. ∃x:G. x ∈ Pic.carrier ∧ deg(x) = z",
			"Pic₀ = {x:G | x ∈ Pic.carrier ∧ deg(x) = 0}",
			"∀x:G. x ∈ Pic.carrier ⇒ deg(fPic(x)) = deg(x)",
			"finite(group_torsion(restrict_group(Pic, Pic₀), l))",
			"∀x:G. x ∈ Pic₀ ⇒ (∃y:G. y ∈ Pic₀ ∧ monoid_pow(Pic.mul, Pic.one, y, l) = x)",
			"∃e:(num → num → G). " +
				"    indexed_module_basis(adic_integer_ring(l), tate_module(restrict_group(Pic, Pic₀), l), d, e)",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "(∀r:num. " +
			"    group_isomorphic(module_additive_group(«level»(r, 0)), cyclic_power_group(l ^ r, 1)) ∧ " +
			"    group_isomorphic(module_additive_group(«level»(r, 1)), cyclic_power_group(l ^ r, d)) ∧ " +
			"    group_isomorphic(module_additive_group(«level»(r, 2)), cyclic_power_group(l ^ r, 1)) ∧ " +
			"    (∀i:num. 3 ≤ i ⇒ «level»(r, i).carrier = {«level»(r, i).zero}) ∧ " +
			"    (∃ψ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). " +
			"        group_isomorphism(module_additive_group(«level»(r, 1)), " +
			"            restrict_group(restrict_group(Pic, Pic₀), " +
			"                group_torsion(restrict_group(Pic, Pic₀), l ^ r)), " +
			"            ψ) ∧ " +
			"        (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"            «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"            (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"                κ ∈ «level»(r, 1).carrier ⇒ " +
			"                ψ(«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 1, κ)) = fPic(ψ(κ))))) ∧ " +
			"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"        «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"        (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"            (κ ∈ «level»(r, 0).carrier ⇒ " +
			"                «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, κ) = " +
			"                «level»(r, 0).smul(int_of_num(q), κ)) ∧ " +
			"            (κ ∈ «level»(r, 2).carrier ⇒ " +
			"                «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 2, κ) = κ)))) ∧ " +
			"(∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(0), 1, e)) ∧ " +
			"(∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(1), d, e)) ∧ " +
			"(∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(2), 1, e)) ∧ " +
			"(∃ψ:((num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))) → num → G). " +
			"    module_isomorphism(adic_integer_ring(l), " +
			"        «adic»(1), " +
			"        tate_module(restrict_group(Pic, Pic₀), l), " +
			"        ψ) ∧ " +
			"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"        «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"        (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"            s ∈ «adic»(1).carrier ⇒ " +
			"            (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j))) ∈ " +
			"            «adic»(1).carrier ∧ " +
			"            ψ(λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 1, s(j))) = " +
			"            tate_module_map(fPic, ψ(s))))) ∧ " +
			"(∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"    (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"        (s ∈ «adic»(0).carrier ⇒ " +
			"            (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 0, s(j))) = " +
			"            «adic»(0).smul(integer_map(adic_integer_ring(l), int_of_num(q)), s)) ∧ " +
			"        (s ∈ «adic»(2).carrier ⇒ " +
			"            (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, s(j))) = s)))",
		Abbrev: Abbrev{
			{Name: "level", Text: "λr:num. λk:num. «cohom»(μ(r), resμ(r), W, k)"},
			{Name: "stepMap", Text: "λk:num. λj:num. " +
				"    cohomology_map(«godement»(μ(j), resμ(j), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step), " +
				"        k)"},
			{Name: "adic", Text: "λk:num. adic_limit_module(λj:num. «level»(j, k), «stepMap»(k))"},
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
		l, q, d *Expr[Nat],
		Pic *Expr[GroupOps[G]],
		Pic0 *Expr[Set[G]],
		deg *Arrow[G, Int],
		Φ *Arrow[kummerClass, G],
		fPic *Arrow[G, G],
		prime, decomposable, conservative, exact, powers, divides, base, divisible, cyclicSections Fact,
		vanishing, abelian, endomorphism, degree, degreeOnto, kernel, keepsDegree, finiteTorsion, divisibleZero Fact,
		tateBasis, identification Fact,
	) {
		coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		second := b.Have(
			"in particular H²(W, U) vanishes",
			"«cohom»(U, resU, W, 2).carrier = {«cohom»(U, resU, W, 2).zero}",
			By(vanishing))
		zero := b.Conjuncts(
			GroupPremises(
				prime,
				coverage,
				conservative,
				exact,
				powers,
				divides,
				base,
				divisible,
				cyclicSections,
				At(KummerZeroLevels, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l)),
			"every H⁰(W, μ(r)) is cyclic of order ℓ^r",
			"and their ℓ-adic limit is free of rank one")
		secondTower := b.Conjuncts(
			GroupPremises(
				prime,
				decomposable,
				conservative,
				exact,
				powers,
				divides,
				base,
				divisible,
				vanishing,
				abelian,
				endomorphism,
				degree,
				degreeOnto,
				kernel,
				keepsDegree,
				divisibleZero,
				identification,
				At(
					KummerSecondTower,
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
					l,
					q,
					Pic,
					Pic0,
					deg,
					Φ,
					fPic)),
			"the ℓ-adic limit of H² is free of rank one",
			"and fixed by every compatible automorphism")
		firstAdic := b.Conjuncts(
			GroupPremises(
				prime,
				decomposable,
				conservative,
				exact,
				powers,
				divides,
				base,
				divisible,
				second,
				abelian,
				endomorphism,
				degree,
				kernel,
				tateBasis,
				identification,
				At(
					KummerFirstAdic,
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
					l,
					q,
					d,
					Pic,
					Pic0,
					deg,
					Φ,
					fPic)),
			"the ℓ-adic limit of H¹ is the Tate module of Pic₀, equivariantly",
			"and is free of rank d")
		zeroGroup := b.TermAs[GroupOps[G]]("restrict_group(Pic, Pic₀)")
		abelianZero := b.Have(
			"Pic₀ is an abelian group, the kernel of the degree",
			"abelian_group_on(restrict_group(Pic, Pic₀))",
			By(
				Normalized,
				b.Have(
					"Pic₀ is the kernel of the degree",
					"Pic₀ = group_kernel(additive_group(int_ring).one, Pic.carrier, deg)",
					kernel.Rw(),
					Unfold(group_homomorphism.GroupKernelDef)),
				degree,
				group_homomorphism.KernelSubgroup,
				abelian_group.SubgroupAbelian.Read(abelian).AsFact().At(Pic0)))
		layers := b.Have(
			"the ℓ^r-torsion of Pic₀ is (ℤ/ℓ^r)^d, Pic₀ being "+
				"ℓ-divisible with finite ℓ-torsion and Tate module of rank d",
			"∀r:num. "+
				"    group_isomorphic(restrict_group(restrict_group(Pic, Pic₀), "+
				"            group_torsion(restrict_group(Pic, Pic₀), l ^ r)), "+
				"        cyclic_power_group(l ^ r, d))",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				roots := c.Have(
					"every class of Pic₀ has an ℓ-th root in Pic₀, read in Pic₀",
					Statement{
						Binders: "∀x:G.",
						Hypotheses: []string{
							"x ∈ restrict_group(Pic, Pic₀).carrier",
						},
						Conclusion: "∃y:G. " +
							"    y ∈ restrict_group(Pic, Pic₀).carrier ∧ " +
							"    monoid_pow(restrict_group(Pic, Pic₀).mul, restrict_group(Pic, Pic₀).one, y, l) = x",
					},
					By(divisibleZero, group.RestrictGroupDef))
				c.Show(
					"the torsion layers of a divisible group of finite ℓ-torsion",
					By(
						abelianZero,
						prime,
						finiteTorsion,
						roots,
						tateBasis,
						tate_module.DivisibleTorsionLayers.At(zeroGroup, l, d, r)))
			}))
		levels := b.Have(
			"level by level: the cohomology in each degree, H¹ "+
				"as the ℓ^r-torsion of Pic₀, and the automorphisms",
			"∀r:num. "+
				"    group_isomorphic(module_additive_group(«level»(r, 0)), cyclic_power_group(l ^ r, 1)) ∧ "+
				"    group_isomorphic(module_additive_group(«level»(r, 1)), cyclic_power_group(l ^ r, d)) ∧ "+
				"    group_isomorphic(module_additive_group(«level»(r, 2)), cyclic_power_group(l ^ r, 1)) ∧ "+
				"    (∀i:num. 3 ≤ i ⇒ «level»(r, i).carrier = {«level»(r, i).zero}) ∧ "+
				"    (∃ψ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). "+
				"        group_isomorphism(module_additive_group(«level»(r, 1)), "+
				"            restrict_group(restrict_group(Pic, Pic₀), "+
				"                group_torsion(restrict_group(Pic, Pic₀), l ^ r)), "+
				"            ψ) ∧ "+
				"        (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
				"            «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
				"            (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"                κ ∈ «level»(r, 1).carrier ⇒ "+
				"                ψ(«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 1, κ)) = fPic(ψ(κ))))) ∧ "+
				"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
				"        «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
				"        (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"            (κ ∈ «level»(r, 0).carrier ⇒ "+
				"                «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, κ) = "+
				"                «level»(r, 0).smul(int_of_num(q), κ)) ∧ "+
				"            (κ ∈ «level»(r, 2).carrier ⇒ «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 2, κ) = κ)))",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				levelIso := c.TermAs[Fun[kummerClass, G]](
					"Φ ∘ " +
						"cohomology_map(«godement»(U, resU, W), " +
						"    λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r)), " +
						"    1)")
				first := c.Conjuncts(
					GroupPremises(
						prime,
						coverage,
						conservative,
						exact,
						powers,
						divides,
						base,
						divisible,
						second,
						degree,
						kernel,
						identification,
						At(
							KummerFirstLevels, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, r, Pic, Pic0, deg, Φ)),
					"the inclusion followed by Φ identifies H¹(W, μ(r)) with the ℓ^r-torsion of Pic₀",
					"turning the step into the ℓ-th power")
				firstGroups := c.Have(
					"as groups",
					"group_isomorphism(module_additive_group(«level»(r, 1)), "+
						"    restrict_group(restrict_group(Pic, Pic₀), group_torsion(restrict_group(Pic, Pic₀), l ^ r)), "+
						"    Φ ∘ "+
						"    cohomology_map(«godement»(U, resU, W), "+
						"        λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r)), "+
						"        1))",
					By(
						first[0],
						tate_module.IntegerModuleIsomorphismGroups.At(
							c.TermAs[ModuleOps[Int, kummerClass]]("«level»(r, 1)"),
							c.TermAs[GroupOps[G]](
								"restrict_group(restrict_group(Pic, Pic₀), group_torsion(restrict_group(Pic, Pic₀), l ^ r))"),
							levelIso)))
				firstAdditive := c.TermAs[GroupOps[kummerClass]]("module_additive_group(«level»(r, 1))")
				layer := c.TermAs[GroupOps[G]](
					"restrict_group(restrict_group(Pic, Pic₀), group_torsion(restrict_group(Pic, Pic₀), l ^ r))")
				firstCyclic := c.Have(
					"so H¹(W, μ(r)) is (ℤ/ℓ^r)^d",
					"group_isomorphic(module_additive_group(«level»(r, 1)), cyclic_power_group(l ^ r, d))",
					By(
						firstGroups,
						layers.At(r),
						group_isomorphism.GroupIsomorphicDef.At(firstAdditive, layer),
						group_isomorphism.IsomorphicTrans.At(
							firstAdditive, layer, c.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l ^ r, d)"))))
				secondLevel := c.Conjuncts(
					GroupPremises(
						prime,
						decomposable,
						conservative,
						exact,
						powers,
						base,
						divisible,
						vanishing,
						abelian,
						endomorphism,
						degree,
						degreeOnto,
						kernel,
						keepsDegree,
						divisibleZero,
						identification,
						At(
							KummerSecondLevels,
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
							l,
							q,
							r,
							Pic,
							Pic0,
							deg,
							Φ,
							fPic)),
					"H²(W, μ(r)) is cyclic of order ℓ^r",
					"and fixed by every compatible automorphism")
				kummer := c.Conjuncts(
					GroupPremises(
						decomposable,
						conservative,
						exact.At(r),
						powers.At(r),
						base,
						divisible.At(r),
						vanishing,
						abelian,
						endomorphism,
						identification,
						At(
							SiteKummerCohomology,
							C,
							J,
							X,
							P,
							a,
							U,
							resU,
							c.Term("μ(r)"),
							c.Term("resμ(r)"),
							c.Term("incl(r)"),
							c.Term("pow(r)"),
							W,
							c.TermAs[Nat]("l ^ r"),
							Pic,
							Φ,
							fPic)),
					"H⁰(W, μ(r)) is μ(r)(W)",
					"H¹(W, μ(r)) is the ℓ^r-torsion of Pic",
					"H²(W, μ(r)) is Pic modulo ℓ^r-th powers",
					"and the cohomology vanishes above degree two")
				equivariant := c.Have(
					"the identification carries a compatible automorphism to fPic",
					"∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
						"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
						"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"        κ ∈ «level»(r, 1).carrier ⇒ "+
						"        (Φ ∘ "+
						"            cohomology_map(«godement»(U, resU, W), "+
						"                λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r)), "+
						"                1))(«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 1, κ)) = "+
						"        fPic((Φ ∘ "+
						"                cohomology_map(«godement»(U, resU, W), "+
						"                    λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r)), "+
						"                    1))(κ)))",
					Derive(func(e *Argument) {
						Θ := e.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
						θ := e.FixAs[Fun2[A, D, D]]("θ")
						β := e.FixAs[Fun[I, I]]("β")
						ν := e.FixAs[Fun3[I, A, Z, Z]]("ν")
						compatible := e.Assume()
						κ := e.FixAs[kummerClass]("κ")
						class := e.Assume()
						e.Show(
							"KummerFirstTransport at r",
							By(
								decomposable,
								conservative,
								exact,
								base,
								compatible,
								class,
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
									r,
									Φ,
									fPic,
									Θ,
									θ,
									β,
									ν,
									κ)))
					}))
				identified := c.Have(
					"so the inclusion followed by Φ is the equivariant isomorphism",
					"∃ψ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). "+
						"    group_isomorphism(module_additive_group(«level»(r, 1)), "+
						"        restrict_group(restrict_group(Pic, Pic₀), "+
						"            group_torsion(restrict_group(Pic, Pic₀), l ^ r)), "+
						"        ψ) ∧ "+
						"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
						"        «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
						"        (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
						"            κ ∈ «level»(r, 1).carrier ⇒ "+
						"            ψ(«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 1, κ)) = fPic(ψ(κ))))",
					Derive(func(e *Argument) {
						e.Take(levelIso)
						e.Show(
							"both",
							By(firstGroups, equivariant))
					}))
				transports := c.Have(
					"a compatible automorphism is q on H⁰ and fixes H²",
					Statement{
						Binders: "∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z).",
						Hypotheses: []string{
							"«compatTowerAuto»(Θ, θ, β, ν)",
						},
						Conclusion: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
							"    (κ ∈ «level»(r, 0).carrier ⇒ " +
							"        «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, κ) = " +
							"        «level»(r, 0).smul(int_of_num(q), κ)) ∧ " +
							"    (κ ∈ «level»(r, 2).carrier ⇒ «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 2, κ) = κ)",
					},
					Derive(func(e *Argument) {
						Θ := e.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
						θ := e.FixAs[Fun2[A, D, D]]("θ")
						β := e.FixAs[Fun[I, I]]("β")
						ν := e.FixAs[Fun3[I, A, Z, Z]]("ν")
						compatible := e.Assume()
						compat := e.Conjuncts(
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
						zeroTransport := e.Conjuncts(
							GroupPremises(
								prime,
								coverage,
								conservative,
								exact,
								powers,
								divides,
								base,
								compat[0],
								compat[2],
								compat[3],
								compat[7],
								At(KummerZeroTransport, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, q, Θ, θ, β, ν)),
							"the automorphism is q on every H⁰",
							"and the ℓ-adic integer q on their limit")
						κ := e.FixAs[kummerClass]("κ")
						e.Show(
							"q on H⁰, the identity on H²",
							By(zeroTransport[0].At(r, κ), compatible, secondLevel[1].At(Θ, θ, β, ν, κ)))
					}))
				c.Show(
					"all of them",
					By(zero[0].At(r), firstCyclic, secondLevel[0], kummer[3], identified, transports))
			}))
		adicTransports := b.Have(
			"a compatible automorphism is the ℓ-adic integer q "+
				"on the limit of H⁰ and the identity on that of H²",
			Statement{
				Binders: "∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z).",
				Hypotheses: []string{
					"«compatTowerAuto»(Θ, θ, β, ν)",
				},
				Conclusion: "∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
					"    (s ∈ «adic»(0).carrier ⇒ " +
					"        (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 0, s(j))) = " +
					"        «adic»(0).smul(integer_map(adic_integer_ring(l), int_of_num(q)), s)) ∧ " +
					"    (s ∈ «adic»(2).carrier ⇒ (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, s(j))) = s)",
			},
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
				zeroTransport := c.Conjuncts(
					GroupPremises(
						prime,
						coverage,
						conservative,
						exact,
						powers,
						divides,
						base,
						compat[0],
						compat[2],
						compat[3],
						compat[7],
						At(KummerZeroTransport, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, q, Θ, θ, β, ν)),
					"the automorphism is q on every H⁰",
					"and the ℓ-adic integer q on their limit")
				s := c.FixAs[Fun[Nat, kummerClass]]("s")
				c.Show(
					"the ℓ-adic integer q on the limit of H⁰, the identity on that of H²",
					By(zeroTransport[1].At(s), compatible, secondTower[1].At(Θ, θ, β, ν, s)))
			}))
		b.Do(SplitConjAll(
			Case(
				"the finite levels",
				By(levels)),
			Case(
				"the limit of H⁰ is free of rank one",
				By(zero[1])),
			Case(
				"the limit of H¹ is free of rank d",
				By(firstAdic[1])),
			Case(
				"the limit of H² is free of rank one",
				By(secondTower[0])),
			Case(
				"the limit of H¹ is the Tate module of Pic₀, equivariantly",
				By(firstAdic[0])),
			Case(
				"the automorphisms on the limits of H⁰ and H²",
				By(adicTransports))))
	}),
})}
