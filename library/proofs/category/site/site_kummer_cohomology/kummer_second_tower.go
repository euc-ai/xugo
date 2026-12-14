// kummer_second_tower.go — the second cohomology of the Kummer tower: cyclic of order ℓ^r at every
// level and fixed by every compatible automorphism, the step maps onto, and the ℓ-adic limit free of
// rank one.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerSecondLevels — in the Kummer tower over a pointed site, with
// H^{≥2}(W, U) = 0, Φ : H¹(W, U) ≅ Pic and a degree map Pic ↠ ℤ whose kernel
// Pic₀ is ℓ-divisible, H²(W, μ(j)) is cyclic of order ℓ^j, and every
// automorphism compatible with the tower fixes each of its classes.
// H²(W, μ(j)) is Pic modulo ℓ^j-th powers (SiteKummerCohomology), a class
// being an ℓ^j-th power exactly when ℓ^j divides its degree, so the quotient
// is cyclic of order ℓ^j through the degree (QuotientByPowersCyclic); the
// automorphism acts on it as fPic on cosets, and fPic, onto as Φ carries it to
// an automorphism of H¹(W, U), keeps the degree, so x⁻¹ · fPic(x) is an
// ℓ^j-th power and fPic fixes every coset (LeftCosetsFixedByMap).
var KummerSecondLevels = kummerSecondLevelsThm{family.Add(registry.ProofEntry{
	Name: "KummerSecondLevels",
	Key:  "prop_acecc50db80772bd",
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
			"∀l q j:num. " +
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
			"W ∈ C.objects",
			"∀r:num. ∀s:D. s ∈ U(W).carrier ⇒ (∃t:D. t ∈ U(W).carrier ∧ pow(r, W, t) = s)",
			"∀i:num. 2 ≤ i ⇒ «cohom»(U, resU, W, i).carrier = {«cohom»(U, resU, W, i).zero}",
			"abelian_group_on(Pic)",
			"group_homomorphism(Pic, Pic, fPic)",
			"group_homomorphism(Pic, additive_group(int_ring), deg)",
			"∀z:int. ∃x:G. x ∈ Pic.carrier ∧ deg(x) = z",
			"Pic₀ = {x:G | x ∈ Pic.carrier ∧ deg(x) = 0}",
			"∀x:G. x ∈ Pic.carrier ⇒ deg(fPic(x)) = deg(x)",
			"∀x:G. x ∈ Pic₀ ⇒ (∃y:G. y ∈ Pic₀ ∧ monoid_pow(Pic.mul, Pic.one, y, l) = x)",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "group_isomorphic(module_additive_group(«cohom»(μ(j), resμ(j), W, 2)), " +
			"    cyclic_power_group(l ^ j, 1)) ∧ " +
			"(∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        κ ∈ «cohom»(μ(j), resμ(j), W, 2).carrier ⇒ " +
			"        «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ) = κ))",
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
			// The ℓ^j-th powers of Pic.
			{Name: "picPowers", Text: "image(λx:G. monoid_pow(Pic.mul, Pic.one, x, l ^ j), Pic.carrier)"},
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
		l, q, j *Expr[Nat],
		Pic *Expr[GroupOps[G]],
		Pic0 *Expr[Set[G]],
		deg *Arrow[G, Int],
		Φ *Arrow[kummerClass, G],
		fPic *Arrow[G, G],
		prime, decomposable, conservative, exact, powers, base, divisible, vanishing Fact,
		abelian, endomorphism, degree, degreeOnto, kernel, keepsDegree, divisibleZero, identification Fact,
	) {
		n := b.TermAs[Nat]("l ^ j")
		positive := b.Have(
			"ℓ^j is positive, ℓ being prime",
			"0 < l ^ j",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		kummer := b.Conjuncts(
			GroupPremises(
				decomposable,
				conservative,
				exact.At(j),
				powers.At(j),
				base,
				divisible.At(j),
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
					b.Term("μ(j)"),
					b.Term("resμ(j)"),
					b.Term("incl(j)"),
					b.Term("pow(j)"),
					W,
					n,
					Pic,
					Φ,
					fPic)),
			"H⁰(W, μ(j)) is μ(j)(W)",
			"H¹(W, μ(j)) is the ℓ^j-torsion of Pic",
			"H²(W, μ(j)) is Pic modulo ℓ^j-th powers, equivariantly",
			"and the cohomology vanishes above degree two")
		ψ2, second := b.UnpackAs[Fun[kummerClass, Set[G]]](kummer[2], "ψ₂")
		psi := b.Conjuncts(
			second,
			"ψ₂ is an isomorphism of H²(W, μ(j)) with Pic modulo ℓ^j-th powers",
			"which carries a compatible transport to fPic on cosets")
		groups := b.Have(
			"so ψ₂ is an isomorphism of the additive group of H²(W, μ(j)) with the quotient",
			"group_isomorphism(module_additive_group(«cohom»(μ(j), resμ(j), W, 2)), "+
				"    quotient_group(Pic, «picPowers»), "+
				"    ψ₂)",
			By(
				psi[0],
				At(
					tate_module.IntegerModuleIsomorphismGroups,
					b.Term("«cohom»(μ(j), resμ(j), W, 2)"),
					b.Term("quotient_group(Pic, «picPowers»)"),
					ψ2)))
		groupPic := abelian_group.GroupOn.Read(abelian)
		kernelSet := b.Have(
			"Pic₀ is the kernel of the degree",
			"Pic₀ = group_kernel(additive_group(int_ring).one, Pic.carrier, deg)",
			kernel.Rw(),
			Unfold(group_homomorphism.GroupKernelDef))
		subgroupZero := b.Have(
			"so Pic₀ is a subgroup of Pic",
			"subgroup(Pic, Pic₀)",
			By(Normalized, kernelSet, degree, group_homomorphism.KernelSubgroup))
		groupZero := b.Have(
			"and restricted to it Pic is a group",
			"group_on(restrict_group(Pic, Pic₀))",
			By(subgroupZero, group.SubgroupGroupOn.Read(groupPic)))
		zeroRoots := b.Have(
			"every class of Pic₀ has an ℓ-th root in Pic₀, read in Pic₀",
			Statement{
				Binders: "∀z:G.",
				Hypotheses: []string{
					"z ∈ restrict_group(Pic, Pic₀).carrier",
				},
				Conclusion: "∃y:G. " +
					"    y ∈ restrict_group(Pic, Pic₀).carrier ∧ " +
					"    monoid_pow(restrict_group(Pic, Pic₀).mul, restrict_group(Pic, Pic₀).one, y, l) = z",
			},
			By(divisibleZero, group.RestrictGroupDef))
		roots := b.Have(
			"so every class of degree zero is an ℓ^j-th power",
			Statement{
				Binders: "∀x:G.",
				Hypotheses: []string{
					"x ∈ Pic.carrier",
					"deg(x) = &0",
				},
				Conclusion: "∃y:G. y ∈ Pic.carrier ∧ monoid_pow(Pic.mul, Pic.one, y, l ^ j) = x",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[G]("x")
				given := c.Conjuncts(
					c.Assume(),
					"x is a class",
					"of degree zero")
				inZero := c.Have(
					"x lies in Pic₀",
					"x ∈ restrict_group(Pic, Pic₀).carrier",
					Simp(Fwd(group.RestrictGroupDef)),
					kernel.Rw(),
					By(given[0], given[1]))
				y, root := c.ObtainAs[G](
					"x is an ℓ^j-th power in Pic₀",
					"∃y:G. "+
						"    y ∈ restrict_group(Pic, Pic₀).carrier ∧ "+
						"    monoid_pow(restrict_group(Pic, Pic₀).mul, restrict_group(Pic, Pic₀).one, y, l ^ j) = x",
					By(
						groupZero,
						zeroRoots,
						inZero,
						At(abelian_torsion.PowerRootIterate, c.Term("restrict_group(Pic, Pic₀)"), l, j, x)))
				rootParts := c.Conjuncts(
					c.Simplified(root, Fwd(group.RestrictGroupDef)),
					"y lies in Pic₀",
					"its ℓ^j-th power is x")
				inPic := c.Have(
					"Pic₀ lies in Pic",
					"y ∈ Pic.carrier",
					BySets(rootParts[0], kernel))
				c.Take(y)
				c.Show(
					"y is a class whose ℓ^j-th power is x",
					By(inPic, rootParts[1]))
			}))
		ontoDegree := b.Have(
			"the degree is onto",
			"image(deg, Pic.carrier) = 𝕌",
			BySets(degreeOnto))
		quotient := b.Conjuncts(
			GroupPremises(
				abelian,
				degree,
				ontoDegree,
				positive,
				roots,
				At(abelian_torsion.QuotientByPowersCyclic, Pic, deg, n)),
			"the ℓ^j-th powers form a subgroup",
			"a class is an ℓ^j-th power exactly when ℓ^j divides its degree",
			"and the quotient is cyclic of order ℓ^j")
		samePowers := b.Have(
			"the ℓ^j-th powers, as an image",
			"«picPowers» = {monoid_pow(Pic.mul, Pic.one, y, l ^ j) | y:G | y ∈ Pic.carrier}",
			BySets())
		second2 := b.TermAs[GroupOps[kummerClass]]("module_additive_group(«cohom»(μ(j), resμ(j), W, 2))")
		quotientGroup := b.TermAs[GroupOps[Set[G]]]("quotient_group(Pic, «picPowers»)")
		cyclic := b.Have(
			"H²(W, μ(j)) is cyclic of order ℓ^j",
			"group_isomorphic(module_additive_group(«cohom»(μ(j), resμ(j), W, 2)), "+
				"    cyclic_power_group(l ^ j, 1))",
			By(
				groups,
				samePowers,
				quotient[2],
				group_isomorphism.IsomorphicTrans.At(
					second2, quotientGroup, b.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l ^ j, 1)")),
				group_isomorphism.GroupIsomorphicDef.At(second2, quotientGroup)))
		phi := b.Conjuncts(
			b.Unfolded(identification, module_homomorphism.ModuleIsomorphismDef),
			"Φ is linear",
			"Φ is one-to-one",
			"Φ is onto Pic")
		fixed := b.Have(
			"every compatible automorphism fixes each class of H²(W, μ(j))",
			"∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
				"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
				"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"        κ ∈ «cohom»(μ(j), resμ(j), W, 2).carrier ⇒ "+
				"        «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ) = κ)",
			Derive(func(c *Argument) {
				Θ := c.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
				θ := c.FixAs[Fun2[A, D, D]]("θ")
				β := c.FixAs[Fun[I, I]]("β")
				ν := c.FixAs[Fun3[I, A, Z, Z]]("ν")
				compat := c.Conjuncts(
					c.Assume(),
					"Θ fixes W",
					"θ transports U",
					"and every level",
					"(β, ν) transports the points",
					"θ commutes with the inclusions",
					"with the powers",
					"and with step",
					"θ is q times on the sections of each level over W",
					"Φ carries the transport on H¹(W, U) to fPic")
				κ := c.FixAs[kummerClass]("κ")
				class := c.Assume()
				unitsSheaf := c.Have(
					"U is a sheaf of modules",
					"module_site_sheaf(int_ring, C, J, U, resU)",
					By(exact, site.ShortExactSheaf))
				unitsAlong := c.Conjuncts(
					GroupPremises(
						decomposable,
						conservative,
						unitsSheaf,
						compat[1],
						compat[3],
						base,
						At(
							sheaf_cohomology_transport.SheafCohomologyTransport,
							c.Term("int_ring"),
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
				levelSheaf := c.Have(
					"μ(j) is a sheaf, transported by θ",
					"module_site_sheaf(int_ring, C, J, μ(j), resμ(j)) ∧ "+
						"site_transport(int_ring, C, J, μ(j), resμ(j), C, J, μ(j), resμ(j), Θ, θ)",
					By(exact, site.ShortExactSubSheaf, compat[2]))
				levelAlong := c.Conjuncts(
					GroupPremises(
						decomposable,
						conservative,
						levelSheaf,
						compat[3],
						base,
						At(
							sheaf_cohomology_transport.SheafCohomologyTransport,
							c.Term("int_ring"),
							C,
							J,
							X,
							P,
							a,
							c.Term("μ(j)"),
							c.Term("resμ(j)"),
							C,
							J,
							X,
							P,
							a,
							c.Term("μ(j)"),
							c.Term("resμ(j)"),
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
				unitsAutomorphism := c.Conjuncts(
					c.Unfolded(
						c.Have(
							"the transport is an automorphism of H¹(W, U)",
							"module_isomorphism(int_ring, "+
								"    «cohom»(U, resU, W, 1), "+
								"    «cohom»(U, resU, W, 1), "+
								"    «transportAt»(U, resU, Θ, θ, β, ν, W, 1))",
							By(compat[0], unitsAlong[2].At(c.TermAs[Nat]("1")))),
						module_homomorphism.ModuleIsomorphismDef),
					"the transport is linear on H¹(W, U)",
					"one-to-one",
					"and onto")
				stays := c.Have(
					"the transport keeps H²(W, μ(j))",
					"«transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ) ∈ «cohom»(μ(j), resμ(j), W, 2).carrier",
					By(
						class,
						compat[0],
						levelAlong[2].At(c.TermAs[Nat]("2")),
						module_homomorphism.ModuleIsomorphismDef,
						module_homomorphism.HomIn))
				ontoPic := c.Have(
					"fPic is onto, being Φ's image of the transport",
					"∀y:G. y ∈ Pic.carrier ⇒ (∃x:G. x ∈ Pic.carrier ∧ fPic(x) = y)",
					Derive(func(d *Argument) {
						d.FixAs[G]("y")
						inPic := d.Assume()
						κ1, ofY := d.ObtainAs[kummerClass](
							"y is Φ of a class of H¹(W, U)",
							"∃κ₁:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
								"    κ₁ ∈ «cohom»(U, resU, W, 1).carrier ∧ y = Φ(κ₁)",
							By(inPic, phi[2], tate_module.GroupIntegerModuleDef, set_basic.InImage),
							Named("κ₁"))
						yParts := d.Conjuncts(
							ofY,
							"κ₁ is a class",
							"Φ sends it to y")
						κ2, ofK := d.ObtainAs[kummerClass](
							"κ₁ is the transport of a class κ₂",
							"∃κ₂:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
								"    κ₂ ∈ «cohom»(U, resU, W, 1).carrier ∧ κ₁ = «transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ₂)",
							By(
								yParts[0],
								unitsAutomorphism[2],
								At(
									set_basic.InImage,
									d.Term("«transportAt»(U, resU, Θ, θ, β, ν, W, 1)"),
									d.Term("«cohom»(U, resU, W, 1).carrier"),
									κ1)),
							Named("κ₂"))
						kParts := d.Conjuncts(
							ofK,
							"κ₂ is a class",
							"the transport sends it to κ₁")
						d.Take(Φ.Apply(κ2))
						d.Show(
							"Φ(κ₂) is a class, and fPic sends it to Φ(κ₁) = y",
							By(
								kParts[0],
								kParts[1],
								yParts[1],
								compat[8].At(κ2),
								tate_module.GroupIntegerModuleDef,
								module_homomorphism.HomIn.Read(phi[0]).AsFact().At(κ2)))
					}))
				fPicOnto := c.Have(
					"so fPic maps Pic onto itself",
					"image(fPic, Pic.carrier) = Pic.carrier",
					BySets(ontoPic, endomorphism, group_homomorphism.MapIn, set_basic.InImage))
				powersSubgroup := c.Have(
					"the ℓ^j-th powers form a subgroup",
					"subgroup(Pic, «picPowers»)",
					By(samePowers, quotient[0]))
				shifts := c.Have(
					"x⁻¹ · fPic(x) is an ℓ^j-th power, its degree being zero",
					"∀x:G. x ∈ Pic.carrier ⇒ Pic.mul(Pic.inv(x), fPic(x)) ∈ «picPowers»",
					Derive(func(d *Argument) {
						x := d.FixAs[G]("x")
						inPic := d.Assume()
						fx := d.TermAs[G]("fPic(x)")
						inverse := d.TermAs[G]("Pic.inv(x)")
						image := d.Have(
							"fPic(x) is a class",
							"fPic(x) ∈ Pic.carrier",
							By(inPic, endomorphism, group_homomorphism.MapIn))
						product := d.TermAs[G]("Pic.mul(Pic.inv(x), fPic(x))")
						inverseIn := d.Have(
							"x⁻¹ is a class",
							"Pic.inv(x) ∈ Pic.carrier",
							By(inPic, group.InvIn.Read(groupPic).AsFact().At(x)))
						productIn := d.Have(
							"x⁻¹ · fPic(x) is a class",
							"Pic.mul(Pic.inv(x), fPic(x)) ∈ Pic.carrier",
							By(inverseIn, image, group.MulIn.Read(groupPic).AsFact().At(inverse, fx)))
						integers := d.TermAs[GroupOps[Int]]("additive_group(int_ring)")
						sum := d.Have(
							"its degree is the sum of the degrees of x⁻¹ and fPic(x), the latter that of x",
							"deg(Pic.mul(Pic.inv(x), fPic(x))) = "+
								"additive_group(int_ring).mul(additive_group(int_ring).inv(deg(x)), deg(x))",
							By(
								inPic,
								inverseIn,
								image,
								degree,
								group_homomorphism.MapMul.At(Pic, integers, deg, inverse, fx),
								group_homomorphism.MapInv.At(Pic, integers, deg, x),
								keepsDegree.At(x)))
						zero := d.Have(
							"so it is −deg(x) + deg(x) = 0",
							"deg(Pic.mul(Pic.inv(x), fPic(x))) = &0",
							sum.Rw(),
							Simp(Fwd(module_record.AdditiveGroupDef), Fwd(int_ring.IntRingDef)),
							ByArith())
						divides := d.Have(
							"ℓ^j divides that degree, zero being ℓ^j times zero",
							"&(l ^ j) ∣ deg(Pic.mul(Pic.inv(x), fPic(x)))",
							zero.Rw(),
							Simp(Fwd(int_divides.IntDividesDef)),
							Derive(func(e *Argument) {
								e.Take(e.TermAs[Int]("&0"))
								e.Show(
									"zero is ℓ^j times zero",
									ByArith())
							}))
						power := d.Have(
							"so x⁻¹ · fPic(x) is an ℓ^j-th power",
							"Pic.mul(Pic.inv(x), fPic(x)) ∈ {monoid_pow(Pic.mul, Pic.one, y, l ^ j) | y:G | y ∈ Pic.carrier}",
							By(productIn, divides, quotient[1].At(product)))
						d.Show(
							"the ℓ^j-th powers, read as an image",
							samePowers.Rw(),
							By(power))
					}))
				cosetsFixed := c.Have(
					"so fPic fixes every coset of the ℓ^j-th powers",
					"∀s:set(G). s ∈ quotient_group(Pic, «picPowers»).carrier ⇒ image(fPic, s) = s",
					Derive(func(d *Argument) {
						d.FixAs[Set[G]]("s")
						inQuotient := d.Assume()
						u, coset := d.ObtainAs[G](
							"s is the coset of a class u",
							"∃u:G. s = left_coset(Pic.mul, u, «picPowers») ∧ u ∈ Pic.carrier",
							By(
								inQuotient,
								quotient_group.QuotientGroupDef,
								powersSubgroup,
								group.SubgroupDef,
								quotient_group.InLeftCosets.Read(groupPic)))
						cosetParts := d.Conjuncts(
							coset,
							"s is the coset of u",
							"u is a class")
						d.Show(
							"fPic fixes the coset of u",
							By(
								cosetParts[0],
								cosetParts[1],
								powersSubgroup,
								fPicOnto,
								shifts,
								quotient_group.LeftCosetsFixedByMap.Read(groupPic).AsFact().At(
									d.TermAs[Set[G]]("«picPowers»"), fPic, u)))
					}))
				equivariant := c.Have(
					"ψ₂ carries the transport to fPic on cosets",
					"ψ₂(«transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ)) = image(fPic, ψ₂(κ))",
					By(
						compat[0],
						compat[1],
						compat[2].At(j),
						compat[3],
						compat[4].At(j),
						compat[5].At(j),
						compat[8],
						class,
						psi[1].At(Θ, θ, β, ν, κ)))
				inQuotient := c.Have(
					"ψ₂(κ) is a coset",
					"ψ₂(κ) ∈ quotient_group(Pic, «picPowers»).carrier",
					By(
						class,
						groups,
						group_homomorphism.IsomorphismHomomorphism.At(second2, quotientGroup, ψ2),
						group_homomorphism.MapIn.At(second2, quotientGroup, ψ2, κ),
						module_record.ModuleAdditiveGroupFields.At(
							c.TermAs[ModuleOps[Int, kummerClass]]("«cohom»(μ(j), resμ(j), W, 2)"))))
				same := c.Have(
					"so ψ₂ takes the same value at the transport of κ and at κ",
					"ψ₂(«transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ)) = ψ₂(κ)",
					By(equivariant, inQuotient, cosetsFixed.At(c.TermAs[Set[G]]("ψ₂(κ)"))))
				oneToOne := c.Have(
					"ψ₂ is one-to-one on H²(W, μ(j))",
					"injective_on(«cohom»(μ(j), resμ(j), W, 2).carrier, ψ₂)",
					By(psi[0], module_homomorphism.ModuleIsomorphismDef))
				c.Show(
					"so the transport fixes κ",
					By(
						same,
						oneToOne,
						class,
						stays,
						At(functions.InjectiveOnDef, c.Term("«cohom»(μ(j), resμ(j), W, 2).carrier"), ψ2)))
			}))
		b.Show(
			"both",
			By(cyclic, fixed))
	}),
})}

// KummerSecondTower — in the Kummer tower over a pointed site, with the data
// of KummerSecondLevels, the map step induces maps each H²(W, μ(r + 1)) onto
// H²(W, μ(r)), the ℓ-adic limit of H² is free of rank one over the ℓ-adic
// integers, and every compatible automorphism fixes it. The Kummer sequences
// of neighbouring levels, linked by step, by ℓ on U and by the identity, have
// connecting maps from H¹(W, U) that commute with the bonds
// (CoconnectingNaturality, KummerStepSquares); each is onto
// (KummerTorsionCokernel), so the bonds are onto, and the tower of cyclic
// groups of orders ℓ^r has a free limit of rank one (CyclicTowerLimit); the
// automorphism fixes each level (KummerSecondLevels), so it fixes the limit.
var KummerSecondTower = kummerSecondTowerThm{family.Add(registry.ProofEntry{
	Name: "KummerSecondTower",
	Key:  "prop_c0ef283191b30c8",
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
			"∀l q:num. " +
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
			"∀i:num. 2 ≤ i ⇒ «cohom»(U, resU, W, i).carrier = {«cohom»(U, resU, W, i).zero}",
			"abelian_group_on(Pic)",
			"group_homomorphism(Pic, Pic, fPic)",
			"group_homomorphism(Pic, additive_group(int_ring), deg)",
			"∀z:int. ∃x:G. x ∈ Pic.carrier ∧ deg(x) = z",
			"Pic₀ = {x:G | x ∈ Pic.carrier ∧ deg(x) = 0}",
			"∀x:G. x ∈ Pic.carrier ⇒ deg(fPic(x)) = deg(x)",
			"∀x:G. x ∈ Pic₀ ⇒ (∃y:G. y ∈ Pic₀ ∧ monoid_pow(Pic.mul, Pic.one, y, l) = x)",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "(∃e:(num → " +
			"        num → " +
			"        set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(2), 1, e)) ∧ " +
			"(∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ " +
			"    (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"        s ∈ «adic»(2).carrier ⇒ " +
			"        (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, s(j))) = s))",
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
			// The cochain maps into the Godement complex of U the inclusion and the power of level r
			// induce, ℓ on U, and the connecting map of the Kummer sequence of level r in degree one.
			{Name: "inclMaps", Text: "λr:num. λm:num. " +
				"    godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl(r))"},
			{Name: "powMaps", Text: "λr:num. λm:num. " +
				"    godement_complex_map(int_ring, C, X, P, a, U, resU, W, pow(r))"},
			{Name: "scaleMaps", Text: "λm:num. " +
				"    godement_complex_map(int_ring, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        U, " +
				"        resU, " +
				"        W, " +
				"        λV:A. λs:D. U(V).smul(int_of_num(l), s))"},
			{Name: "connecting", Text: "λr:num. " +
				"    coconnecting_hom(«godement»(μ(r), resμ(r), W), " +
				"        «godement»(U, resU, W), " +
				"        «inclMaps»(r), " +
				"        «powMaps»(r), " +
				"        1)"},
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
		l, q *Expr[Nat],
		Pic *Expr[GroupOps[G]],
		Pic0 *Expr[Set[G]],
		deg *Arrow[G, Int],
		Φ *Arrow[kummerClass, G],
		fPic *Arrow[G, G],
		prime, decomposable, conservative, exact, powers, divides, base, divisible, vanishing Fact,
		abelian, endomorphism, degree, degreeOnto, kernel, keepsDegree, divisibleZero, identification Fact,
	) {
		coverage := b.Have(
			"C carries a coverage",
			"coverage(C, J)",
			By(decomposable, At(cech_complex.DecomposableCoverageCoverage, C, J)))
		points := b.Have(
			"the family consists of points",
			"«sitePoints»",
			By(conservative, site_points.ConservativePointsArePoints))
		presheaves := b.Have(
			"U and every level are presheaves of modules",
			"module_site_presheaf(int_ring, C, U, resU) ∧ "+
				"(∀r:num. module_site_presheaf(int_ring, C, μ(r), resμ(r)))",
			By(exact, site.ShortExactSheaf, site.ShortExactSubSheaf, site.ModuleSheafPresheaf))
		unitsComplex := b.Have(
			"the Godement sections of U over W form a cochain complex",
			"cochain_complex(int_ring, «godement»(U, resU, W))",
			By(coverage, points, presheaves, base, godement_complex.GodementComplexes))
		second := func(c *Argument, j *Expr[Nat]) Fact {
			return At(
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
				j,
				Pic,
				Pic0,
				deg,
				Φ,
				fPic)
		}
		levelsHyps := []any{
			prime, decomposable, conservative, exact, powers, base, divisible, vanishing,
			abelian, endomorphism, degree, degreeOnto, kernel, keepsDegree, divisibleZero, identification,
		}
		cyclic := b.Have(
			"every H²(W, μ(j)) is cyclic of order ℓ^j",
			"∀j:num. "+
				"    group_isomorphic(module_additive_group(«cohom»(μ(j), resμ(j), W, 2)), "+
				"        cyclic_power_group(l ^ j, 1))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"KummerSecondLevels at j",
					By(append(levelsHyps, second(c, j))...))
			}))
		tower := b.Conjuncts(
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
		connectingOnto := b.Have(
			"every connecting map of a Kummer sequence is onto H²",
			"∀r:num. "+
				"    image(«connecting»(r), «cohom»(U, resU, W, 1).carrier) = «cohom»(μ(r), resμ(r), W, 2).carrier",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("r")
				c.Show(
					"KummerTorsionCokernel at level r",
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
							c.Term("μ(r)"),
							c.Term("resμ(r)"),
							c.Term("incl(r)"),
							c.Term("pow(r)"),
							W,
							c.TermAs[Nat]("l ^ r"))))
			}))
		ring := b.TermAs[module_record.RingOps[Int]]("int_ring")
		complexOf := func(
			c *Argument,
			text string,
		) *Expr[chain_complex.ComplexOps[Int, sheafCochain]] {
			return c.TermAs[chain_complex.ComplexOps[Int, sheafCochain]](text)
		}
		mapsOf := func(c *Argument, text string) *Expr[Fun2[Nat, sheafCochain, sheafCochain]] {
			return c.TermAs[Fun2[Nat, sheafCochain, sheafCochain]](text)
		}
		bonds := b.Have(
			"the map step induces maps each H² onto the one below",
			"∀j:num. "+
				"    image(«stepMap»(2, j), «cohom»(μ(j + 1), resμ(j + 1), W, 2).carrier) = "+
				"    «cohom»(μ(j), resμ(j), W, 2).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				next := c.TermAs[Nat]("j + 1")
				sequences := c.Have(
					"the Kummer sequences of levels j + 1 and j give short exact sequences of Godement complexes",
					"short_exact_cochain_complexes(int_ring, "+
						"    «godement»(μ(j + 1), resμ(j + 1), W), "+
						"    «godement»(U, resU, W), "+
						"    «godement»(U, resU, W), "+
						"    «inclMaps»(j + 1), "+
						"    «powMaps»(j + 1)) ∧ "+
						"short_exact_cochain_complexes(int_ring, "+
						"    «godement»(μ(j), resμ(j), W), "+
						"    «godement»(U, resU, W), "+
						"    «godement»(U, resU, W), "+
						"    «inclMaps»(j), "+
						"    «powMaps»(j))",
					By(coverage, points, exact, base, sheaf_cohomology.SheafCohomologyLongExact))
				cochainMaps := c.Have(
					"step, ℓ on U and the identity induce cochain maps",
					"cochain_map(int_ring, "+
						"    «godement»(μ(j + 1), resμ(j + 1), W), "+
						"    «godement»(μ(j), resμ(j), W), "+
						"    λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step)) ∧ "+
						"cochain_map(int_ring, «godement»(U, resU, W), «godement»(U, resU, W), «scaleMaps») ∧ "+
						"cochain_map(int_ring, "+
						"    «godement»(U, resU, W), "+
						"    «godement»(U, resU, W), "+
						"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). x)",
					By(
						coverage,
						points,
						presheaves,
						tower[0].At(j),
						int_ring.IntegerRingCarrierUniversal,
						site.ScalingSheafMap,
						base,
						godement_complex.GodementComplexes,
						godement_coefficients.GodementCoefficientMap,
						cochain_complex.CochainMapIdentity))
				stepSquares := func(d *Argument, m *Expr[Nat]) Fact {
					return At(KummerStepSquares, C, J, X, P, a, U, resU, μ, resμ, incl, pow, step, W, l, j, m)
				}
				inclusionSquare := c.Have(
					"the inclusions turn step into ℓ on cochains",
					Statement{
						Binders: "∀m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"x ∈ «godement»(μ(j + 1), resμ(j + 1), W).terms(m)",
						},
						Conclusion: "«scaleMaps»(m, «inclMaps»(j + 1, m, x)) = " +
							"«inclMaps»(j, m, godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step, x))",
					},
					Derive(func(d *Argument) {
						m := d.FixAs[Nat]("m")
						d.Show(
							"KummerStepSquares in degree m",
							By(coverage, points, exact, powers, divides, base, stepSquares(d, m)))
					}))
				powerSquare := c.Have(
					"and pow(j + 1) is pow(j) after ℓ",
					Statement{
						Binders: "∀m:num. ∀y:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"y ∈ «godement»(U, resU, W).terms(m)",
						},
						Conclusion: "«powMaps»(j + 1, m, y) = «powMaps»(j, m, «scaleMaps»(m, y))",
					},
					Derive(func(d *Argument) {
						m := d.FixAs[Nat]("m")
						d.Show(
							"KummerStepSquares in degree m",
							By(coverage, points, exact, powers, divides, base, stepSquares(d, m)))
					}))
				natural := c.Have(
					"after the step, the connecting map of level j + 1 is that of level j",
					Statement{
						Binders: "∀s:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"s ∈ «cohom»(U, resU, W, 1).carrier",
						},
						Conclusion: "«stepMap»(2, j, «connecting»(j + 1, s)) = «connecting»(j, s)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[kummerClass]("s")
						class := d.Assume()
						godementUnits := complexOf(d, "«godement»(U, resU, W)")
						inCohomology := d.Have(
							"s is a class of the complex of U",
							"s ∈ cohomology(«godement»(U, resU, W), 1)",
							By(
								class,
								At(
									sheaf_cohomology.SheafCohomologyDef,
									d.Term("int_ring"),
									C,
									X,
									P,
									a,
									U,
									resU,
									W,
									d.TermAs[Nat]("1")),
								cochain_complex.CohomologyClassCarrier.At(godementUnits, d.TermAs[Nat]("1"))))
						identity := d.Have(
							"the identity of the complex of U induces the identity on its cohomology",
							"cohomology_map(«godement»(U, resU, W), "+
								"    λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). x, "+
								"    1, "+
								"    s) = "+
								"s",
							By(
								unitsComplex,
								inCohomology,
								At(cochain_complex.CohomologyMapIdentity, ring, godementUnits, d.TermAs[Nat]("1"), s)))
						two := d.Have(
							"the degree after one is two",
							"1 + 1 = 2",
							ByArith())
						d.Show(
							"connecting maps commute with maps of short exact sequences, the third map the identity",
							By(
								two,
								inCohomology,
								identity,
								sequences,
								cochainMaps,
								inclusionSquare,
								powerSquare,
								cohomology_long_exact.CoconnectingNaturality.At(
									ring,
									complexOf(d, "«godement»(μ(j + 1), resμ(j + 1), W)"),
									godementUnits,
									godementUnits,
									mapsOf(d, "«inclMaps»(j + 1)"),
									mapsOf(d, "«powMaps»(j + 1)"),
									complexOf(d, "«godement»(μ(j), resμ(j), W)"),
									godementUnits,
									godementUnits,
									mapsOf(d, "«inclMaps»(j)"),
									mapsOf(d, "«powMaps»(j)"),
									mapsOf(d, "λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step)"),
									mapsOf(d, "«scaleMaps»"),
									mapsOf(d, "λm:num. λx:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). x"),
									d.TermAs[Nat]("1"),
									s)))
					}))
				into := c.Have(
					"the bond maps H² of level j + 1 into H² of level j",
					Statement{
						Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"κ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 2).carrier",
						},
						Conclusion: "«stepMap»(2, j, κ) ∈ «cohom»(μ(j), resμ(j), W, 2).carrier",
					},
					By(
						module_homomorphism.HomIn.Read(
							c.Have(
								"the bond is linear from level j + 1 to level j",
								"module_homomorphism(int_ring, "+
									"    «cohom»(μ(j + 1), resμ(j + 1), W, 2), "+
									"    «cohom»(μ(j), resμ(j), W, 2), "+
									"    «stepMap»(2, j))",
								By(tower[1].At(c.TermAs[Nat]("2")), derived_limit.TowerDef))).AsFact()))
				onto := c.Have(
					"every class of H² of level j is the bond of one of level j + 1",
					Statement{
						Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"κ ∈ «cohom»(μ(j), resμ(j), W, 2).carrier",
						},
						Conclusion: "∃ρ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
							"    ρ ∈ «cohom»(μ(j + 1), resμ(j + 1), W, 2).carrier ∧ «stepMap»(2, j, ρ) = κ",
					},
					Derive(func(d *Argument) {
						κ := d.FixAs[kummerClass]("κ")
						class := d.Assume()
						s, ofS := d.ObtainAs[kummerClass](
							"κ is the connecting image of a class s of H¹(W, U)",
							"∃s:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
								"    κ = «connecting»(j, s) ∧ s ∈ «cohom»(U, resU, W, 1).carrier",
							By(
								class,
								connectingOnto.At(j),
								At(
									set_basic.InImage,
									d.Term("«connecting»(j)"),
									d.Term("«cohom»(U, resU, W, 1).carrier"),
									κ)))
						sParts := d.Conjuncts(
							ofS,
							"κ is the connecting image of s",
							"s is a class")
						ontoNext := d.Have(
							"the connecting map of level j + 1 is onto H² of level j + 1",
							"image(«connecting»(j + 1), «cohom»(U, resU, W, 1).carrier) = "+
								"«cohom»(μ(j + 1), resμ(j + 1), W, 2).carrier",
							By(connectingOnto.At(next)))
						member := d.Simplified(
							d.Have(
								"the connecting image of s at level j + 1 is a value of that connecting map",
								"«connecting»(j + 1, s) ∈ image(«connecting»(j + 1), «cohom»(U, resU, W, 1).carrier)",
								Simp(Fwd(set_basic.InImage)),
								Derive(func(e *Argument) {
									e.Take(s)
									e.Show(
										"the image of s itself",
										By(sParts[1]))
								})),
							Fwd(ontoNext))
						d.Take(d.TermAs[kummerClass]("«connecting»(j + 1, s)"))
						d.Show(
							"which the bond sends to the connecting image of s at level j, κ",
							By(member, sParts[0], sParts[1], natural.At(s)))
					}))
				c.Show(
					"so the bond is onto",
					BySets(into, onto))
			}))
		positive := b.Have(
			"ℓ is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		ontoTower := b.Have(
			"the bonds of the tower in degree two are onto",
			"tower_onto(λj:num. «cohom»(μ(j), resμ(j), W, 2), «stepMap»(2))",
			By(bonds, derived_limit.TowerOntoDef))
		basis := b.Have(
			"so the ℓ-adic limit of H² is free of rank one",
			"∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). "+
				"    indexed_module_basis(adic_integer_ring(l), «adic»(2), 1, e)",
			By(
				positive,
				cyclic,
				ontoTower,
				tower[1].At(b.TermAs[Nat]("2")),
				At(
					adic_integers.CyclicTowerLimit,
					l,
					b.Term("λj:num. «cohom»(μ(j), resμ(j), W, 2)"),
					b.Term("«stepMap»(2)"))))
		fixed := b.Have(
			"every compatible automorphism fixes the limit, fixing each level",
			"∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
				"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
				"    (∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). "+
				"        s ∈ «adic»(2).carrier ⇒ "+
				"        (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, s(j))) = s)",
			Derive(func(c *Argument) {
				Θ := c.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
				θ := c.FixAs[Fun2[A, D, D]]("θ")
				β := c.FixAs[Fun[I, I]]("β")
				ν := c.FixAs[Fun3[I, A, Z, Z]]("ν")
				compat := c.Assume()
				s := c.FixAs[Fun[Nat, kummerClass]]("s")
				inLimit := c.Assume()
				coordinates := c.Have(
					"each coordinate of s is a class of its level",
					"∀j:num. s(j) ∈ «cohom»(μ(j), resμ(j), W, 2).carrier",
					By(
						inLimit,
						adic_integers.AdicLimitModuleDef,
						At(
							derived_limit.InverseLimitMembership,
							c.Term("λj:num. «cohom»(μ(j), resμ(j), W, 2)"),
							c.Term("«stepMap»(2)"),
							s)))
				pointwise := c.Have(
					"at each level the automorphism fixes the coordinate",
					"∀j:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, s(j)) = s(j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						levelFixed := d.Conjuncts(
							d.Have(
								"KummerSecondLevels at j",
								"group_isomorphic(module_additive_group(«cohom»(μ(j), resμ(j), W, 2)), "+
									"    cyclic_power_group(l ^ j, 1)) ∧ "+
									"(∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). "+
									"    «compatTowerAuto»(Θ, θ, β, ν) ⇒ "+
									"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
									"        κ ∈ «cohom»(μ(j), resμ(j), W, 2).carrier ⇒ "+
									"        «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 2, κ) = κ))",
								By(append(levelsHyps, second(d, j))...)),
							"H²(W, μ(j)) is cyclic",
							"and fixed by every compatible automorphism")
						d.Show(
							"the coordinate is a class of level j",
							By(compat, coordinates.At(j), levelFixed[1].At(Θ, θ, β, ν, d.TermAs[kummerClass]("s(j)"))))
					}))
				c.Show(
					"so it fixes s",
					Funext(),
					By(pointwise))
			}))
		b.Show(
			"both",
			By(basis, fixed))
	}),
})}
