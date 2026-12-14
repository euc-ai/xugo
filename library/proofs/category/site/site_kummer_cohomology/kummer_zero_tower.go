// kummer_zero_tower.go — the zeroth cohomology of the Kummer tower: cyclic of order ℓ^r at every level,
// the step maps onto, the ℓ-adic limit free of rank one, and a compatible automorphism acting by q.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerZeroLevels — in the Kummer tower 0 → μ(r) → U →[ℓ^r] U → 0 over a
// pointed site, with U(W) ℓ-divisible and μ(r)(W) cyclic of order ℓ^r, the
// zeroth cohomology H⁰(W, μ(r)) is cyclic of order ℓ^r and its ℓ-adic limit
// is free of rank one over the ℓ-adic integers. H⁰(W, μ(r)) is μ(r)(W) through
// the classes of sections (GodementZeroSections), with which the map step
// induces commutes (GodementZeroSectionsNaturality); step maps μ(r + 1)(W) onto
// μ(r)(W), an ℓ-th root in U(W) of a section of μ(r) being a section of
// μ(r + 1); so the levels form a tower of cyclic groups with onto bonds, whose
// limit is free of rank one (CyclicTowerLimit).
var KummerZeroLevels = kummerZeroLevelsThm{family.Add(registry.ProofEntry{
	Name: "KummerZeroLevels",
	Key:  "prop_e4c744938c3e495",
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
			"∀l:num.",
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
			"∀r:num. group_isomorphic(module_additive_group(μ(r, W)), cyclic_power_group(l ^ r, 1))",
		},
		Conclusion: "(∀r:num. " +
			"    group_isomorphic(module_additive_group(«cohom»(μ(r), resμ(r), W, 0)), " +
			"        cyclic_power_group(l ^ r, 1))) ∧ " +
			"(∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adic»(0), 1, e))",
		Abbrev: Abbrev{
			{Name: "stepMap", Text: "λk:num. λj:num. " +
				"    cohomology_map(«godement»(μ(j), resμ(j), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step), " +
				"        k)"},
			{Name: "adic", Text: "λk:num. " +
				"    adic_limit_module(λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k))"},
			// The class in degree zero of a section of μ(r) over W.
			{Name: "sectionClass", Text: "λr:num. " +
				"    godement_section_class(int_ring, C, X, P, a, μ(r), resμ(r), W)"},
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
		l *Expr[Nat],
		prime, coverage, conservative, exact, powers, divides, base, divisible, cyclic Fact,
	) {
		points := b.Have(
			"the family consists of points",
			"«sitePoints»",
			By(conservative, site_points.ConservativePointsArePoints))
		sheaves := b.Have(
			"every level and U are sheaves of modules",
			"(∀r:num. module_site_sheaf(int_ring, C, J, μ(r), resμ(r))) ∧ "+
				"module_site_sheaf(int_ring, C, J, U, resU)",
			By(exact, site.ShortExactSubSheaf, site.ShortExactSheaf))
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
		zeroSections := b.Have(
			"H⁰(W, μ(r)) is μ(r)(W) through the classes of sections",
			"∀r:num. module_isomorphism(int_ring, μ(r, W), «cohom»(μ(r), resμ(r), W, 0), «sectionClass»(r))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("r")
				c.Show(
					"the zeroth Godement cohomology of a sheaf is its sections",
					By(
						coverage,
						conservative,
						sheaves,
						base,
						sheaf_cohomology.GodementZeroSections,
						sheaf_cohomology.SheafCohomologyDef))
			}))
		levels := b.Have(
			"so H⁰(W, μ(r)) is cyclic of order ℓ^r",
			"∀r:num. "+
				"    group_isomorphic(module_additive_group(«cohom»(μ(r), resμ(r), W, 0)), "+
				"        cyclic_power_group(l ^ r, 1))",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				sections := c.TermAs[GroupOps[D]]("module_additive_group(μ(r, W))")
				zero := c.TermAs[GroupOps[kummerClass]]("module_additive_group(«cohom»(μ(r), resμ(r), W, 0))")
				cyclicGroup := c.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l ^ r, 1)")
				groups := c.Have(
					"the additive groups of the sections and of H⁰ are isomorphic",
					"group_isomorphic(module_additive_group(μ(r, W)), "+
						"    module_additive_group(«cohom»(μ(r), resμ(r), W, 0)))",
					By(
						zeroSections.At(r),
						module_homomorphism.IsomorphismAdditiveGroups,
						group_isomorphism.GroupIsomorphicDef.At(sections, zero)))
				c.Show(
					"the sections are cyclic of order ℓ^r",
					By(
						groups,
						cyclic.At(r),
						group_isomorphism.IsomorphicSym.At(sections, zero),
						group_isomorphism.IsomorphicTrans.At(zero, sections, cyclicGroup)))
			}))
		bondsOnto := b.Have(
			"the map step induces maps each H⁰ onto the one below",
			"∀j:num. "+
				"    image(«stepMap»(0, j), «cohom»(μ(j + 1), resμ(j + 1), W, 0).carrier) = "+
				"    «cohom»(μ(j), resμ(j), W, 0).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				next := c.TermAs[Nat]("j + 1")
				lower := c.Conjuncts(
					GroupPremises(base, exact.At(j), At(site.ShortExactAtObjects, c.Term("int_ring"), C, J,
						c.Term("μ(j)"), c.Term("resμ(j)"), U, resU, U, resU, c.Term("incl(j)"), c.Term("pow(j)"), W)),
					"incl(j) is one-to-one over W",
					"with image the kernel of pow(j)")
				upper := c.Conjuncts(
					GroupPremises(base, exact.At(next), At(
						site.ShortExactAtObjects,
						c.Term("int_ring"),
						C,
						J,
						c.Term("μ(j + 1)"),
						c.Term("resμ(j + 1)"),
						U,
						resU,
						U,
						resU,
						c.Term("incl(j + 1)"),
						c.Term("pow(j + 1)"),
						W)),
					"incl(j + 1) is one-to-one over W",
					"with image the kernel of pow(j + 1)")
				levelKernel := c.Unfolded(lower[1], module_homomorphism.ExactAtDef)
				nextKernel := c.Unfolded(upper[1], module_homomorphism.ExactAtDef)
				inclusion := c.Have(
					"incl(j) is linear over W",
					"module_homomorphism(int_ring, μ(j, W), U(W), incl(j, W))",
					By(base, exact, site.ShortExactInclusion, site.SheafMapLinear))
				units := c.Have(
					"the sections of U over W form a module",
					"module_on(int_ring, U(W))",
					By(base, sheaves, site.ModuleSheafPresheaf, site.ModulePresheafModule))
				into := c.Have(
					"step maps μ(j + 1)(W) into μ(j)(W)",
					"∀u:D. u ∈ μ(j + 1, W).carrier ⇒ step(W, u) ∈ μ(j, W).carrier",
					By(base, divides))
				onto := c.Have(
					"every section of μ(j) over W is the step of one of μ(j + 1)",
					"∀t:D. t ∈ μ(j, W).carrier ⇒ (∃u:D. u ∈ μ(j + 1, W).carrier ∧ step(W, u) = t)",
					Derive(func(d *Argument) {
						t := d.FixAs[D]("t")
						section := d.Assume()
						inUnits := d.Have(
							"its inclusion is a section of U",
							"incl(j, W, t) ∈ U(W).carrier",
							By(section, module_homomorphism.HomIn.Read(inclusion).AsFact().At(t)))
						v, root := d.ObtainAs[D](
							"which has an ℓ-th root v in U(W)",
							"∃v:D. v ∈ U(W).carrier ∧ U(W).smul(int_of_num(l), v) = incl(j, W, t)",
							By(inUnits, base, divisible, powers, nat_arith.PowOne.At(l)))
						rootParts := d.Conjuncts(
							root,
							"v is a section of U over W",
							"ℓ · v is incl(j)(t)")
						killedLevel := d.Conjuncts(
							d.Unfolded(
								d.Have(
									"incl(j)(t) lies in the kernel of pow(j)",
									"incl(j, W, t) ∈ group_kernel(U(W).zero, U(W).carrier, pow(j, W))",
									levelKernel.RwRev(),
									By(section, set_basic.InImage)),
								group_homomorphism.GroupKernelDef),
							"incl(j)(t) is a section of U",
							"pow(j) kills it")
						ell := d.TermAs[Int]("int_of_num(l)")
						lj := d.TermAs[Int]("int_of_num(l ^ j)")
						product := d.Have(
							"ℓ^j · ℓ is ℓ^(j + 1) as integers",
							"int_of_num(l ^ j) * int_of_num(l) = int_of_num(l ^ (j + 1))",
							ByArith(
								nat_arith.PowAdd.At(l, j, d.TermAs[Nat]("1")),
								nat_arith.PowOne.At(l),
								int_embed.OfNumMul.At(d.TermAs[Nat]("l ^ j"), l)))
						killed := d.Have(
							"so pow(j + 1) kills v: ℓ^(j + 1) · v = ℓ^j · incl(j)(t)",
							"pow(j + 1, W, v) = U(W).zero",
							By(
								base,
								rootParts[0],
								rootParts[1],
								inUnits,
								powers,
								product,
								killedLevel[1],
								int_ring.IntegerRingCarrierUniversal,
								module.SmulMul.Read(units).AsFact().At(lj, ell, v)))
						inImage := d.Have(
							"so v is the inclusion of a section of μ(j + 1)",
							"v ∈ image(incl(j + 1, W), μ(j + 1, W).carrier)",
							nextKernel.Rw(),
							Unfold(group_homomorphism.GroupKernelDef),
							By(rootParts[0], killed))
						u, uParts := d.ObtainAs[D](
							"v = incl(j + 1)(u) for a section u of μ(j + 1) over W",
							"∃u:D. u ∈ μ(j + 1, W).carrier ∧ v = incl(j + 1, W, u)",
							By(inImage, set_basic.InImage))
						d.Take(u)
						stepIn := d.Conjuncts(
							uParts,
							"u is a section of μ(j + 1) over W",
							"its inclusion is v")
						d.Show(
							"incl(j) is one-to-one and sends step(u) and t both to ℓ · v",
							By(stepIn[0], stepIn[1], base, divides, rootParts[1], section, lower[0], functions.InjectiveOnDef))
					}))
				sectionsOnto := c.Have(
					"so step maps μ(j + 1)(W) onto μ(j)(W)",
					"image(step(W), μ(j + 1, W).carrier) = μ(j, W).carrier",
					BySets(into, onto))
				natural := c.Have(
					"the classes of sections commute with step",
					Statement{
						Binders: "∀u:D.",
						Hypotheses: []string{
							"u ∈ μ(j + 1, W).carrier",
						},
						Conclusion: "«stepMap»(0, j, «sectionClass»(j + 1, u)) = «sectionClass»(j, step(W, u))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[D]("u")
						section := d.Assume()
						d.Show(
							"the zeroth cohomology is natural in maps of sheaves",
							By(
								coverage,
								conservative,
								sheaves,
								tower[0].At(j),
								base,
								section,
								At(
									sheaf_cohomology.GodementZeroSectionsNaturality,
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
									W,
									u)))
					}))
				upperClasses := c.Have(
					"the classes of sections fill H⁰ at level j + 1",
					"image(«sectionClass»(j + 1), μ(j + 1, W).carrier) = «cohom»(μ(j + 1), resμ(j + 1), W, 0).carrier",
					By(zeroSections.At(next), module_homomorphism.ModuleIsomorphismDef))
				lowerClasses := c.Have(
					"and at level j",
					"image(«sectionClass»(j), μ(j, W).carrier) = «cohom»(μ(j), resμ(j), W, 0).carrier",
					By(zeroSections.At(j), module_homomorphism.ModuleIsomorphismDef))
				c.Show(
					"step maps the classes of sections at level j + 1 onto the classes of their steps, all of level j",
					By(
						natural,
						sectionsOnto,
						upperClasses,
						lowerClasses,
						At(
							set_image.ImageSquare,
							c.Term("«sectionClass»(j + 1)"),
							c.Term("«stepMap»(0, j)"),
							c.Term("step(W)"),
							c.Term("«sectionClass»(j)"),
							c.Term("μ(j + 1, W).carrier"))))
			}))
		positive := b.Have(
			"ℓ is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		ontoTower := b.Have(
			"the bonds of the tower in degree zero are onto",
			"tower_onto(λj:num. «cohom»(μ(j), resμ(j), W, 0), «stepMap»(0))",
			By(bondsOnto, derived_limit.TowerOntoDef))
		basis := b.Have(
			"so the ℓ-adic limit of H⁰ is free of rank one",
			"∃e:(num → num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). "+
				"    indexed_module_basis(adic_integer_ring(l), «adic»(0), 1, e)",
			By(
				positive,
				levels,
				ontoTower,
				tower[1].At(b.TermAs[Nat]("0")),
				At(
					adic_integers.CyclicTowerLimit,
					l,
					b.Term("λj:num. «cohom»(μ(j), resμ(j), W, 0)"),
					b.Term("«stepMap»(0)"))))
		b.Show(
			"both",
			By(levels, basis))
	}),
})}

// KummerZeroTransport — an automorphism of the pointed site fixing W,
// transporting every level of the Kummer tower and acting on the sections of
// each level over W as multiplication by q, acts by q on every H⁰(W, μ(r)) and
// by the ℓ-adic integer q on their ℓ-adic limit. A class of H⁰ is the class of
// a section (GodementZeroSections), which the transport sends to the class of
// its image (GodementZeroSectionsTransport), q times the section; on the limit
// it acts coordinate by coordinate, and q acts on the level j, killed by ℓ^j
// (KummerLevelsKilled), as its residue modulo ℓ^j, which is the j-th coordinate
// of the ℓ-adic integer q.
var KummerZeroTransport = kummerZeroTransportThm{family.Add(registry.ProofEntry{
	Name: "KummerZeroTransport",
	Key:  "prop_680b921b5daecbdf",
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
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → D). " +
			"∀β:(I → I). " +
			"∀ν:(I → A → Z → Z).",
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
			"Θ.obj(W) = W",
			"∀r:num. site_transport(int_ring, C, J, μ(r), resμ(r), C, J, μ(r), resμ(r), Θ, θ)",
			"site_points_transport(C, X, P, a, X, P, a, Θ, β, ν)",
			"∀r:num. ∀s:D. s ∈ μ(r, W).carrier ⇒ θ(W, s) = μ(r, W).smul(int_of_num(q), s)",
		},
		Conclusion: "(∀r:num. ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «cohom»(μ(r), resμ(r), W, 0).carrier ⇒ " +
			"    «transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, κ) = " +
			"    «cohom»(μ(r), resμ(r), W, 0).smul(int_of_num(q), κ)) ∧ " +
			"(∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))). " +
			"    s ∈ «adic»(0).carrier ⇒ " +
			"    (λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 0, s(j))) = " +
			"    «adic»(0).smul(integer_map(adic_integer_ring(l), int_of_num(q)), s))",
		Abbrev: Abbrev{
			{Name: "stepMap", Text: "λk:num. λj:num. " +
				"    cohomology_map(«godement»(μ(j), resμ(j), W), " +
				"        λm:num. godement_complex_map(int_ring, C, X, P, a, μ(j), resμ(j), W, step), " +
				"        k)"},
			{Name: "adic", Text: "λk:num. " +
				"    adic_limit_module(λj:num. «cohom»(μ(j), resμ(j), W, k), «stepMap»(k))"},
			{Name: "sectionClass", Text: "λr:num. " +
				"    godement_section_class(int_ring, C, X, P, a, μ(r), resμ(r), W)"},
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
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, D],
		β *Arrow[I, I],
		ν *Expr[Fun3[I, A, Z, Z]],
		prime, coverage, conservative, exact, powers, divides, base, fixes, transports, pointsTransport, actsByQ Fact,
	) {
		points := b.Have(
			"the family consists of points",
			"«sitePoints»",
			By(conservative, site_points.ConservativePointsArePoints))
		sheaves := b.Have(
			"every level is a sheaf of modules",
			"∀r:num. module_site_sheaf(int_ring, C, J, μ(r), resμ(r))",
			By(exact, site.ShortExactSubSheaf))
		levels := b.Have(
			"the transport multiplies every H⁰(W, μ(r)) by q",
			Statement{
				Binders: "∀r:num. ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «cohom»(μ(r), resμ(r), W, 0).carrier",
				},
				Conclusion: "«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, κ) = " +
					"«cohom»(μ(r), resμ(r), W, 0).smul(int_of_num(q), κ)",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("r")
				κ := c.FixAs[kummerClass]("κ")
				class := c.Assume()
				sections := c.Conjuncts(
					c.Unfolded(
						c.Have(
							"H⁰(W, μ(r)) is μ(r)(W) through the classes of sections",
							"module_isomorphism(int_ring, μ(r, W), «cohom»(μ(r), resμ(r), W, 0), «sectionClass»(r))",
							By(
								coverage,
								conservative,
								sheaves,
								base,
								sheaf_cohomology.GodementZeroSections,
								sheaf_cohomology.SheafCohomologyDef)),
						module_homomorphism.ModuleIsomorphismDef),
					"the classes of sections are linear",
					"one-to-one",
					"and fill H⁰")
				s, section := c.ObtainAs[D](
					"κ is the class of a section s over W",
					"∃s:D. s ∈ μ(r, W).carrier ∧ κ = «sectionClass»(r, s)",
					By(
						sections[2],
						class,
						At(
							set_basic.InImage,
							c.Term("«sectionClass»(r)"),
							c.Term("μ(r, W).carrier"),
							κ)))
				sectionParts := c.Conjuncts(
					section,
					"s is a section over W",
					"κ is its class")
				transported := c.Have(
					"the transport sends the class of s to the class of θ(W, s)",
					"«transportAt»(μ(r), resμ(r), Θ, θ, β, ν, W, 0, «sectionClass»(r, s)) = «sectionClass»(r, θ(W, s))",
					By(
						coverage,
						conservative,
						sheaves,
						transports,
						pointsTransport,
						base,
						fixes,
						sectionParts[0],
						At(
							sheaf_cohomology_transport.GodementZeroSectionsTransport,
							c.Term("int_ring"),
							C,
							J,
							X,
							P,
							a,
							c.Term("μ(r)"),
							c.Term("resμ(r)"),
							C,
							J,
							X,
							P,
							a,
							c.Term("μ(r)"),
							c.Term("resμ(r)"),
							Θ,
							θ,
							β,
							ν,
							W,
							s)))
				c.Show(
					"θ(W, s) is q · s, and the class of q · s is q times the class of s",
					By(
						sectionParts[0],
						sectionParts[1],
						transported,
						actsByQ,
						int_ring.IntegerRingCarrierUniversal,
						module_homomorphism.HomSmul.Read(sections[0]).AsFact().At(c.TermAs[Int]("int_of_num(q)"), s)))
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
		positive := b.Have(
			"ℓ is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		zeroLevel := b.Term("λj:num. «cohom»(μ(j), resμ(j), W, 0)")
		zeroStep := b.Term("«stepMap»(0)")
		limit := b.Have(
			"on the ℓ-adic limit the transport is the ℓ-adic integer q",
			Statement{
				Binders: "∀s:(num → set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))).",
				Hypotheses: []string{
					"s ∈ «adic»(0).carrier",
				},
				Conclusion: "(λj:num. «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 0, s(j))) = " +
					"«adic»(0).smul(integer_map(adic_integer_ring(l), int_of_num(q)), s)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[Fun[Nat, kummerClass]]("s")
				inLimit := c.Assume()
				coordinates := c.Have(
					"each coordinate of s is a class of its level",
					"∀j:num. s(j) ∈ «cohom»(μ(j), resμ(j), W, 0).carrier",
					By(
						inLimit,
						adic_integers.AdicLimitModuleDef,
						At(derived_limit.InverseLimitMembership, zeroLevel, zeroStep, s)))
				modules := c.Have(
					"each level is a module",
					"∀j:num. module_on(int_ring, «cohom»(μ(j), resμ(j), W, 0))",
					By(tower[1].At(c.TermAs[Nat]("0")), derived_limit.TowerDef))
				pointwise := c.Have(
					"at each level the transport multiplies by q, which acts "+
						"as its residue modulo ℓ^j, the level being killed by ℓ^j",
					"∀j:num. "+
						"    «transportAt»(μ(j), resμ(j), Θ, θ, β, ν, W, 0, s(j)) = "+
						"    «cohom»(μ(j), resμ(j), W, 0).smul(rem(int_of_num(q), int_pow(int_of_num(l), j)), s(j))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						coordinate := d.TermAs[kummerClass]("s(j)")
						killed := d.Have(
							"ℓ^j kills the coordinate",
							"«cohom»(μ(j), resμ(j), W, 0).smul(int_pow(int_of_num(l), j), s(j)) = "+
								"«cohom»(μ(j), resμ(j), W, 0).zero",
							By(
								coverage,
								points,
								exact,
								powers,
								base,
								coordinates.At(j),
								At(
									KummerLevelsKilled,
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
									W,
									l,
									j,
									d.TermAs[Nat]("0"),
									coordinate)))
						d.Show(
							"q acts on the coordinate as its residue",
							By(
								levels.At(j, coordinate),
								coordinates.At(j),
								killed,
								modules.At(j),
								At(
									adic_integers.IntegerModuleRemainderAction,
									d.Term("«cohom»(μ(j), resμ(j), W, 0)"),
									d.TermAs[Int]("int_of_num(q)"),
									d.TermAs[Int]("int_pow(int_of_num(l), j)"),
									coordinate)))
					}))
				c.Show(
					"the ℓ-adic multiple acts by the residues coordinate by coordinate",
					By(
						pointwise,
						positive,
						adic_integers.AdicLimitModuleDef,
						adic_integers.AdicIntegerMapResidues.At(l)))
			}))
		b.Show(
			"both",
			By(levels, limit))
	}),
})}
