// kummer_cohomology.go — the cohomology of the kernel μ of multiplication by
// n on a sheaf of integer modules, read off the Kummer sequence, equivariantly
// for the site automorphisms that respect it.

package site_kummer_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// A Godement cochain over an object of the site — in each degree a set of trees
// of sections — and a cohomology class, a set of cochains.
type (
	sheafCochain = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]]
	sheafClass   = Set[sheafCochain]
)

// KummerTorsionCokernel — on a pointed site, let 0 → μ → U →[n] U → 0 be a
// Kummer exact sequence whose global sections U(W) are n-divisible, and let
// H^2(W, U) = 0. Then the map the inclusion induces on first cohomology is
// one-to-one onto the n-torsion of H^1(W, U), and the connecting map
// H^1(W, U) → H^2(W, μ) is onto with kernel n·H^1(W, U).
//
// The Kummer sequence is a short exact sequence of the Godement complexes over
// W. In degree zero the map pow induces is onto, H^0(W, U) being the sections
// U(W) through their classes and the sections being n-divisible; so the
// connecting map out of H^0(W, U) is zero and H^1 of the inclusion is
// one-to-one. Its image is the kernel of the map pow induces on H^1(W, U),
// which is multiplication by n. H^2(W, U) vanishing, the connecting map is
// onto H^2(W, μ), and its kernel is the image of multiplication by n.
var KummerTorsionCokernel = kummerTorsionCokernelThm{family.Add(registry.ProofEntry{
	Name: "KummerTorsionCokernel",
	Key:  "prop_79e246fc80b4a868",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:(A → module_ops(int, D)). " +
			"∀resU:(M → D → D). " +
			"∀μ:(A → module_ops(int, D)). " +
			"∀resμ:(M → D → D). " +
			"∀incl:(A → D → D). " +
			"∀pow:(A → D → D). " +
			"∀W:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(int_ring, C, J, μ, resμ, U, resU, U, resU, incl, pow)",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(V, s) = U(V).smul(int_of_num(n), s)",
			"W ∈ C.objects",
			"∀s:D. s ∈ U(W).carrier ⇒ (∃t:D. t ∈ U(W).carrier ∧ pow(W, t) = s)",
			"«cohom»(U, resU, W, 2).carrier = {«cohom»(U, resU, W, 2).zero}",
		},
		Conclusion: "injective_on(«cohom»(μ, resμ, W, 1).carrier, «inclOnFirst») ∧ " +
			"image(«inclOnFirst», «cohom»(μ, resμ, W, 1).carrier) = " +
			"{κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) | " +
			"    κ ∈ «cohom»(U, resU, W, 1).carrier ∧ " +
			"    «cohom»(U, resU, W, 1).smul(int_of_num(n), κ) = «cohom»(U, resU, W, 1).zero} ∧ " +
			"image(«connecting», «cohom»(U, resU, W, 1).carrier) = «cohom»(μ, resμ, W, 2).carrier ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «cohom»(U, resU, W, 1).carrier ⇒ " +
			"    («connecting»(κ) = «cohom»(μ, resμ, W, 2).zero ⇔ " +
			"        (∃ρ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"            ρ ∈ «cohom»(U, resU, W, 1).carrier ∧ " +
			"            κ = «cohom»(U, resU, W, 1).smul(int_of_num(n), ρ))))",
		Abbrev: Abbrev{
			// The maps the inclusion and the n-th power induce on the Godement complexes over W, the
			// first on cohomology in degree one, and the connecting map from degree one into degree two.
			{Name: "inclMaps", Text: "λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl)"},
			{Name: "powMaps", Text: "λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, pow)"},
			{Name: "inclOnFirst", Text: "cohomology_map(«godement»(U, resU, W), «inclMaps», 1)"},
			{Name: "connecting", Text: "coconnecting_hom(«godement»(μ, resμ, W), " +
				"    «godement»(U, resU, W), " +
				"    «inclMaps», " +
				"    «powMaps», " +
				"    1)"},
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
		μ *Arrow[A, ModuleOps[Int, D]],
		resμ *Arrow2[M, D, D],
		incl, pow *Arrow2[A, D, D],
		W *Expr[A],
		n *Expr[Nat],
		coverage, conservative, sequence, powIsScalar, inW, divisible, noSecond Fact,
	) {
		sheafU := site.ShortExactSheaf.Read(sequence)
		points := site_points.ConservativePointsArePoints.Read(conservative)
		intRing := b.TermAs[module_record.RingOps[Int]]("int_ring")
		zero, one, two := b.TermAs[Nat]("0"), b.TermAs[Nat]("1"), b.TermAs[Nat]("2")
		godementU := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]]("«godement»(U, resU, W)")

		kummer := b.Have(
			"the Kummer sequence gives a short exact sequence of the Godement complexes over W",
			"short_exact_cochain_complexes(int_ring, "+
				"    «godement»(μ, resμ, W), "+
				"    «godement»(U, resU, W), "+
				"    «godement»(U, resU, W), "+
				"    «inclMaps», "+
				"    «powMaps»)",
			By(inW, sequence, coverage, points, sheaf_cohomology.SheafCohomologyLongExact))

		// Degree zero.
		sections := b.Have(
			"the sections over W are H⁰(W, U), through their classes",
			"module_isomorphism(int_ring, "+
				"    U(W), "+
				"    cohomology_module(«godement»(U, resU, W), 0), "+
				"    godement_section_class(int_ring, C, X, P, a, U, resU, W))",
			By(inW, conservative, sheafU, coverage, sheaf_cohomology.GodementZeroSections))
		classes := b.Conjuncts(
			b.Unfolded(sections, module_homomorphism.ModuleIsomorphismDef),
			"taking classes is linear",
			"one-to-one",
			"and onto H⁰(W, U)")
		sectionClass := b.TermAs[Fun[D, sheafClass]](
			"godement_section_class(int_ring, C, X, P, a, U, resU, W)")
		zerothClasses := cochain_complex.CohomologyClassCarrier.At(godementU, zero)
		onto := b.Have(
			"pow induces a map onto H⁰(W, U)",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ cohomology(«godement»(U, resU, W), 0)",
				},
				Conclusion: "∃τ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"    τ ∈ cohomology(«godement»(U, resU, W), 0) ∧ " +
					"    cohomology_map(«godement»(U, resU, W), «powMaps», 0, τ) = κ",
			},
			Derive(func(c *Argument) {
				κ := c.FixAs[sheafClass]("κ")
				κIn := c.Assume()
				s, sFacts := c.ObtainAs[D](
					"κ is the class of a section s over W",
					"∃s:D. s ∈ U(W).carrier ∧ godement_section_class(int_ring, C, X, P, a, U, resU, W, s) = κ",
					By(
						κIn,
						classes[2],
						zerothClasses,
						set_basic.InImage.At(sectionClass, c.TermAs[Set[D]]("U(W).carrier"), κ)))
				t, tFacts := c.UnpackAs[D](GroupPremises(sFacts, divisible.At(s)), "t")
				c.Take(c.Term("godement_section_class(int_ring, C, X, P, a, U, resU, W, t)"))
				c.Show(
					"the class of t lies in H⁰(W, U), and pow carries it to the class of pow(W, t) = s, which is κ",
					By(
						tFacts,
						sFacts,
						zerothClasses,
						module_homomorphism.HomIn.Read(classes[0]).AsFact().At(t),
						inW,
						conservative,
						sheafU,
						coverage,
						site.ShortExactProjection.Read(sequence),
						sheaf_cohomology.GodementZeroSectionsNaturality.At(
							intRing, C, J, X, P, a, U, resU, U, resU, pow, W, t)))
			}))

		exactAtZero := b.Simplified(
			cohomology_long_exact.CoLongExactQuotient.Read(kummer).At(zero),
			Fwd(module_homomorphism.ExactAtElementwise))
		vanishing := b.Have(
			"the connecting map out of H⁰(W, U) is zero",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ cohomology(«godement»(U, resU, W), 0)",
				},
				Conclusion: "coconnecting_hom(«godement»(μ, resμ, W), " +
					"    «godement»(U, resU, W), " +
					"    «inclMaps», " +
					"    «powMaps», " +
					"    0, " +
					"    κ) = " +
					"coboundaries(«godement»(μ, resμ, W), 1)",
			},
			Derive(func(c *Argument) {
				κ := c.FixAs[sheafClass]("κ")
				κIn := c.Assume()
				_, τFacts := c.UnpackAs[sheafClass](GroupPremises(κIn, onto.At(κ)), "τ")
				τParts := c.Conjuncts(
					τFacts,
					"τ is a class of H⁰(W, U)",
					"which pow carries to κ")
				c.Show(
					"κ is reached by pow, so the connecting map kills it",
					τParts[1].RwRev(),
					By(τParts[0], exactAtZero))
			}))

		// Degree one.
		scaling := b.Have(
			"on H¹(W, U) the map pow induces is multiplication by n",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «cohom»(U, resU, W, 1).carrier",
				},
				Conclusion: "cohomology_map(«godement»(U, resU, W), «powMaps», 1, κ) = " +
					"«cohom»(U, resU, W, 1).smul(int_of_num(n), κ)",
			},
			By(
				powIsScalar,
				inW,
				coverage,
				points,
				site.ModuleSheafPresheaf.Read(sheafU),
				int_ring.IntegerRingCarrierUniversal,
				sheaf_cohomology.SheafCohomologyScaling.Inst(
					TypeBinder.BindB[Int](),
					TypeBinder.BindA[A](),
					TypeBinder.BindM[M](),
					TypeBinder.BindI[I](),
					TypeBinder.BindZ[Z](),
					TypeBinder.BindD[D]()).At(
					intRing, C, J, X, P, a, U, resU, pow, b.TermAs[Int]("int_of_num(n)"), W, one)))

		b.Do(SplitConjAll(
			Case(
				"the connecting map out of H⁰(W, U) being zero, H¹ of the inclusion is one-to-one",
				Derive(func(c *Argument) {
					linear := c.Have(
						"H¹ of the inclusion is linear",
						"module_homomorphism(int_ring, "+
							"    cohomology_module(«godement»(μ, resμ, W), 1), "+
							"    cohomology_module(«godement»(U, resU, W), 1), "+
							"    «inclOnFirst»)",
						By(
							cohomology_long_exact.ShortExactCochainMiddleComplex.Read(kummer),
							cohomology_long_exact.ShortExactCochainInclusionMap.Read(kummer),
							cochain_complex.CohomologyMapHom.Read(
								cohomology_long_exact.ShortExactCochainSubComplex.Read(kummer)).At(
								godementU,
								c.TermAs[Fun2[Nat, sheafCochain, sheafCochain]]("«inclMaps»"),
								one)))
					exact := c.Have(
						"what H¹ of the inclusion kills comes from H⁰(W, U) by the connecting map",
						"exact_at(cohomology_module(«godement»(U, resU, W), 1).zero, "+
							"    cohomology(«godement»(U, resU, W), 0), "+
							"    cohomology_module(«godement»(μ, resμ, W), 1).carrier, "+
							"    coconnecting_hom(«godement»(μ, resμ, W), «godement»(U, resU, W), «inclMaps», «powMaps», 0), "+
							"    «inclOnFirst»)",
						Simp(Fwd(cochain_complex.CohomologyClassCarrier)),
						By(cohomology_long_exact.CoLongExactSub.Read(kummer).At(zero)))
					c.Show(
						"a linear map is one-to-one when the map exact before it is zero",
						Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
						By(
							vanishing,
							linear,
							exact,
							module_homomorphism.ExactAfterZeroInjective.At(
								intRing,
								c.TermAs[ModuleOps[Int, sheafClass]]("cohomology_module(«godement»(μ, resμ, W), 1)"),
								c.TermAs[ModuleOps[Int, sheafClass]]("cohomology_module(«godement»(U, resU, W), 1)"),
								c.TermAs[Set[sheafClass]]("cohomology(«godement»(U, resU, W), 0)"),
								c.TermAs[Fun[sheafClass, sheafClass]](
									"coconnecting_hom(«godement»(μ, resμ, W), «godement»(U, resU, W), «inclMaps», «powMaps», 0)"),
								c.TermAs[Fun[sheafClass, sheafClass]]("«inclOnFirst»"))))
				})),
			Case(
				"its image is the kernel of the map pow induces on H¹(W, U), the n-torsion",
				Derive(func(c *Argument) {
					kernel := c.Have(
						"the image of H¹ of the inclusion is the kernel of the map pow induces on H¹(W, U)",
						"image(«inclOnFirst», «cohom»(μ, resμ, W, 1).carrier) = "+
							"group_kernel(«cohom»(U, resU, W, 1).zero, "+
							"    «cohom»(U, resU, W, 1).carrier, "+
							"    cohomology_map(«godement»(U, resU, W), «powMaps», 1))",
						Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
						By(cohomology_long_exact.CoLongExactMiddle.Read(kummer).At(one), module_homomorphism.ExactAtDef))
					torsion := c.Have(
						"a class of H¹(W, U) comes from H¹(W, μ) exactly when n kills it",
						"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
							"    κ ∈ image(«inclOnFirst», «cohom»(μ, resμ, W, 1).carrier) ⇔ "+
							"    κ ∈ «cohom»(U, resU, W, 1).carrier ∧ "+
							"    «cohom»(U, resU, W, 1).smul(int_of_num(n), κ) = «cohom»(U, resU, W, 1).zero",
						By(kernel, scaling, group_homomorphism.InKernel))
					c.Show(
						"the two sets have the same members",
						By(torsion, set_basic.Extension))
				})),
			Case(
				"H²(W, U) vanishing, the connecting map is onto H²(W, μ)",
				Derive(func(c *Argument) {
					exactTwo := c.Have(
						"the Godement complex of U over W is exact in degree two",
						"cochain_exact_at(«godement»(U, resU, W), 2)",
						By(
							noSecond,
							cochain_complex.CochainExactAtDef,
							coverage,
							points,
							site.ModuleSheafPresheaf.Read(sheafU),
							inW,
							At(sheaf_cohomology.SheafCohomologyTrivialIffExact, intRing, C, J, X, P, a, U, resU, W, two)))
					c.Show(
						"the connecting map out of H¹(W, U) is onto H²(W, μ)",
						Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
						By(exactTwo, cohomology_long_exact.CoconnectingOnto.Read(kummer).At(one)))
				})),
			Case(
				"the connecting map kills exactly the n-th multiples in H¹(W, U)",
				Derive(func(c *Argument) {
					multiples := c.Have(
						"the map pow induces on H¹(W, U) reaches exactly the n-th multiples",
						"image(cohomology_map(«godement»(U, resU, W), «powMaps», 1), «cohom»(U, resU, W, 1).carrier) = "+
							"image(«cohom»(U, resU, W, 1).smul(int_of_num(n)), «cohom»(U, resU, W, 1).carrier)",
						By(scaling, set_image.ImageCongruence))
					kernel := c.Have(
						"the kernel of the connecting map out of H¹(W, U) is what pow reaches",
						"image(cohomology_map(«godement»(U, resU, W), «powMaps», 1), «cohom»(U, resU, W, 1).carrier) = "+
							"group_kernel(«cohom»(μ, resμ, W, 2).zero, «cohom»(U, resU, W, 1).carrier, «connecting»)",
						Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
						By(cohomology_long_exact.CoLongExactQuotient.Read(kummer).At(one), module_homomorphism.ExactAtDef))
					carrierU := c.TermAs[Set[sheafClass]]("«cohom»(U, resU, W, 1).carrier")
					κ := c.FixAs[sheafClass]("κ")
					κIn := c.Assume()
					c.Show(
						"κ lies in that kernel exactly when it is an n-th multiple",
						By(
							multiples,
							kernel,
							κIn,
							group_homomorphism.InKernel.At(
								c.TermAs[sheafClass]("«cohom»(μ, resμ, W, 2).zero"),
								carrierU,
								c.TermAs[Fun[sheafClass, sheafClass]]("«connecting»"),
								κ),
							set_basic.InImage.At(
								c.TermAs[Fun[sheafClass, sheafClass]]("«cohom»(U, resU, W, 1).smul(int_of_num(n))"),
								carrierU,
								κ)))
				}))))
	}),
})}

// SiteKummerCohomology — on a pointed site, let U be a sheaf of integer
// modules with H^i(W, U) = 0 for i ≥ 2, H^1(W, U) ≅ Pic via Φ, and a Kummer
// exact sequence 0 → μ → U →[n] U → 0 whose global sections U(W) are
// n-divisible. Then H^0(W, μ) ≅ μ(W), H^1(W, μ) ≅ Pic[n], H^2(W, μ) is Pic
// modulo n-th powers, and H^i(W, μ) = 0 for i ≥ 3; the identifications in
// degrees one and two are compatible with every site automorphism preserving
// the data whose action on H^1(W, U) Φ carries to a given endomorphism fPic
// of Pic.
//
// H^0(W, μ) is μ(W) through the section classes (GodementZeroSections). By
// KummerTorsionCokernel, H^1 of the inclusion is one-to-one onto the n-torsion
// of H^1(W, U), and Φ after it is an isomorphism onto Pic[n]
// (tate_module.IntegerModuleTorsionIsomorphism); the connecting map is onto H^2(W, μ) with
// kernel n·H^1(W, U), so it identifies H^2(W, μ) with Pic modulo n-th powers,
// δ(x) going to the coset of Φ(x) (tate_module.IntegerModuleCokernelIsomorphism). A
// compatible automorphism commutes with H^1 of the inclusion and with the
// connecting map (sheaf_cohomology_transport.TransportLongExact), and Φ
// carries its action on H^1(W, U) to fPic, which is therefore onto Pic and
// keeps the n-th powers; so both isomorphisms are equivariant. From degree
// three on, H^i(W, μ) sits between H^{i-1}(W, U) = 0 and H^i(W, U) = 0
// (SubcomplexVanishing).
var SiteKummerCohomology = siteKummerCohomologyThm{family.Add(registry.ProofEntry{
	Name: "SiteKummerCohomology",
	Key:  "prop_2f76f360ad29f3ab",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:(A → module_ops(int, D)). " +
			"∀resU:(M → D → D). " +
			"∀μ:(A → module_ops(int, D)). " +
			"∀resμ:(M → D → D). " +
			"∀incl:(A → D → D). " +
			"∀pow:(A → D → D). " +
			"∀W:A. " +
			"∀n:num. " +
			"∀Pic:group_ops(G). " +
			"∀Φ:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). " +
			"∀fPic:(G → G).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(int_ring, C, J, μ, resμ, U, resU, U, resU, incl, pow)",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ pow(V, s) = U(V).smul(int_of_num(n), s)",
			"W ∈ C.objects",
			"∀s:D. s ∈ U(W).carrier ⇒ (∃t:D. t ∈ U(W).carrier ∧ pow(W, t) = s)",
			"∀i:num. 2 ≤ i ⇒ «cohom»(U, resU, W, i).carrier = {«cohom»(U, resU, W, i).zero}",
			"abelian_group_on(Pic)",
			"group_homomorphism(Pic, Pic, fPic)",
			"module_isomorphism(int_ring, «cohom»(U, resU, W, 1), group_integer_module(Pic), Φ)",
		},
		Conclusion: "group_isomorphic(module_additive_group(«cohom»(μ, resμ, W, 0)), " +
			"    module_additive_group(μ(W))) ∧ " +
			"(∃ψ₁:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → G). " +
			"    group_isomorphism(module_additive_group(«cohom»(μ, resμ, W, 1)), " +
			"        restrict_group(Pic, group_torsion(Pic, n)), " +
			"        ψ₁) ∧ " +
			"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"        «compatAuto»(Θ, θ, β, ν) ⇒ " +
			"        (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"            κ ∈ «cohom»(μ, resμ, W, 1).carrier ⇒ " +
			"            ψ₁(«transportAt»(μ, resμ, Θ, θ, β, ν, W, 1, κ)) = fPic(ψ₁(κ))))) ∧ " +
			"(∃ψ₂:(set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → set(G)). " +
			"    module_isomorphism(int_ring, " +
			"        «cohom»(μ, resμ, W, 2), " +
			"        group_integer_module(quotient_group(Pic, «picPowers»)), " +
			"        ψ₂) ∧ " +
			"    (∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z). " +
			"        «compatAuto»(Θ, θ, β, ν) ⇒ " +
			"        (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"            κ ∈ «cohom»(μ, resμ, W, 2).carrier ⇒ " +
			"            ψ₂(«transportAt»(μ, resμ, Θ, θ, β, ν, W, 2, κ)) = image(fPic, ψ₂(κ))))) ∧ " +
			"(∀i:num. 3 ≤ i ⇒ «cohom»(μ, resμ, W, i).carrier = {«cohom»(μ, resμ, W, i).zero})",
		Abbrev: Abbrev{
			{Name: "picPowers", Text: "image(λx:G. monoid_pow(Pic.mul, Pic.one, x, n), Pic.carrier)"},
			// A compatible automorphism: it fixes W, transports U, μ and the points, commutes
			// with incl and pow, and Φ carries its action on H¹(W, U) to fPic.
			{Name: "compatAuto", Text: "λΘ:functor_ops(A, M, A, M). " +
				"λθ:(A → D → D). " +
				"λβ:(I → I). " +
				"λν:(I → A → Z → Z). " +
				"    Θ.obj(W) = W ∧ " +
				"    site_transport(int_ring, C, J, U, resU, C, J, U, resU, Θ, θ) ∧ " +
				"    site_transport(int_ring, C, J, μ, resμ, C, J, μ, resμ, Θ, θ) ∧ " +
				"    site_points_transport(C, X, P, a, X, P, a, Θ, β, ν) ∧ " +
				"    (∀V:A. ∀s:D. " +
				"        V ∈ C.objects ∧ s ∈ μ(V).carrier ⇒ θ(V, incl(V, s)) = incl(Θ.obj(V), θ(V, s))) ∧ " +
				"    (∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ U(V).carrier ⇒ θ(V, pow(V, s)) = pow(Θ.obj(V), θ(V, s))) ∧ " +
				"    (∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"        κ ∈ «cohom»(U, resU, W, 1).carrier ⇒ " +
				"        Φ(«transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ)) = fPic(Φ(κ)))"},
			// The maps the inclusion and the n-th power induce on the Godement complexes over W, the
			// first on cohomology in degree one, and the connecting map from degree one into degree two.
			{Name: "inclMaps", Text: "λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, incl)"},
			{Name: "powMaps", Text: "λm:num. godement_complex_map(int_ring, C, X, P, a, U, resU, W, pow)"},
			{Name: "inclOnFirst", Text: "cohomology_map(«godement»(U, resU, W), «inclMaps», 1)"},
			{Name: "connecting", Text: "coconnecting_hom(«godement»(μ, resμ, W), " +
				"    «godement»(U, resU, W), " +
				"    «inclMaps», " +
				"    «powMaps», " +
				"    1)"},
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
		μ *Arrow[A, ModuleOps[Int, D]],
		resμ *Arrow2[M, D, D],
		incl, pow *Arrow2[A, D, D],
		W *Expr[A],
		n *Expr[Nat],
		Pic *Expr[GroupOps[G]],
		Φ *Arrow[sheafClass, G],
		fPic *Arrow[G, G],
		decomposable, conservative, sequence, powIsScalar, inW, divisible, vanishing Fact,
		abelian, endomorphism, identification Fact,
	) {
		coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		sheafU := site.ShortExactSheaf.Read(sequence)
		sheafμ := site.ShortExactSubSheaf.Read(sequence)
		points := site_points.ConservativePointsArePoints.Read(conservative)
		intRing := b.TermAs[module_record.RingOps[Int]]("int_ring")
		one, two := b.TermAs[Nat]("1"), b.TermAs[Nat]("2")
		godementU := b.TermAs[chain_complex.ComplexOps[Int, sheafCochain]]("«godement»(U, resU, W)")

		// The Kummer sequence at W, and what KummerTorsionCokernel reads off it.
		kummer := b.Have(
			"the Kummer sequence gives a short exact sequence of the Godement complexes over W",
			"short_exact_cochain_complexes(int_ring, "+
				"    «godement»(μ, resμ, W), "+
				"    «godement»(U, resU, W), "+
				"    «godement»(U, resU, W), "+
				"    «inclMaps», "+
				"    «powMaps»)",
			By(inW, sequence, coverage, points, sheaf_cohomology.SheafCohomologyLongExact))
		middle := cohomology_long_exact.ShortExactCochainMiddleComplex.Read(kummer)
		sub := cohomology_long_exact.ShortExactCochainSubComplex.Read(kummer)
		kummerFacts := b.Conjuncts(
			GroupPremises(
				coverage,
				conservative,
				sequence,
				powIsScalar,
				inW,
				divisible,
				vanishing.At(two),
				KummerTorsionCokernel.At(C, J, X, P, a, U, resU, μ, resμ, incl, pow, W, n)),
			"H¹ of the inclusion is one-to-one",
			"onto the n-torsion of H¹(W, U)",
			"the connecting map is onto H²(W, μ)",
			"and kills exactly the n-th multiples")
		phi := b.Conjuncts(
			b.Unfolded(identification, module_homomorphism.ModuleIsomorphismDef),
			"Φ is linear",
			"one-to-one",
			"and onto Pic")

		// Degree zero: the sections of μ over W.
		sections := b.Have(
			"the sections of μ over W are H⁰(W, μ), through their classes",
			"module_isomorphism(int_ring, "+
				"    μ(W), "+
				"    «cohom»(μ, resμ, W, 0), "+
				"    godement_section_class(int_ring, C, X, P, a, μ, resμ, W))",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(inW, conservative, sheafμ, coverage, sheaf_cohomology.GodementZeroSections))
		sectionsμ := b.TermAs[ModuleOps[Int, D]]("μ(W)")
		zerothμ := b.TermAs[ModuleOps[Int, sheafClass]]("«cohom»(μ, resμ, W, 0)")
		zerothGroups := b.Have(
			"so the additive groups of H⁰(W, μ) and of the sections are isomorphic",
			"group_isomorphism(module_additive_group(«cohom»(μ, resμ, W, 0)), "+
				"    module_additive_group(μ(W)), "+
				"    inverse_on(μ(W).carrier, godement_section_class(int_ring, C, X, P, a, μ, resμ, W)))",
			By(
				sections,
				module_homomorphism.IsomorphismInverse.At(
					intRing,
					sectionsμ,
					zerothμ,
					b.TermAs[Fun[D, sheafClass]]("godement_section_class(int_ring, C, X, P, a, μ, resμ, W)")),
				module_homomorphism.IsomorphismAdditiveGroups.At(
					intRing,
					zerothμ,
					sectionsμ,
					b.TermAs[Fun[sheafClass, D]](
						"inverse_on(μ(W).carrier, godement_section_class(int_ring, C, X, P, a, μ, resμ, W))"))))

		// Degree one: Φ after H¹ of the inclusion.
		inclusionLinear := b.Have(
			"H¹ of the inclusion is linear",
			"module_homomorphism(int_ring, «cohom»(μ, resμ, W, 1), «cohom»(U, resU, W, 1), «inclOnFirst»)",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(
				middle,
				cohomology_long_exact.ShortExactCochainInclusionMap.Read(kummer),
				cochain_complex.CohomologyMapHom.Read(sub).At(
					godementU,
					b.TermAs[Fun2[Nat, sheafCochain, sheafCochain]]("«inclMaps»"),
					one)))
		firstU := b.TermAs[ModuleOps[Int, sheafClass]]("«cohom»(U, resU, W, 1)")
		firstIsomorphism := b.Have(
			"so Φ after it is an isomorphism of H¹(W, μ) onto the n-torsion of Pic",
			"group_isomorphism(module_additive_group(«cohom»(μ, resμ, W, 1)), "+
				"    restrict_group(Pic, group_torsion(Pic, n)), "+
				"    Φ ∘ «inclOnFirst»)",
			By(
				inclusionLinear,
				kummerFacts[0],
				kummerFacts[1],
				identification,
				tate_module.IntegerModuleTorsionIsomorphism.At(
					b.TermAs[ModuleOps[Int, sheafClass]]("«cohom»(μ, resμ, W, 1)"),
					firstU,
					Pic,
					b.TermAs[Fun[sheafClass, sheafClass]]("«inclOnFirst»"),
					Φ,
					n)))

		// Degree two: the connecting map modulo n-th powers.
		connectingLinear := b.Have(
			"the connecting map is linear",
			"module_homomorphism(int_ring, «cohom»(U, resU, W, 1), «cohom»(μ, resμ, W, 2), «connecting»)",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(cohomology_long_exact.CoconnectingHom.Read(kummer).At(one)))
		connecting := b.TermAs[Fun[sheafClass, sheafClass]]("«connecting»")
		ψ2, factors := b.UnpackAs[Fun[sheafClass, Set[G]]](
			GroupPremises(
				connectingLinear,
				kummerFacts[2],
				kummerFacts[3],
				identification,
				tate_module.IntegerModuleCokernelIsomorphism.At(
					firstU,
					b.TermAs[ModuleOps[Int, sheafClass]]("«cohom»(μ, resμ, W, 2)"),
					Pic,
					connecting,
					Φ,
					n)),
			"ψ₂")
		second := b.Conjuncts(
			factors,
			"ψ₂ is an isomorphism of H²(W, μ) onto Pic modulo n-th powers",
			"ψ₂ takes the connecting image of a class to the coset of Φ of it")
		powers := b.TermAs[Set[G]]("«picPowers»")
		power := b.TermAs[Fun[G, G]]("λx:G. monoid_pow(Pic.mul, Pic.one, x, n)")
		powersSubgroup := b.Have(
			"the n-th powers are a subgroup of Pic",
			"subgroup(Pic, «picPowers»)",
			By(
				group_homomorphism.PowerHomomorphism.Read(abelian).At(n),
				group_homomorphism.ImageSubgroup.At(Pic, Pic, power)))

		// A compatible automorphism acts on the long exact sequence at W.
		compatibility := []string{
			"Θ fixes W",
			"θ transports U",
			"and μ",
			"Θ transports the points",
			"θ commutes with the inclusion",
			"and with pow",
			"Φ carries the transport on H¹(W, U) to fPic",
		}
		actionParts := []string{
			"the transport commutes with H¹ of the inclusion",
			"on H¹(W, U) it keeps the classes, Φ carries it to fPic and it commutes with the connecting map",
			"fPic maps Pic onto itself",
		}
		carrierU := b.TermAs[Set[sheafClass]]("«cohom»(U, resU, W, 1).carrier")
		picCarrier := b.TermAs[Set[G]]("Pic.carrier")
		actions := b.Have(
			"a compatible transport commutes with H¹ of the inclusion and with the "+
				"connecting map, Φ carries it to fPic, and fPic maps Pic onto itself",
			Statement{
				Binders: "∀Θ:functor_ops(A, M, A, M). ∀θ:(A → D → D). ∀β:(I → I). ∀ν:(I → A → Z → Z).",
				Hypotheses: []string{
					"«compatAuto»(Θ, θ, β, ν)",
				},
				Conclusion: "(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"    κ ∈ «cohom»(μ, resμ, W, 1).carrier ⇒ " +
					"    «transportAt»(U, resU, Θ, θ, β, ν, W, 1, «inclOnFirst»(κ)) = " +
					"    «inclOnFirst»(«transportAt»(μ, resμ, Θ, θ, β, ν, W, 1, κ))) ∧ " +
					"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"    κ ∈ «cohom»(U, resU, W, 1).carrier ⇒ " +
					"    «transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ) ∈ «cohom»(U, resU, W, 1).carrier ∧ " +
					"    Φ(«transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ)) = fPic(Φ(κ)) ∧ " +
					"    «transportAt»(μ, resμ, Θ, θ, β, ν, W, 2, «connecting»(κ)) = " +
					"    «connecting»(«transportAt»(U, resU, Θ, θ, β, ν, W, 1, κ))) ∧ " +
					"image(fPic, Pic.carrier) = Pic.carrier",
			},
			Derive(func(c *Argument) {
				Θ := c.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
				θ := c.FixAs[Fun2[A, D, D]]("θ")
				β := c.FixAs[Fun[I, I]]("β")
				ν := c.FixAs[Fun3[I, A, Z, Z]]("ν")
				compatible := c.Conjuncts(
					c.Assume(),
					compatibility...)
				// The conditions go to TransportLongExact in its hypothesis order, the transport of U
				// serving both F and F''.
				moves := c.Conjuncts(
					GroupPremises(
						decomposable,
						conservative,
						sequence,
						inW,
						compatible[0],
						compatible[2],
						compatible[1],
						compatible[3],
						compatible[4],
						compatible[5],
						At(
							sheaf_cohomology_transport.TransportLongExact,
							intRing,
							C,
							J,
							X,
							P,
							a,
							μ,
							resμ,
							U,
							resU,
							U,
							resU,
							incl,
							pow,
							W,
							Θ,
							θ,
							β,
							ν,
							one)),
					"the transport is an automorphism of H¹(W, U)",
					"it commutes with H¹ of the inclusion",
					"and with the connecting map")
				automorphism := c.Conjuncts(
					c.Unfolded(moves[0], module_homomorphism.ModuleIsomorphismDef),
					"the transport is linear on H¹(W, U)",
					"one-to-one",
					"and onto")
				transport := c.TermAs[Fun[sheafClass, sheafClass]]("«transportAt»(U, resU, Θ, θ, β, ν, W, 1)")
				c.Do(SplitConjAll(
					Case(
						actionParts[0],
						By(moves[1])),
					Case(
						actionParts[1],
						Derive(func(d *Argument) {
							κ := d.FixAs[sheafClass]("κ")
							κIn := d.Assume()
							d.Show(
								"the transport is linear on H¹(W, U), so it keeps κ there",
								By(
									κIn,
									module_homomorphism.HomIn.Read(automorphism[0]).AsFact().At(κ),
									compatible[6].At(κ),
									moves[2].At(κ)))
						})),
					Case(
						actionParts[2],
						Derive(func(d *Argument) {
							reached := d.Have(
								"each member of Pic is fPic of a member",
								"∀y:G. y ∈ Pic.carrier ⇒ y ∈ image(fPic, Pic.carrier)",
								Derive(func(e *Argument) {
									y := e.FixAs[G]("y")
									yIn := e.Assume()
									κ, ofClass := e.ObtainAs[sheafClass](
										"y is Φ of a class κ of H¹(W, U)",
										"∃κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
											"    κ ∈ «cohom»(U, resU, W, 1).carrier ∧ Φ(κ) = y",
										By(yIn, phi[2], set_basic.InImage.At(Φ, carrierU, y)))
									_, ofTransport := e.ObtainAs[sheafClass](
										"κ is the transport of a class ρ, the transport being onto",
										"∃ρ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
											"    ρ ∈ «cohom»(U, resU, W, 1).carrier ∧ «transportAt»(U, resU, Θ, θ, β, ν, W, 1, ρ) = κ",
										By(ofClass, automorphism[2], set_basic.InImage.At(transport, carrierU, κ)))
									e.Show(
										"so y is fPic of Φ(ρ)",
										By(
											ofClass,
											ofTransport,
											compatible[6],
											module_homomorphism.HomIn.Read(phi[0]),
											tate_module.GroupIntegerModuleDef,
											set_basic.InImage.At(fPic, picCarrier, y)))
								}))
							imageOfPic := d.TermAs[Set[G]]("image(fPic, Pic.carrier)")
							into := d.Have(
								"fPic maps Pic into itself, being a homomorphism",
								"image(fPic, Pic.carrier) ⊆ Pic.carrier",
								By(
									endomorphism,
									group_homomorphism.GroupHomomorphism,
									set_image.ImageSubsetIff.At(fPic, picCarrier, picCarrier)))
							d.Show(
								"so onto it",
								By(
									into,
									reached,
									set_basic.SubsetDef.At(picCarrier, imageOfPic),
									set_order.SubsetAntisym.At(imageOfPic, picCarrier)))
						}))))
			}))

		b.Do(SplitConjAll(
			Case(
				"H⁰(W, μ) is the sections of μ over W",
				By(
					zerothGroups,
					group_isomorphism.GroupIsomorphicDef.At(
						b.TermAs[GroupOps[sheafClass]]("module_additive_group(«cohom»(μ, resμ, W, 0))"),
						b.TermAs[GroupOps[D]]("module_additive_group(μ(W))")))),
			Case(
				"ψ₁, Φ after H¹ of the inclusion, identifies H¹(W, μ) with the n-torsion of Pic, equivariantly",
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Fun[sheafClass, G]]("Φ ∘ «inclOnFirst»"))
					c.Do(SplitConj(
						Case(
							"ψ₁ is an isomorphism onto the n-torsion",
							By(firstIsomorphism)),
						Case(
							"ψ₁ carries each compatible transport to fPic",
							Derive(func(d *Argument) {
								Θ := d.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
								θ := d.FixAs[Fun2[A, D, D]]("θ")
								β := d.FixAs[Fun[I, I]]("β")
								ν := d.FixAs[Fun3[I, A, Z, Z]]("ν")
								acts := d.Conjuncts(
									GroupPremises(d.Assume(), actions.At(Θ, θ, β, ν)),
									actionParts...)
								κ := d.FixAs[sheafClass]("κ")
								κIn := d.Assume()
								d.Show(
									"the transport commutes with H¹ of the inclusion, and Φ carries it to fPic",
									By(
										κIn,
										acts[0].At(κ),
										module_homomorphism.HomIn.Read(inclusionLinear).AsFact().At(κ),
										acts[1].At(d.TermAs[sheafClass]("«inclOnFirst»(κ)")),
										functions.ComposeApply.At(Φ, d.TermAs[Fun[sheafClass, sheafClass]]("«inclOnFirst»"))))
							}))))
				})),
			Case(
				"ψ₂ identifies H²(W, μ) with Pic modulo n-th powers, equivariantly",
				Derive(func(c *Argument) {
					c.Take(ψ2)
					c.Do(SplitConj(
						Case(
							"ψ₂ is an isomorphism",
							By(second[0])),
						Case(
							"ψ₂ carries each compatible transport to the image under fPic",
							Derive(func(d *Argument) {
								Θ := d.FixAs[category.FunctorOps[A, M, A, M]]("Θ")
								θ := d.FixAs[Fun2[A, D, D]]("θ")
								β := d.FixAs[Fun[I, I]]("β")
								ν := d.FixAs[Fun3[I, A, Z, Z]]("ν")
								acts := d.Conjuncts(
									GroupPremises(d.Assume(), actions.At(Θ, θ, β, ν)),
									actionParts...)
								powersKept := d.Have(
									"so fPic carries the n-th powers onto themselves",
									"image(fPic, «picPowers») = «picPowers»",
									By(
										acts[2],
										endomorphism,
										group_homomorphism.ImagePowers.At(Pic, Pic, fPic, n),
										set_image.SimpleImage.At(power, picCarrier)))
								κ := d.FixAs[sheafClass]("κ")
								κIn := d.Assume()
								x, lift := d.ObtainAs[sheafClass](
									"κ is the connecting image of a class x of H¹(W, U)",
									"∃x:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
										"    x ∈ «cohom»(U, resU, W, 1).carrier ∧ «connecting»(x) = κ",
									By(κIn, kummerFacts[2], set_basic.InImage.At(connecting, carrierU, κ)))
								lifted := d.Conjuncts(
									lift,
									"x is a class of H¹(W, U)",
									"whose connecting image is κ")
								atX := d.Conjuncts(
									GroupPremises(lifted[0], acts[1].At(x)),
									"the transport of x is a class of H¹(W, U)",
									"Φ carries it to fPic(Φ(x))",
									"and the transport commutes with the connecting map at x")
								phiX := d.TermAs[G]("Φ(x)")
								inPic := d.Have(
									"Φ(x) lies in Pic",
									"Φ(x) ∈ Pic.carrier",
									By(lifted[0], module_homomorphism.HomIn.Read(phi[0]), tate_module.GroupIntegerModuleDef))
								cosetImage := d.Have(
									"fPic carries the coset of Φ(x) to the coset of fPic(Φ(x))",
									"image(fPic, left_coset(Pic.mul, Φ(x), «picPowers»)) = "+
										"left_coset(Pic.mul, fPic(Φ(x)), «picPowers»)",
									By(
										inPic,
										powersKept,
										endomorphism,
										group.SubgroupSubset.At(Pic, powers),
										powersSubgroup,
										quotient_group.ImageLeftCoset.At(Pic, Pic, fPic, powers, phiX)))
								transportedClass := d.Have(
									"ψ₂ of the transport of κ is the coset of fPic(Φ(x))",
									"ψ₂(«transportAt»(μ, resμ, Θ, θ, β, ν, W, 2, «connecting»(x))) = "+
										"left_coset(Pic.mul, fPic(Φ(x)), «picPowers»)",
									By(
										atX[0],
										atX[1],
										atX[2],
										second[1].At(d.TermAs[sheafClass]("«transportAt»(U, resU, Θ, θ, β, ν, W, 1, x)"))))
								class := d.Have(
									"ψ₂(κ) is the coset of Φ(x)",
									"ψ₂(«connecting»(x)) = left_coset(Pic.mul, Φ(x), «picPowers»)",
									By(lifted[0], second[1].At(x)))
								d.Show(
									"so both sides are the coset of fPic(Φ(x))",
									lifted[1].RwRev(),
									By(transportedClass, class, cosetImage))
							}))))
				})),
			Case(
				"from degree three on, H^i(W, μ) sits between H^{i-1}(W, U) = 0 and H^i(W, U) = 0",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					three := c.Assume()
					m, mDef := c.LetAs[Nat]("m", "i - 1")
					degree := c.Have(
						"i is m + 1 with m at least two",
						"i = m + 1 ∧ 2 ≤ m ∧ 2 ≤ m + 1",
						ByArith(three, mDef))
					next := c.TermAs[Nat]("m + 1")
					below := c.Have(
						"the Godement complex of U is exact in degree m",
						"cocycles(«godement»(U, resU, W), m) = coboundaries(«godement»(U, resU, W), m)",
						By(
							degree,
							vanishing.At(m),
							coverage,
							points,
							site.ModuleSheafPresheaf.Read(sheafU),
							inW,
							At(sheaf_cohomology.SheafCohomologyTrivialIffExact, intRing, C, J, X, P, a, U, resU, W, m)))
					at := c.Have(
						"and in degree m + 1",
						"cocycles(«godement»(U, resU, W), m + 1) = coboundaries(«godement»(U, resU, W), m + 1)",
						By(
							degree,
							vanishing.At(next),
							coverage,
							points,
							site.ModuleSheafPresheaf.Read(sheafU),
							inW,
							At(sheaf_cohomology.SheafCohomologyTrivialIffExact, intRing, C, J, X, P, a, U, resU, W, next)))
					exactμ := c.Have(
						"so the Godement complex of μ is exact in degree m + 1",
						"cocycles(«godement»(μ, resμ, W), m + 1) = coboundaries(«godement»(μ, resμ, W), m + 1)",
						By(
							below,
							at,
							c.Unfolded(
								cohomology_long_exact.SubcomplexVanishing.Read(kummer).At(m),
								cochain_complex.CochainExactAtDef)))
					c.Show(
						"and H^i(W, μ) vanishes",
						By(
							degree,
							exactμ,
							coverage,
							points,
							site.ModuleSheafPresheaf.Read(sheafμ),
							inW,
							At(sheaf_cohomology.SheafCohomologyTrivialIffExact, intRing, C, J, X, P, a, μ, resμ, W, i)))
				}))))
	}),
})}
