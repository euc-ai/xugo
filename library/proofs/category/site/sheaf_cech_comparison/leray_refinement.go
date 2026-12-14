package sheaf_cech_comparison

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LerayComparisonRefinement — refinement between two covers satisfying
// Leray's hypothesis preserves the comparison. In degree zero both covers
// read the same section, and in positive degree refinement commutes with
// the Čech tower on a section of the cycle sheaf.
var LerayComparisonRefinement = lerayComparisonRefinementThm{family.Add(registry.ProofEntry{
	Name: "LerayComparisonRefinement",
	Key:  "prop_6b2f06688440d1",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀k:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"site_refinement(C, S, T, ρ)",
			"«acyclicOverlaps»(S)",
			"«acyclicOverlaps»(T)",
			"c ∈ cohomology(«lerayCechF», k)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    F, " +
			"    res, " +
			"    U, " +
			"    T, " +
			"    k, " +
			"    cohomology_map(«refiningCech», «refineCochains», k, c)) = " +
			"leray_comparison(R, C, X, P, a, F, res, U, S, k, c)",
		Abbrev: Abbrev{
			{Name: "refiningCech", Text: "site_cech_complex(R, C, F, res, T)"},
			{Name: "refineCochains", Text: "λn:num. site_cech_refinement(C, F, T, ρ)"},
			{Name: "coarseAugmentation", Text: "site_cech_augmentation(C, F, res, S, s)"},
			{Name: "fineAugmentation", Text: "site_cech_augmentation(C, F, res, T, s)"},
			{Name: "refinedZ", Text: "λk:num. " +
				"    site_cech_complex(R, C, «godementCycleSheaf»(k), «godementRestriction»(k), T)"},
			{Name: "refinedG", Text: "λk:num. " +
				"    site_cech_complex(R, C, «godementTerm»(k), «godementRestriction»(k), T)"},
			{Name: "refinedIncl", Text: "λk m:num. site_cech_map(C, «godementTerm»(k), T, «include»)"},
			{Name: "refinedProj", Text: "λk m:num. " +
				"    site_cech_map(C, «godementCycleSheaf»(k + 1), T, «godementDifferential»(k))"},
			{Name: "refinedUnit", Text: "λm:num. " +
				"    site_cech_map(C, «godementTerm»(0), T, godement_unit(R, C, X, P, a, F, res))"},
			{Name: "refinedTower", Text: "λn:num. " +
				"    coconnecting_tower(«refiningCech», " +
				"        «refinedZ», " +
				"        «refinedG», " +
				"        «refinedIncl», " +
				"        «refinedProj», " +
				"        «refinedUnit», " +
				"        n, " +
				"        0)"},
			{Name: "refinementOnZ", Text: "λk m:num. site_cech_refinement(C, «godementCycleSheaf»(k), T, ρ)"},
			{Name: "refinementOnG", Text: "λk m:num. site_cech_refinement(C, «godementTerm»(k), T, ρ)"},
			{Name: "refinedZClass", Text: "λk:num. " +
				"    cech_section_class(R, C, «godementCycleSheaf»(k), «godementRestriction»(k), T)"},
			{Name: "refinedLift", Text: "λk:num. «refinedTower»(k) ∘ «refinedZClass»(k + 1)"},
		},
	}, buildLerayComparisonRefinement),
	Reading: "The refinement map goes from the Čech complex of S to that of " +
		"T. Both covers have acyclic overlap components for F, so the comparison " +
		"on each cover is independent of the section chosen to represent a class.",
})}

func buildLerayComparisonRefinement(ctx *Script, headline string) *GoalStackNode {
	refineSection := lerayRefinementOfSectionClass(ctx)
	refineTower := lerayRefinementOfTowerValue(ctx, refineSection)
	refineZero := lerayRefinementInDegreeZero(ctx, refineSection)
	refinePositive := lerayRefinementInPositiveDegree(ctx, refineTower)
	return ctx.Theorem(headline, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]], k *Expr[Nat], c *Expr[Set[cechCochain[D]]],
		decomposable, points, sheaf, object, coarse, fine, refines, coarseAcyclic, fineAcyclic, class Fact,
	) {
		b.Cases(b.TermAs[Bool]("k = 0"))
		b.When(
			"in degree zero the comparison is read on sections of F over U",
			func(d *Argument, zero Fact) {
				coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
				classZero := d.Have(
					"the input is a degree-zero Čech class",
					"c ∈ cohomology(«lerayCechF», 0)",
					By(Normalized, zero, class))
				d.Show(
					"the finer and coarser covers read the same section",
					Simp(Fwd(zero)),
					By(
						coverage,
						sheaf,
						object,
						coarse,
						fine,
						refines,
						classZero,
						At(refineZero, R, C, J, X, P, a, F, res, U, S, T, ρ, c)))
			})
		b.Otherwise(
			"in positive degree the comparison is read on sections of the cycle sheaf",
			func(d *Argument, nonzero Fact) {
				n, successor := d.UnpackAs[Nat](GroupPremises(nonzero, nat_arith.NonzeroIsSucc.At(k)), "n")
				classNext := d.Have(
					"the input is a Čech class of degree n + 1",
					"c ∈ cohomology(«lerayCechF», n + 1)",
					By(Normalized, successor, class))
				d.Show(
					"the refined class and the source class give the same Godement value",
					Simp(Fwd(successor)),
					By(
						decomposable,
						points,
						sheaf,
						object,
						coarse,
						fine,
						refines,
						coarseAcyclic,
						fineAcyclic,
						classNext,
						At(refinePositive, R, C, J, X, P, a, F, res, U, S, T, ρ, n, c)))
			})
	})
}

func lerayRefinementOfSectionClass(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"site_refinement(C, S, T, ρ)",
			"s ∈ F(U).carrier",
		},
		Conclusion: "cohomology_map(«refiningCech», " +
			"    «refineCochains», " +
			"    0, " +
			"    cech_section_class(R, C, F, res, S, s)) = " +
			"cech_section_class(R, C, F, res, T, s)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]], s *Expr[D],
		coverage, presheaf, object, coarseCover, fineCover, refines, member Fact,
	) {
		coveringArrows := site.CoverageArrows.Read(coverage)
		coarse := b.Have(
			"the coarser cover consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(object, coarseCover, coveringArrows))
		fine := b.Have(
			"the finer cover consists of morphisms",
			"T ⊆ C.morphisms",
			BySets(object, fineCover, coveringArrows))
		targets := b.Have(
			"the arrows of the coarser cover end at U",
			"∀f:M. f ∈ S ⇒ C.target(f) = U",
			By(object, coarseCover, coveringArrows))
		augmented := b.TermAs[cechCochain[D]]("«coarseAugmentation»")
		cocycle := b.Have(
			"the augmentation of the section is a zero cocycle",
			"«coarseAugmentation» ∈ cocycles(«lerayCechF», 0)",
			By(
				presheaf,
				coarse,
				targets,
				member,
				cech_complex.CechAugmentationCocycle.At(R, C, F, res, U, S, s)))
		term := b.Have(
			"the augmentation is therefore a degree-zero cochain",
			"«coarseAugmentation» ∈ site_cech_terms(C, F, res, S, 0)",
			By(cocycle, cech_complex.CechCocycleTerms.At(R, C, F, res, S, b.Ctx().Nat(0), augmented)))
		augmentation := b.Have(
			"refinement carries the augmentation of s to its augmentation on the finer cover",
			"site_cech_refinement(C, F, T, ρ, «coarseAugmentation») = «fineAugmentation»",
			By(
				site.CoverageCategory.Read(coverage),
				coarse,
				fine,
				refines,
				term,
				first_cech.CechRefinementAugmentation.At(C, F, res, S, T, ρ, s)))
		source := b.Have(
			"the Čech cochains of the coarser cover form a complex",
			"cochain_complex(R, «lerayCechF»)",
			By(presheaf, coarse, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		target := b.Have(
			"the Čech cochains of the finer cover form a complex",
			"cochain_complex(R, «refiningCech»)",
			By(presheaf, fine, cech_complex.SiteCechComplex.At(R, C, F, res, T)))
		refinement := b.Have(
			"refinement is a cochain map",
			"cochain_map(R, «lerayCechF», «refiningCech», «refineCochains»)",
			By(
				presheaf,
				coarse,
				fine,
				refines,
				cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, ρ)))
		classes := b.Have(
			"the class of the augmentation maps to the class of its refinement",
			"cohomology_map(«refiningCech», "+
				"    «refineCochains», "+
				"    0, "+
				"    coset_map(«lerayCechF».add, coboundaries(«lerayCechF», 0), «coarseAugmentation»)) = "+
				"coset_map(«refiningCech».add, "+
				"    coboundaries(«refiningCech», 0), "+
				"    «refineCochains»(0, «coarseAugmentation»))",
			By(
				source,
				target,
				refinement,
				cocycle,
				cochain_complex.DegreeZeroClassImage.At(
					R,
					b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«lerayCechF»"),
					b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«refiningCech»"),
					b.TermAs[Fun2[Nat, cechCochain[D], cechCochain[D]]]("«refineCochains»"),
					augmented)))
		b.Show(
			"the section class on the finer cover is the refinement of the section class on the coarser cover",
			Simp(Fwd(cech_complex.CechSectionClassDef), Fwd(functions.ComposeApply)),
			By(classes, augmentation))
	})
}

func lerayRefinementOfTowerValue(ctx *Script, refineSection *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"site_refinement(C, S, T, ρ)",
			"«acyclicOverlaps»(S)",
			"«acyclicOverlaps»(T)",
			"s ∈ «godementCycleSheaf»(n + 1, U).carrier",
		},
		Conclusion: "cohomology_map(«refiningCech», " +
			"    «refineCochains», " +
			"    n + 1, " +
			"    «lerayCechTower»(n, «cechZClass»(n + 1, s))) = " +
			"«refinedTower»(n, «refinedZClass»(n + 1, s))",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U *Expr[A], S, T *Expr[Set[M]], ρ *Arrow[M, Prod[M, M]], n *Expr[Nat], s *Expr[treeClass],
		decomposable, points, sheaf, object, coarseCover, fineCover, refines, coarseAcyclic, fineAcyclic, cycle Fact,
	) {
		type treeCochain = cechCochain[treeClass]
		type treeComplex = chain_complex.ComplexOps[B, treeCochain]
		type treeCochainMap = Fun3[Nat, Nat, treeCochain, treeCochain]
		coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		category := site.CoverageCategory.Read(coverage)
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		coveringArrows := site.CoverageArrows.Read(coverage)
		coarseArrows := b.Have(
			"the coarser cover consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(object, coarseCover, coveringArrows))
		fineArrows := b.Have(
			"the finer cover consists of morphisms",
			"T ⊆ C.morphisms",
			BySets(object, fineCover, coveringArrows))
		sourceRows := b.Conjuncts(
			GroupPremises(decomposable, points, sheaf, object, coarseCover, coarseAcyclic,
				lerayCechRows.At(R, C, J, X, P, a, F, res, U, S)),
			"the coarser cover gives short exact Čech rows",
			"its augmentation row is short exact",
			"the Čech complexes of its resolution terms are acyclic in positive degrees")
		targetRows := b.Conjuncts(
			GroupPremises(decomposable, points, sheaf, object, fineCover, fineAcyclic,
				lerayCechRows.At(R, C, J, X, P, a, F, res, U, T)),
			"the finer cover gives short exact Čech rows",
			"its augmentation row is short exact",
			"the Čech complexes of its resolution terms are acyclic in positive degrees")
		coefficientMap := b.Have(
			"refinement acts on the Čech complexes of F",
			"cochain_map(R, «lerayCechF», «refiningCech», «refineCochains»)",
			By(
				presheaf,
				coarseArrows,
				fineArrows,
				refines,
				cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, ρ)))
		cycleMaps := b.Have(
			"refinement acts on the Čech complexes of the cycle sheaves",
			"∀k:num. 0 < k ⇒ cochain_map(R, «lerayCechZ»(k), «refinedZ»(k), «refinementOnZ»(k))",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Assume()
				row := c.Have(
					"the resolution row at k is short exact as sheaves",
					"site_short_exact(R, "+
						"    C, "+
						"    J, "+
						"    «godementCycleSheaf»(k), "+
						"    «godementRestriction»(k), "+
						"    «godementTerm»(k), "+
						"    «godementRestriction»(k), "+
						"    «godementCycleSheaf»(k + 1), "+
						"    «godementRestriction»(k + 1), "+
						"    «include», "+
						"    «godementDifferential»(k))",
					By(
						coverage,
						points,
						presheaf,
						At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, a, F, res, k)))
				cyclePresheaf := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(row))
				c.Show(
					"apply refinement to the cycle presheaf",
					By(
						cyclePresheaf,
						coarseArrows,
						fineArrows,
						refines,
						cech_refinement.CechRefinementCochainMap.At(
							R,
							C,
							c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
							c.TermAs[treeRestriction]("«godementRestriction»(k)"),
							S,
							T,
							ρ)))
			}))
		termMaps := b.Have(
			"refinement acts on the Čech complexes of the resolution terms",
			"∀k:num. cochain_map(R, «lerayCechG»(k), «refinedG»(k), «refinementOnG»(k))",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				row := c.Have(
					"the resolution row at k is short exact as sheaves",
					"site_short_exact(R, "+
						"    C, "+
						"    J, "+
						"    «godementCycleSheaf»(k), "+
						"    «godementRestriction»(k), "+
						"    «godementTerm»(k), "+
						"    «godementRestriction»(k), "+
						"    «godementCycleSheaf»(k + 1), "+
						"    «godementRestriction»(k + 1), "+
						"    «include», "+
						"    «godementDifferential»(k))",
					By(
						coverage,
						points,
						presheaf,
						At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, a, F, res, k)))
				termPresheaf := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row))
				c.Show(
					"apply refinement to the term presheaf",
					By(
						termPresheaf,
						coarseArrows,
						fineArrows,
						refines,
						cech_refinement.CechRefinementCochainMap.At(
							R,
							C,
							c.TermAs[sheafOfTrees]("«godementTerm»(k)"),
							c.TermAs[treeRestriction]("«godementRestriction»(k)"),
							S,
							T,
							ρ)))
			}))
		inclusions := b.Have(
			"refinement commutes with the inclusion of each cycle sheaf",
			Statement{
				Binders: "∀k m:num. " +
					"∀x:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"0 < k",
					"x ∈ «lerayCechZ»(k).terms(m)",
				},
				Conclusion: "«refinementOnG»(k, m, «lerayCechIncl»(k, m, x)) = " +
					"«refinedIncl»(k, m, «refinementOnZ»(k, m, x))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				c.FixAs[Nat]("m")
				x := c.FixAs[treeCochain]("x")
				c.Show(
					"the coefficient map induced by the inclusion commutes with refinement",
					By(
						category,
						coarseArrows,
						refines,
						first_cech.CechMapRefinement.At(
							C, c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"), c.TermAs[sheafOfTrees]("«godementTerm»(k)"),
							S, T, ρ, c.TermAs[treeMap]("«include»"), x)))
			}))
		projections := b.Have(
			"refinement commutes with the projection of each resolution term",
			Statement{
				Binders: "∀k m:num. " +
					"∀y:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"y ∈ «lerayCechG»(k).terms(m)",
				},
				Conclusion: "«refinementOnZ»(k + 1, m, «lerayCechProj»(k, m, y)) = " +
					"«refinedProj»(k, m, «refinementOnG»(k, m, y))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				c.FixAs[Nat]("m")
				y := c.FixAs[treeCochain]("y")
				c.Show(
					"the coefficient map induced by the differential commutes with refinement",
					By(
						category,
						coarseArrows,
						refines,
						first_cech.CechMapRefinement.At(
							C,
							c.TermAs[sheafOfTrees]("«godementTerm»(k)"),
							c.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
							S,
							T,
							ρ,
							c.TermAs[treeMap]("«godementDifferential»(k)"),
							y)))
			}))
		unit := b.Have(
			"refinement commutes with the augmentation of the resolution",
			Statement{
				Binders: "∀m:num. ∀x:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"x ∈ «lerayCechF».terms(m)",
				},
				Conclusion: "«refinementOnG»(0, m, «lerayCechUnit»(m, x)) = " +
					"«refinedUnit»(m, «refineCochains»(m, x))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("m")
				x := c.FixAs[cechCochain[D]]("x")
				c.Show(
					"the coefficient map induced by the unit commutes with refinement",
					By(
						category,
						coarseArrows,
						refines,
						first_cech.CechMapRefinement.At(
							C, F, c.TermAs[sheafOfTrees]("«godementTerm»(0)"), S, T, ρ,
							c.TermAs[Fun2[A, D, treeClass]]("godement_unit(R, C, X, P, a, F, res)"), x)))
			}))
		next := b.TermAs[Nat]("n + 1")
		cycleRow := b.Have(
			"the resolution row at n + 1 identifies the initial cycle sheaf",
			"site_short_exact(R, "+
				"    C, "+
				"    J, "+
				"    «godementCycleSheaf»(n + 1), "+
				"    «godementRestriction»(n + 1), "+
				"    «godementTerm»(n + 1), "+
				"    «godementRestriction»(n + 1), "+
				"    «godementCycleSheaf»(n + 1 + 1), "+
				"    «godementRestriction»(n + 1 + 1), "+
				"    «include», "+
				"    «godementDifferential»(n + 1))",
			By(
				coverage,
				points,
				presheaf,
				At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, a, F, res, next)))
		cycleSheaf := site.ShortExactSubSheaf.Read(cycleRow)
		Z, restrict :=
			b.TermAs[sheafOfTrees]("«godementCycleSheaf»(n + 1)"),
			b.TermAs[treeRestriction]("«godementRestriction»(n + 1)")
		zero, itsClass := b.Ctx().Nat(0), b.TermAs[Set[treeCochain]]("«cechZClass»(n + 1, s)")
		cycleComplex := b.TermAs[treeComplex]("«lerayCechZ»(n + 1)")
		classMap := b.TermAs[Fun[treeClass, Set[treeCochain]]]("«cechZClass»(n + 1)")
		classIso := b.Have(
			"sections of the initial cycle sheaf give all the degree-zero Čech classes",
			"module_isomorphism(R, "+
				"    «godementCycleSheaf»(n + 1, U), "+
				"    cohomology_module(«lerayCechZ»(n + 1), 0), "+
				"    «cechZClass»(n + 1))",
			By(
				coverage,
				cycleSheaf,
				object,
				coarseCover,
				cech_complex.CechZeroSections.At(R, C, J, Z, restrict, U, S)))
		classLinear := b.Have(
			"the class map is linear on the sections of the cycle sheaf",
			"module_homomorphism(R, "+
				"    «godementCycleSheaf»(n + 1, U), "+
				"    cohomology_module(«lerayCechZ»(n + 1), 0), "+
				"    «cechZClass»(n + 1))",
			By(
				classIso,
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)"),
					b.TermAs[ModuleOps[B, Set[treeCochain]]]("cohomology_module(«lerayCechZ»(n + 1), 0)"),
					classMap)))
		inClass := b.Have(
			"the class of s belongs to the source cohomology",
			"«cechZClass»(n + 1, s) ∈ cohomology(«lerayCechZ»(n + 1), 0)",
			By(
				cycle,
				module_homomorphism.HomIn.Read(classLinear).AsFact().At(s),
				cochain_complex.CohomologyClassCarrier.At(cycleComplex, zero)))
		refinedClass := b.Have(
			"refinement carries the class of s to its class on the finer cover",
			"cohomology_map(«refinedZ»(n + 1), «refinementOnZ»(n + 1), 0, «cechZClass»(n + 1, s)) = "+
				"«refinedZClass»(n + 1, s)",
			By(
				coverage,
				site.ModuleSheafPresheaf.Read(cycleSheaf),
				object,
				coarseCover,
				fineCover,
				refines,
				cycle,
				At(ctx.AtTypeVars(
					refineSection,
					TypeBinder.BindA[A](),
					TypeBinder.BindB[B](),
					TypeBinder.BindD[treeClass](),
					TypeBinder.BindM[M]()), R, C, J, Z, restrict, U, S, T, ρ, s)))
		positiveSource := b.Have(
			"the coarser Čech rows in positive degrees are short exact",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"0 < k",
				},
				Conclusion: "short_exact_cochain_complexes(R, " +
					"    «lerayCechZ»(k), " +
					"    «lerayCechG»(k), " +
					"    «lerayCechZ»(k + 1), " +
					"    «lerayCechIncl»(k), " +
					"    «lerayCechProj»(k))",
			},
			By(sourceRows[0]))
		positiveTarget := b.Have(
			"the finer Čech rows in positive degrees are short exact",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"0 < k",
				},
				Conclusion: "short_exact_cochain_complexes(R, " +
					"    «refinedZ»(k), " +
					"    «refinedG»(k), " +
					"    «refinedZ»(k + 1), " +
					"    «refinedIncl»(k), " +
					"    «refinedProj»(k))",
			},
			By(targetRows[0]))
		refinementMap := b.Have(
			"refinement gives a morphism from the coarser Čech tower to the finer one",
			"cochain_tower_map(R, "+
				"    «lerayCechF», "+
				"    «lerayCechZ», "+
				"    «lerayCechG», "+
				"    «lerayCechIncl», "+
				"    «lerayCechProj», "+
				"    «lerayCechUnit», "+
				"    «refiningCech», "+
				"    «refinedZ», "+
				"    «refinedG», "+
				"    «refinedIncl», "+
				"    «refinedProj», "+
				"    «refinedUnit», "+
				"    «refineCochains», "+
				"    «refinementOnZ», "+
				"    «refinementOnG»)",
			Simp(Fwd(cohomology_long_exact.CochainTowerMapDef)),
			By(coefficientMap, cycleMaps, termMaps, inclusions, projections, unit))
		natural := b.Have(
			"the Čech connecting towers commute with the maps induced by refinement",
			"cohomology_map(«refiningCech», "+
				"    «refineCochains», "+
				"    n + 1, "+
				"    «lerayCechTower»(n, «cechZClass»(n + 1, s))) = "+
				"«refinedTower»(n, "+
				"    cohomology_map(«refinedZ»(n + 1), «refinementOnZ»(n + 1), 0, «cechZClass»(n + 1, s)))",
			By(
				positiveSource,
				sourceRows[1],
				positiveTarget,
				targetRows[1],
				inClass,
				cohomology_long_exact.CoconnectingTowerNaturality.Read(refinementMap).At(n, itsClass)))
		b.Show(
			"the initial class on each cover comes from the same section of the cycle sheaf",
			By(natural, refinedClass))
	})
}

func lerayRefinementInDegreeZero(
	ctx *Script,
	refineSection *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"site_refinement(C, S, T, ρ)",
			"c ∈ cohomology(«lerayCechF», 0)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    F, " +
			"    res, " +
			"    U, " +
			"    T, " +
			"    0, " +
			"    cohomology_map(«refiningCech», «refineCochains», 0, c)) = " +
			"leray_comparison(R, C, X, P, a, F, res, U, S, 0, c)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U *Expr[A], S, T *Expr[Set[M]], ρ *Arrow[M, Prod[M, M]], c *Expr[Set[cechCochain[D]]],
		coverage, sheaf, object, coarse, fine, refines, class Fact,
	) {
		s, representative := b.UnpackAs[D](GroupPremises(coverage, sheaf, object, coarse, class,
			lerayOrdinarySectionPreimage.At(R, C, J, F, res, U, S, c)), "s")
		rep := b.Conjuncts(
			representative,
			"s is a section over U",
			"its class on the coarser cover is c")
		refinedClass := b.Have(
			"refinement gives the class of the same section on the finer cover",
			"cohomology_map(«refiningCech», «refineCochains», 0, cech_section_class(R, C, F, res, S, s)) = "+
				"cech_section_class(R, C, F, res, T, s)",
			By(
				coverage,
				site.ModuleSheafPresheaf.Read(sheaf),
				object,
				coarse,
				fine,
				refines,
				rep[0],
				At(refineSection, R, C, J, F, res, U, S, T, ρ, s)))
		coarseValue := b.Have(
			"the coarser cover gives the Godement class of s",
			"leray_comparison(R, C, X, P, a, F, res, U, S, 0, cech_section_class(R, C, F, res, S, s)) = "+
				"godement_section_class(R, C, X, P, a, F, res, U, s)",
			By(
				coverage,
				sheaf,
				object,
				coarse,
				rep[0],
				leraySectionEvaluation.At(R, C, J, X, P, a, F, res, U, S, s)))
		fineValue := b.Have(
			"the finer cover gives that same Godement class",
			"leray_comparison(R, C, X, P, a, F, res, U, T, 0, cech_section_class(R, C, F, res, T, s)) = "+
				"godement_section_class(R, C, X, P, a, F, res, U, s)",
			By(
				coverage,
				sheaf,
				object,
				fine,
				rep[0],
				leraySectionEvaluation.At(R, C, J, X, P, a, F, res, U, T, s)))
		b.Show(
			"compare the values at the two classes represented by s",
			By(rep[1], refinedClass, coarseValue, fineValue))
	})
}

func lerayRefinementInPositiveDegree(
	ctx *Script,
	refineTower *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀n:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"site_refinement(C, S, T, ρ)",
			"«acyclicOverlaps»(S)",
			"«acyclicOverlaps»(T)",
			"c ∈ cohomology(«lerayCechF», n + 1)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    F, " +
			"    res, " +
			"    U, " +
			"    T, " +
			"    n + 1, " +
			"    cohomology_map(«refiningCech», «refineCochains», n + 1, c)) = " +
			"leray_comparison(R, C, X, P, a, F, res, U, S, n + 1, c)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]], n *Expr[Nat], c *Expr[Set[cechCochain[D]]],
		decomposable, points, sheaf, object, coarse, fine, refines, coarseAcyclic, fineAcyclic, class Fact,
	) {
		s, representative := b.UnpackAs[treeClass](GroupPremises(
			decomposable, points, sheaf, object, coarse, coarseAcyclic, class,
			lerayCycleSectionPreimage.At(R, C, J, X, P, a, F, res, U, S, n, c)), "s")
		rep := b.Conjuncts(
			representative,
			"s is a section of the cycle sheaf",
			"the Čech tower sends s to c")
		natural := b.Have(
			"refinement carries the coarser Čech value of s to its finer Čech value",
			"cohomology_map(«refiningCech», «refineCochains», n + 1, «cechLift»(n, s)) = «refinedLift»(n, s)",
			Simp(Fwd(functions.ComposeApply)),
			By(
				decomposable,
				points,
				sheaf,
				object,
				coarse,
				fine,
				refines,
				coarseAcyclic,
				fineAcyclic,
				rep[0],
				At(refineTower, R, C, J, X, P, a, F, res, U, S, T, ρ, n, s)))
		coarseValue := b.Have(
			"the coarser comparison takes the Čech value of s to its Godement value",
			"leray_comparison(R, C, X, P, a, F, res, U, S, n + 1, «cechLift»(n, s)) = «godementLift»(n, s)",
			By(
				decomposable,
				points,
				sheaf,
				object,
				coarse,
				coarseAcyclic,
				rep[0],
				lerayTowerEvaluation.At(R, C, J, X, P, a, F, res, U, S, n, s)))
		fineValue := b.Have(
			"the finer comparison takes the refined Čech value of s to its Godement value",
			"leray_comparison(R, C, X, P, a, F, res, U, T, n + 1, «refinedLift»(n, s)) = «godementLift»(n, s)",
			By(
				decomposable,
				points,
				sheaf,
				object,
				fine,
				fineAcyclic,
				rep[0],
				lerayTowerEvaluation.At(R, C, J, X, P, a, F, res, U, T, n, s)))
		b.Show(
			"the two comparisons have the same Godement value",
			Simp(Fwd(rep[1]), Fwd(natural), Fwd(coarseValue), Fwd(fineValue)),
			Basic())
	})
}

// LerayRefinementIsomorphism — refining one covering family of U by another,
// both with acyclic overlaps, is an isomorphism on Čech cohomology, through
// which Leray's comparisons agree. Leray's comparison of the finer family
// after the refinement map is that of the coarser (LerayComparisonRefinement),
// and each comparison is an isomorphism onto the sheaf cohomology over U
// (LerayAcyclicCover): Leray's comparisons carry the refinement map to the
// identity of the sheaf cohomology, so it is an isomorphism.
var LerayRefinementIsomorphism = lerayRefinementIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "LerayRefinementIsomorphism",
	Key:  "prop_b6ea8be427690788",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀k:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"S' ∈ J(U)",
			"«acyclicOverlaps»(S)",
			"«acyclicOverlaps»(S')",
			"site_refinement(C, S, S', ρ)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(«cech»(S), k), " +
			"    cohomology_module(«cech»(S'), k), " +
			"    «classRefinement») ∧ " +
			"(∀c:set(prod(num, num → prod(M, M)) → D). " +
			"    c ∈ cohomology_module(«cech»(S), k).carrier ⇒ " +
			"    «leray»(S', «classRefinement»(c)) = «leray»(S, c))",
		Abbrev: Abbrev{
			{Name: "cech", Text: "λW:set(M). site_cech_complex(R, C, F, res, W)"},
			{Name: "cochainRefinement", Text: "λm:num. site_cech_refinement(C, F, S', ρ)"},
			{Name: "classRefinement", Text: "cohomology_map(«cech»(S'), «cochainRefinement», k)"},
			{Name: "leray", Text: "λW:set(M). leray_comparison(R, C, X, P, a, F, res, U, W, k)"},
			{Name: "H", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, k)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, Sʹ *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		k *Expr[Nat],
		decomposable, points, sheaf, inObjects, covers, coversʹ, acyclic, acyclicʹ, refines Fact,
	) {
		object := b.MemberOf[on.Any](U, inObjects)
		coverage := b.Have(
			"in particular the covering families form a coverage",
			"coverage(C, J)",
			By(decomposable, cech_complex.DecomposableCoverageDef.At(C, J)))
		presheaf := b.Have(
			"and F is in particular a presheaf of modules",
			"module_site_presheaf(R, C, F, res)",
			By(sheaf, site.ModuleSheafPresheaf.At(R, C, J, F, res)))
		arrows := b.Have(
			"the members of S are arrows",
			"S ⊆ C.morphisms",
			By(coverage, object, covers, site.CoveringFamilyArrows.At(C, J, U, S)))
		arrowsʹ := b.Have(
			"and so are those of S'",
			"S' ⊆ C.morphisms",
			By(coverage, object, coversʹ, site.CoveringFamilyArrows.At(C, J, U, Sʹ)))
		cech := b.Have(
			"the Čech complex of S is a cochain complex",
			"cochain_complex(R, «cech»(S))",
			By(presheaf, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		cechʹ := b.Have(
			"and so is that of S'",
			"cochain_complex(R, «cech»(S'))",
			By(presheaf, arrowsʹ, cech_complex.SiteCechComplex.At(R, C, F, res, Sʹ)))
		cochainMap := b.Have(
			"ρ induces a cochain map from the Čech complex of S to that of S'",
			"cochain_map(R, «cech»(S), «cech»(S'), «cochainRefinement»)",
			By(
				presheaf,
				arrows,
				arrowsʹ,
				refines,
				cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, Sʹ, ρ)))
		leray := b.Have(
			"Leray's comparison of S is an isomorphism onto the sheaf cohomology",
			"module_isomorphism(R, cohomology_module(«cech»(S), k), «H», «leray»(S))",
			By(
				points,
				sheaf,
				covers,
				acyclic,
				LerayAcyclicCover.Read(decomposable).At(R, X, P, a, F, res, object, S, k)))
		lerayʹ := b.Have(
			"and so is that of S'",
			"module_isomorphism(R, cohomology_module(«cech»(S'), k), «H», «leray»(S'))",
			By(
				points,
				sheaf,
				coversʹ,
				acyclicʹ,
				LerayAcyclicCover.Read(decomposable).At(R, X, P, a, F, res, object, Sʹ, k)))
		cechComplex := b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«cech»(S)")
		cechComplexʹ := b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«cech»(S')")
		classes := b.Have(
			"the refinement map carries classes to classes, and Leray's comparison of S' after it is that of S",
			Statement{
				Binders:    "∀x:set(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{"x ∈ cohomology_module(«cech»(S), k).carrier"},
				Conclusion: "«classRefinement»(x) ∈ cohomology_module(«cech»(S'), k).carrier ∧ " +
					"«leray»(S', «classRefinement»(x)) = «leray»(S, x)",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[Set[cechCochain[D]]]("x")
				class := d.Have(
					"x is a class of the Čech complex of S",
					"x ∈ cohomology(«cech»(S), k)",
					By(d.Assume(), cochain_complex.CohomologyClassCarrier.At(cechComplex, k)))
				refined := d.Have(
					"a cochain map carries classes to classes",
					"«classRefinement»(x) ∈ cohomology_module(«cech»(S'), k).carrier",
					By(
						cech,
						cechʹ,
						cochainMap,
						class,
						cochain_complex.CohomologyClassCarrier.At(cechComplexʹ, k),
						cochain_complex.CohomologyMapClass.At(R, cechComplex, cechComplexʹ,
							d.TermAs[Fun2[Nat, cechCochain[D], cechCochain[D]]]("«cochainRefinement»"),
							k, x)))
				d.Show(
					"Leray's comparison of S' after the refinement map is that of S",
					By(
						refined,
						points,
						sheaf,
						covers,
						coversʹ,
						refines,
						acyclic,
						acyclicʹ,
						class,
						LerayComparisonRefinement.Read(decomposable).At(R, X, P, a, F, res, object, S, Sʹ, ρ, k, x)))
			}))
		b.Show(
			"Leray's comparisons carry the refinement map to the "+
				"identity of the sheaf cohomology, so it is an isomorphism",
			By(classes, leray, lerayʹ, module_homomorphism.IsomorphismTriangle))
	}),
})}
