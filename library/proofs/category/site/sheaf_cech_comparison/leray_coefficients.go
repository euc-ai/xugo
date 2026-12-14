package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LerayComparisonCoefficients — Leray's comparison is natural in a map
// of sheaves satisfying the overlap hypothesis on the same cover. The
// map acts on sections in degree zero and on both connecting towers in
// positive degree.
var LerayComparisonCoefficients = lerayComparisonCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "LerayComparisonCoefficients",
	Key:  "prop_51f871235bef3383",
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
			"∀S:set(M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀k:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"«acyclicOverlaps»(S)",
			"«targetAcyclicOverlaps»(S)",
			"c ∈ cohomology(«lerayCechF», k)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    G, " +
			"    res', " +
			"    U, " +
			"    S, " +
			"    k, " +
			"    cohomology_map(«targetCechF», «coefficientCechF», k, c)) = " +
			"cohomology_map(«targetGodementF», " +
			"    «coefficientGodementF», " +
			"    k, " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, k, c))",
		Abbrev: Abbrev{
			{Name: "targetTerm", Text: "godement_module(R, C, X, P, a, G, res')"},
			{Name: "targetRestriction", Text: "godement_restriction(R, C, X, P, a, G, res')"},
			{Name: "targetDifferential", Text: "godement_differential(R, C, X, P, a, G, res')"},
			{Name: "targetCycles", Text: "λk:num. λW:A. " +
				"    group_kernel(«targetTerm»(k + 1, W).zero, " +
				"        «targetTerm»(k, W).carrier, " +
				"        «targetDifferential»(k, W))"},
			{Name: "targetCycleSheaf", Text: "λk:num. λW:A. " +
				"    restrict_module(«targetTerm»(k, W), «targetCycles»(k, W))"},
			{Name: "coefficientOnTerms", Text: "λk:num. " +
				"λW:A. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        G, " +
				"        res', " +
				"        W, " +
				"        φ, " +
				"        λm:num. COND(m = k, s, «godementTerm»(m, W).zero), " +
				"        k)"},
			{Name: "targetUnit", Text: "godement_unit(R, C, X, P, a, G, res')"},
			{Name: "sourceUnit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "targetInclude", Text: "λW:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). s"},
			{Name: "targetAcyclicOverlaps", Text: "λT:set(M). ∀q:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, T, q, N) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). ∀n:num. " +
				"        t ∈ N ∧ 0 < n ⇒ " +
				"        cocycles(godement_complex(R, C, X, P, a, G, res', overlap_source(C, t)), n) = " +
				"        coboundaries(godement_complex(R, C, X, P, a, G, res', overlap_source(C, t)), n))"},
			{Name: "targetCechF", Text: "site_cech_complex(R, C, G, res', S)"},
			{Name: "targetCechZ", Text: "λk:num. " +
				"    site_cech_complex(R, C, «targetCycleSheaf»(k), «targetRestriction»(k), S)"},
			{Name: "targetCechG", Text: "λk:num. " +
				"    site_cech_complex(R, C, «targetTerm»(k), «targetRestriction»(k), S)"},
			{Name: "targetCechIncl", Text: "λk m:num. site_cech_map(C, «targetTerm»(k), S, «targetInclude»)"},
			{Name: "targetCechProj", Text: "λk m:num. " +
				"    site_cech_map(C, «targetCycleSheaf»(k + 1), S, «targetDifferential»(k))"},
			{Name: "targetCechUnit", Text: "λm:num. site_cech_map(C, «targetTerm»(0), S, «targetUnit»)"},
			{Name: "targetCechTower", Text: "λn:num. " +
				"    coconnecting_tower(«targetCechF», " +
				"        «targetCechZ», " +
				"        «targetCechG», " +
				"        «targetCechIncl», " +
				"        «targetCechProj», " +
				"        «targetCechUnit», " +
				"        n, " +
				"        0)"},
			{Name: "coefficientCechF", Text: "λm:num. site_cech_map(C, G, S, φ)"},
			{Name: "coefficientCechZ", Text: "λk m:num. " +
				"    site_cech_map(C, «targetCycleSheaf»(k), S, «coefficientOnTerms»(k))"},
			{Name: "coefficientCechG", Text: "λk m:num. " +
				"    site_cech_map(C, «targetTerm»(k), S, «coefficientOnTerms»(k))"},
			{Name: "targetCechClassOfCycle", Text: "λk:num. " +
				"    cech_section_class(R, C, «targetCycleSheaf»(k), «targetRestriction»(k), S)"},
			{Name: "targetGodementF", Text: "godement_complex(R, C, X, P, a, G, res', U)"},
			{Name: "targetGodementZ", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «targetCycleSheaf»(k), «targetRestriction»(k), U)"},
			{Name: "targetGodementG", Text: "λk:num. " +
				"    godement_complex(R, C, X, P, a, «targetTerm»(k), «targetRestriction»(k), U)"},
			{Name: "targetGodementIncl", Text: "λk m:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «targetTerm»(k), " +
				"        «targetRestriction»(k), " +
				"        U, " +
				"        «targetInclude»)"},
			{Name: "targetGodementProj", Text: "λk m:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «targetCycleSheaf»(k + 1), " +
				"        «targetRestriction»(k + 1), " +
				"        U, " +
				"        «targetDifferential»(k))"},
			{Name: "targetGodementUnit", Text: "λm:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «targetTerm»(0), " +
				"        «targetRestriction»(0), " +
				"        U, " +
				"        «targetUnit»)"},
			{Name: "targetGodementTower", Text: "λn:num. " +
				"    coconnecting_tower(«targetGodementF», " +
				"        «targetGodementZ», " +
				"        «targetGodementG», " +
				"        «targetGodementIncl», " +
				"        «targetGodementProj», " +
				"        «targetGodementUnit», " +
				"        n, " +
				"        0)"},
			{Name: "coefficientGodementF", Text: "λm:num. godement_complex_map(R, C, X, P, a, G, res', U, φ)"},
			{Name: "coefficientGodementZ", Text: "λk m:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «targetCycleSheaf»(k), " +
				"        «targetRestriction»(k), " +
				"        U, " +
				"        «coefficientOnTerms»(k))"},
			{Name: "coefficientGodementG", Text: "λk m:num. " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        «targetTerm»(k), " +
				"        «targetRestriction»(k), " +
				"        U, " +
				"        «coefficientOnTerms»(k))"},
			{Name: "targetGodementClassOfCycle", Text: "λk:num. " +
				"    godement_section_class(R, C, X, P, a, «targetCycleSheaf»(k), «targetRestriction»(k), U)"},
			{Name: "targetCechLift", Text: "λk:num. «targetCechTower»(k) ∘ «targetCechClassOfCycle»(k + 1)"},
			{Name: "targetGodementLift", Text: "λk:num. " +
				"    «targetGodementTower»(k) ∘ «targetGodementClassOfCycle»(k + 1)"},
			{Name: "imageCycleSection", Text: "«coefficientOnTerms»(n + 1, U, s)"},
		},
	}, buildLerayComparisonCoefficients),
	Reading: "In positive degree lift the source class to a cycle section s. Its image " +
		"under the coefficient morphism represents the target class in both towers. The two " +
		"towers have the same kernel on sections, so their comparison is independent of the lift.",
})}

func buildLerayComparisonCoefficients(ctx *Script, headline string) *GoalStackNode {
	coefficientTowers := lerayCoefficientTowerNaturality(ctx)
	coefficientZero := lerayCoefficientsInDegreeZero(ctx)
	coefficientPositive := lerayCoefficientsInPositiveDegree(ctx, coefficientTowers)
	return ctx.Theorem(headline, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]],
		G *Arrow[A, ModuleOps[B, E]], restrict *Arrow2[M, E, E], φ *Arrow2[A, D, E],
		k *Expr[Nat], c *Expr[Set[cechCochain[D]]],
		decomposable, points, sheaf, object, cover, targetSheaf, coefficients, acyclic, targetAcyclic, class Fact,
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
					"the comparison carries the class of a section to the class of its image",
					Simp(Fwd(zero)),
					By(
						coverage,
						points,
						sheaf,
						targetSheaf,
						coefficients,
						object,
						cover,
						classZero,
						At(coefficientZero, R, C, J, X, P, a, F, res, U, S, G, restrict, φ, c)))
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
					"the two coefficient maps preserve the comparison",
					Simp(Fwd(successor)),
					By(
						decomposable,
						points,
						sheaf,
						object,
						cover,
						targetSheaf,
						coefficients,
						acyclic,
						targetAcyclic,
						classNext,
						At(coefficientPositive, R, C, J, X, P, a, F, res, U, S, G, restrict, φ, n, c)))
			})
	})
}

func lerayCoefficientSectionSquares(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "(∀k:num. ∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    W ∈ C.objects ∧ s ∈ «godementCycleSheaf»(k, W).carrier ⇒ " +
			"    «coefficientOnTerms»(k, W, «include»(W, s)) = " +
			"    «targetInclude»(W, «coefficientOnTerms»(k, W, s))) ∧ " +
			"(∀k:num. ∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    W ∈ C.objects ∧ s ∈ «godementTerm»(k, W).carrier ⇒ " +
			"    «coefficientOnTerms»(k + 1, W, «godementDifferential»(k, W, s)) = " +
			"    «targetDifferential»(k, W, «coefficientOnTerms»(k, W, s))) ∧ " +
			"(∀W:A. ∀s:D. " +
			"    W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ " +
			"    «coefficientOnTerms»(0, W, «sourceUnit»(W, s)) = «targetUnit»(W, φ(W, s)))",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]], r *Arrow2[M, E, E], φ *Arrow2[A, D, E],
		coverage, points, sheaf, targetSheaf, coefficients Fact,
	) {
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		targetPresheaf := site.ModuleSheafPresheaf.Read(targetSheaf)
		eachPoint := site_points.ConservativePointsArePoints.Read(points)
		b.Show(
			"the coefficient morphism commutes with the maps of the augmented resolution",
			SplitConjAll(
				Case(
					"the inclusions of the cycles leave the underlying sections unchanged",
					StripQuant(),
					Basic()),
				Case(
					"the differential commutes with the coefficient morphism",
					Derive(func(c *Argument) {
						k, W, s := c.FixAs[Nat]("k"), c.FixAs[A]("W"), c.FixAs[treeClass]("s")
						source := c.Conjuncts(
							c.Assume(),
							"the chosen base is an object",
							"s belongs to the term at k")
						c.Show(
							"read commutation on the active degree of the Godement cochain map",
							By(
								coverage,
								eachPoint,
								presheaf,
								targetPresheaf,
								coefficients,
								source[0],
								source[1],
								At(
									godement_coefficients.GodementClassCoefficientSquare, R, C, X, P, a, F, res, G, r, φ, J, k, W, s)))
					})),
				Case(
					"the unit commutes with the coefficient morphism",
					By(
						coverage,
						points,
						sheaf,
						targetSheaf,
						coefficients,
						At(firstCechAugmentationMorphism, R, C, X, P, a, F, res, G, r, φ, J)))))
	})
}

func lerayCoefficientTowerNaturality(ctx *Script) *GoalStackNode {
	sectionSquares := lerayCoefficientSectionSquares(ctx)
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
			"∀S:set(M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀n:num. " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"«acyclicOverlaps»(S)",
			"«targetAcyclicOverlaps»(S)",
			"s ∈ «godementCycleSheaf»(n + 1, U).carrier",
		},
		Conclusion: "«coefficientOnTerms»(n + 1, U, s) ∈ «targetCycleSheaf»(n + 1, U).carrier ∧ " +
			"cohomology_map(«targetCechF», " +
			"    «coefficientCechF», " +
			"    n + 1, " +
			"    «lerayCechTower»(n, «cechZClass»(n + 1, s))) = " +
			"«targetCechTower»(n, «targetCechClassOfCycle»(n + 1, «coefficientOnTerms»(n + 1, U, s))) ∧ " +
			"cohomology_map(«targetGodementF», " +
			"    «coefficientGodementF», " +
			"    n + 1, " +
			"    «lerayGodementTower»(n, «GodementClassOfCycle»(n + 1, s))) = " +
			"«targetGodementTower»(n, «targetGodementClassOfCycle»(n + 1, «coefficientOnTerms»(n + 1, U, s)))",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]],
		G *Arrow[A, ModuleOps[B, E]], restrict *Arrow2[M, E, E], φ *Arrow2[A, D, E],
		n *Expr[Nat], s *Expr[treeClass],
		decomposable, points, sheaf, object, cover, targetSheaf, coefficients, acyclic, targetAcyclic, cycle Fact,
	) {
		type cechF = cechCochain[D]
		type cechTargetF = cechCochain[E]
		type cechTree = cechCochain[treeClass]
		type cechTargetTree = cechCochain[targetTreeClass]
		type godementF = leraySheafCochain[D]
		type godementTargetF = leraySheafCochain[E]
		type godementTree = leraySheafCochain[treeClass]
		type godementTargetTree = leraySheafCochain[targetTreeClass]
		type targetSheafOfTrees = Fun[A, ModuleOps[B, targetTreeClass]]
		type targetTreeRestriction = Fun2[M, targetTreeClass, targetTreeClass]
		type coefficientOfTrees = Fun2[A, treeClass, targetTreeClass]
		type targetTreeMap = Fun2[A, targetTreeClass, targetTreeClass]
		coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		category := site.CoverageCategory.Read(coverage)
		eachPoint := site_points.ConservativePointsArePoints.Read(points)
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		targetPresheaf := site.ModuleSheafPresheaf.Read(targetSheaf)
		arrows := b.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(object, cover, site.CoverageArrows.Read(coverage)))
		sourceRows := b.Conjuncts(
			GroupPremises(
				coverage, points, sheaf, sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the source resolution has short exact rows",
			"the source augmentation row is short exact")
		targetRows := b.Conjuncts(
			GroupPremises(
				coverage,
				points,
				targetSheaf,
				sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, G, restrict)),
			"the target resolution has short exact rows",
			"the target augmentation row is short exact")
		sectionNaturality := b.Conjuncts(
			GroupPremises(coverage, points, sheaf, targetSheaf, coefficients,
				At(sectionSquares, R, C, J, X, P, a, F, res, G, restrict, φ)),
			"the inclusions commute with the coefficient morphism",
			"the projections commute with the coefficient morphism",
			"the augmentation commutes with the coefficient morphism")
		termAndCycleMaps := b.Have(
			"the coefficient morphism acts on each term and each cycle sheaf",
			"∀k:num. "+
				"    site_sheaf_map(R, "+
				"        C, "+
				"        «godementCycleSheaf»(k), "+
				"        «godementRestriction»(k), "+
				"        «targetCycleSheaf»(k), "+
				"        «targetRestriction»(k), "+
				"        «coefficientOnTerms»(k)) ∧ "+
				"    site_sheaf_map(R, "+
				"        C, "+
				"        «godementTerm»(k), "+
				"        «godementRestriction»(k), "+
				"        «targetTerm»(k), "+
				"        «targetRestriction»(k), "+
				"        «coefficientOnTerms»(k))",
			Derive(func(d *Argument) {
				k := d.FixAs[Nat]("k")
				d.Show(
					"change coefficients on the term and restrict to its kernel",
					SplitConj(
						Case(
							"the coefficient morphism on cycles",
							By(
								coverage,
								eachPoint,
								presheaf,
								targetPresheaf,
								coefficients,
								At(
									godement_coefficients.GodementCoefficientCycleMap, R, C, J, X, P, a, F, res, G, restrict, φ, k))),
						Case(
							"the coefficient morphism on the term",
							By(
								coverage,
								eachPoint,
								presheaf,
								targetPresheaf,
								coefficients,
								At(
									godement_coefficients.GodementCoefficientTermMap, R, C, X, P, a, F, res, G, restrict, φ, J, k)))))
			}))
		row := func(d *Argument, k *Expr[Nat]) (Fact, Fact) {
			return d.Simplified(sourceRows[0].At(k)), d.Simplified(targetRows[0].At(k))
		}
		splitVertical := func(d *Argument, k *Expr[Nat]) []Fact {
			return d.Conjuncts(
				d.Simplified(termAndCycleMaps.At(k)),
				"the vertical map on cycles",
				"the vertical map on terms")
		}
		next := b.TermAs[Nat]("n + 1")
		zero := b.Ctx().Nat(0)
		cycleSourceRow, cycleTargetRow := row(b, next)
		cycleSourceSheaf := site.ShortExactSubSheaf.Read(cycleSourceRow)
		cycleTargetSheaf := site.ShortExactSubSheaf.Read(cycleTargetRow)
		cycleSourcePresheaf := site.ModuleSheafPresheaf.Read(cycleSourceSheaf)
		cycleTargetPresheaf := site.ModuleSheafPresheaf.Read(cycleTargetSheaf)
		cycleMap := splitVertical(b, next)[0]
		Z := b.TermAs[sheafOfTrees]("«godementCycleSheaf»(n + 1)")
		rZ := b.TermAs[treeRestriction]("«godementRestriction»(n + 1)")
		targetZ := b.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(n + 1)")
		targetRZ := b.TermAs[targetTreeRestriction]("«targetRestriction»(n + 1)")
		verticalZ := b.TermAs[coefficientOfTrees]("«coefficientOnTerms»(n + 1)")
		cycleLinear := b.Have(
			"the cycle coefficient map at U is linear",
			"module_homomorphism(R, "+
				"    «godementCycleSheaf»(n + 1, U), "+
				"    «targetCycleSheaf»(n + 1, U), "+
				"    «coefficientOnTerms»(n + 1, U))",
			By(object, site.SheafMapLinear.Read(cycleMap).AsFact().At(U)))
		cycleImage := b.Have(
			"the coefficient map sends s to a section of the target cycle sheaf",
			"«imageCycleSection» ∈ «targetCycleSheaf»(n + 1, U).carrier",
			By(cycle, module_homomorphism.HomIn.Read(cycleLinear).AsFact().At(s)))
		cechTowerOnSections := b.Have(
			"on the class of s the Čech tower gives the target tower value on the image section",
			"cohomology_map(«targetCechF», "+
				"    «coefficientCechF», "+
				"    n + 1, "+
				"    «lerayCechTower»(n, «cechZClass»(n + 1, s))) = "+
				"«targetCechTower»(n, «targetCechClassOfCycle»(n + 1, «imageCycleSection»))",
			Derive(func(b *Argument) {
				cechCoefficients := b.Have(
					"the coefficient morphism acts on the Čech complex of F",
					"cochain_map(R, «lerayCechF», «targetCechF», «coefficientCechF»)",
					By(
						presheaf,
						targetPresheaf,
						coefficients,
						arrows,
						cech_complex.CechCochainMap.At(R, C, F, res, G, restrict, S, φ)))
				cechCycleMaps := b.Have(
					"the coefficient morphism acts on the Čech complexes of the cycle sheaves",
					"∀k:num. 0 < k ⇒ cochain_map(R, «lerayCechZ»(k), «targetCechZ»(k), «coefficientCechZ»(k))",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						d.Assume()
						from, to := row(d, k)
						source := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(from))
						target := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(to))
						maps := splitVertical(d, k)
						d.Show(
							"apply the cochain construction to the cycle morphism",
							By(
								source,
								target,
								maps[0],
								arrows,
								cech_complex.CechCochainMap.At(
									R,
									C,
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									S,
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"))))
					}))
				cechTermMaps := b.Have(
					"the coefficient morphism acts on the Čech complexes of the resolution terms",
					"∀k:num. cochain_map(R, «lerayCechG»(k), «targetCechG»(k), «coefficientCechG»(k))",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")

						from, to := row(d, k)
						source := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(from))
						target := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(to))
						maps := splitVertical(d, k)
						d.Show(
							"apply the cochain construction to the term morphism",
							By(
								source,
								target,
								maps[1],
								arrows,
								cech_complex.CechCochainMap.At(
									R,
									C,
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									S,
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"))))
					}))
				cechInclusion := b.Have(
					"the Čech coefficient maps commute with the inclusion",
					Statement{
						Binders: "∀k m:num. " +
							"∀x:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"0 < k",
							"x ∈ «lerayCechZ»(k).terms(m)",
						},
						Conclusion: "«coefficientCechG»(k, m, «lerayCechIncl»(k, m, x)) = " +
							"«targetCechIncl»(k, m, «coefficientCechZ»(k, m, x))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						m := d.FixAs[Nat]("m")
						x := d.FixAs[cechTree]("x")
						degree := d.Conjuncts(
							d.Assume(),
							"the row is in positive degree",
							"the input is a cochain of the cycle complex")
						supported := degree[1]
						from, to := row(d, k)
						maps := splitVertical(d, k)
						inDegree := d.Have(
							"the input is supported in the Čech degree of the square",
							"x ∈ site_cech_terms(C, «godementCycleSheaf»(k), «godementRestriction»(k), S, m)",
							By(
								supported,
								cech_complex.SiteCechComplexTerms.At(
									R,
									C,
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									S)))
						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								category,
								arrows,
								inDegree,
								site.ShortExactInclusion.Read(from),
								site.ShortExactInclusion.Read(to),
								maps[0],
								maps[1],
								sectionNaturality[0].At(k),
								first_cech_sequence.CechCoefficientSquare.At(
									R,
									C,
									S,
									m,
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[treeMap]("«include»"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[targetTreeMap]("«targetInclude»"),
									x)))
					}))
				cechProjection := b.Have(
					"the Čech coefficient maps commute with the projection",
					Statement{
						Binders: "∀k m:num. " +
							"∀x:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"x ∈ «lerayCechG»(k).terms(m)",
						},
						Conclusion: "«coefficientCechZ»(k + 1, m, «lerayCechProj»(k, m, x)) = " +
							"«targetCechProj»(k, m, «coefficientCechG»(k, m, x))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						m := d.FixAs[Nat]("m")
						x := d.FixAs[cechTree]("x")
						supported := d.Assume()
						from, to := row(d, k)
						maps := splitVertical(d, k)
						successorMaps := splitVertical(d, d.TermAs[Nat]("k + 1"))
						inDegree := d.Have(
							"the input is supported in the Čech degree of the square",
							"x ∈ site_cech_terms(C, «godementTerm»(k), «godementRestriction»(k), S, m)",
							By(
								supported,
								cech_complex.SiteCechComplexTerms.At(
									R,
									C,
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									S)))
						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								category,
								arrows,
								inDegree,
								site.ShortExactProjection.Read(from),
								site.ShortExactProjection.Read(to),
								maps[1],
								successorMaps[0],
								sectionNaturality[1].At(k),
								first_cech_sequence.CechCoefficientSquare.At(
									R,
									C,
									S,
									m,
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k + 1)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k + 1)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k + 1)"),
									d.TermAs[treeMap]("«godementDifferential»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k + 1)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[targetTreeMap]("«targetDifferential»(k)"),
									x)))
					}))
				cechAugmentation := b.Have(
					"the Čech coefficient maps commute with the augmentation",
					Statement{
						Binders: "∀m:num. ∀x:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"x ∈ «lerayCechF».terms(m)",
						},
						Conclusion: "«coefficientCechG»(0, m, «lerayCechUnit»(m, x)) = " +
							"«targetCechUnit»(m, «coefficientCechF»(m, x))",
					},
					Derive(func(d *Argument) {

						m := d.FixAs[Nat]("m")
						x := d.FixAs[cechF]("x")
						supported := d.Assume()
						from, to := sourceRows[1], targetRows[1]
						maps := splitVertical(d, d.Ctx().Nat(0))
						inDegree := d.Have(
							"the input is supported in the Čech degree of the square",
							"x ∈ site_cech_terms(C, F, res, S, m)",
							By(supported, cech_complex.SiteCechComplexTerms.At(R, C, F, res, S)))
						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								category,
								arrows,
								inDegree,
								site.ShortExactInclusion.Read(from),
								site.ShortExactInclusion.Read(to),
								coefficients,
								maps[1],
								sectionNaturality[2],
								first_cech_sequence.CechCoefficientSquare.At(
									R,
									C,
									S,
									m,
									F,
									res,
									d.TermAs[sheafOfTrees]("«godementTerm»(0)"),
									d.TermAs[treeRestriction]("«godementRestriction»(0)"),
									G,
									restrict,
									d.TermAs[targetSheafOfTrees]("«targetTerm»(0)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(0)"),
									d.TermAs[Fun2[A, D, treeClass]]("«sourceUnit»"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(0)"),
									φ,
									d.TermAs[Fun2[A, E, targetTreeClass]]("«targetUnit»"),
									x)))
					}))
				cechClassMap := b.TermAs[Fun[treeClass, Set[cechTree]]]("«cechZClass»(n + 1)")
				cechClassIso := b.Have(
					"the source cycle sections identify the degree-zero Čech classes",
					"module_isomorphism(R, "+
						"    «godementCycleSheaf»(n + 1, U), "+
						"    cohomology_module(«lerayCechZ»(n + 1), 0), "+
						"    «cechZClass»(n + 1))",
					By(
						coverage,
						cycleSourceSheaf,
						object,
						cover,
						cech_complex.CechZeroSections.At(R, C, J, Z, rZ, U, S)))
				cechClassLinear := b.Have(
					"the Čech class map of cycle sections is linear",
					"module_homomorphism(R, "+
						"    «godementCycleSheaf»(n + 1, U), "+
						"    cohomology_module(«lerayCechZ»(n + 1), 0), "+
						"    «cechZClass»(n + 1))",
					By(
						cechClassIso,
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							b.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)"),
							b.TermAs[ModuleOps[B, Set[cechTree]]]("cohomology_module(«lerayCechZ»(n + 1), 0)"),
							cechClassMap)))
				cechClassMember := b.Have(
					"the class of s lies in the degree-zero Čech cohomology of the cycle sheaf",
					"«cechZClass»(n + 1, s) ∈ cohomology(«lerayCechZ»(n + 1), 0)",
					By(
						cycle,
						module_homomorphism.HomIn.Read(cechClassLinear).AsFact().At(s),
						cochain_complex.CohomologyClassCarrier.At(
							b.TermAs[chain_complex.ComplexOps[B, cechTree]]("«lerayCechZ»(n + 1)"), zero)))
				cechClassNaturality := b.Have(
					"the coefficient map sends the Čech class of s to the class of its image cycle section",
					"cohomology_map(«targetCechZ»(n + 1), «coefficientCechZ»(n + 1), 0, «cechZClass»(n + 1, s)) = "+
						"«targetCechClassOfCycle»(n + 1, «imageCycleSection»)",
					By(
						coverage,
						cycleSourcePresheaf,
						cycleTargetPresheaf,
						cycleMap,
						object,
						cover,
						cycle,
						At(cech_complex.CechZeroSectionsNaturality, R, C, J, Z, rZ, targetZ, targetRZ, verticalZ, U, S, s)))
				cechSourceRows := b.Conjuncts(
					GroupPremises(
						decomposable,
						points,
						sheaf,
						object,
						cover,
						acyclic,
						lerayCechRows.At(R, C, J, X, P, a, F, res, U, S)),
					"the source Čech rows are short exact",
					"the source Čech augmentation row is short exact",
					"the source Čech complexes of the resolution terms are acyclic in positive degrees")
				cechSourcePositive := b.Have(
					"the source Čech tower has exact rows in positive degrees",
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
					By(cechSourceRows[0]))
				cechTargetRows := b.Conjuncts(
					GroupPremises(
						decomposable,
						points,
						targetSheaf,
						object,
						cover,
						targetAcyclic,
						lerayCechRows.At(R, C, J, X, P, a, G, restrict, U, S)),
					"the target Čech rows are short exact",
					"the target Čech augmentation row is short exact",
					"the target Čech complexes of the resolution terms are acyclic in positive degrees")
				cechTargetPositive := b.Have(
					"the target Čech tower has exact rows in positive degrees",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"0 < k",
						},
						Conclusion: "short_exact_cochain_complexes(R, " +
							"    «targetCechZ»(k), " +
							"    «targetCechG»(k), " +
							"    «targetCechZ»(k + 1), " +
							"    «targetCechIncl»(k), " +
							"    «targetCechProj»(k))",
					},
					By(cechTargetRows[0]))
				cechTowerMap := b.Have(
					"the coefficient morphism induces a morphism of the Čech towers",
					"cochain_tower_map(R, "+
						"    «lerayCechF», "+
						"    «lerayCechZ», "+
						"    «lerayCechG», "+
						"    «lerayCechIncl», "+
						"    «lerayCechProj», "+
						"    «lerayCechUnit», "+
						"    «targetCechF», "+
						"    «targetCechZ», "+
						"    «targetCechG», "+
						"    «targetCechIncl», "+
						"    «targetCechProj», "+
						"    «targetCechUnit», "+
						"    «coefficientCechF», "+
						"    «coefficientCechZ», "+
						"    «coefficientCechG»)",
					Simp(Fwd(cohomology_long_exact.CochainTowerMapDef)),
					By(cechCoefficients, cechCycleMaps, cechTermMaps, cechInclusion, cechProjection, cechAugmentation))
				cechTower := b.Have(
					"the Čech connecting tower commutes with the coefficient map on zero classes",
					"cohomology_map(«targetCechF», "+
						"    «coefficientCechF», "+
						"    n + 1, "+
						"    «lerayCechTower»(n, «cechZClass»(n + 1, s))) = "+
						"«targetCechTower»(n, "+
						"    cohomology_map(«targetCechZ»(n + 1), «coefficientCechZ»(n + 1), 0, «cechZClass»(n + 1, s)))",
					By(
						cechSourcePositive,
						cechSourceRows[1],
						cechTargetPositive,
						cechTargetRows[1],
						cechClassMember,
						cohomology_long_exact.CoconnectingTowerNaturality.Read(cechTowerMap).At(
							n, b.TermAs[Set[cechTree]]("«cechZClass»(n + 1, s)"))))
				b.Show(
					"apply naturality to the Čech class of the cycle section",
					By(cechTower, cechClassNaturality))
			}))
		godementTowerOnSections := b.Have(
			"on the class of s the Godement tower gives the target tower value on the image section",
			"cohomology_map(«targetGodementF», "+
				"    «coefficientGodementF», "+
				"    n + 1, "+
				"    «lerayGodementTower»(n, «GodementClassOfCycle»(n + 1, s))) = "+
				"«targetGodementTower»(n, «targetGodementClassOfCycle»(n + 1, «imageCycleSection»))",
			Derive(func(b *Argument) {
				godementCoefficients := b.Have(
					"the coefficient morphism acts on the Godement complex of F",
					"cochain_map(R, «lerayGodementF», «targetGodementF», «coefficientGodementF»)",
					By(
						presheaf,
						targetPresheaf,
						coefficients,
						coverage,
						eachPoint,
						object,
						godement_coefficients.GodementCoefficientMap.At(R, C, J, X, P, a, F, res, G, restrict, φ, U)))
				godementCycleMaps := b.Have(
					"the coefficient morphism acts on the Godement complexes of the cycle sheaves",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"0 < k",
						},
						Conclusion: "cochain_map(R, «lerayGodementZ»(k), «targetGodementZ»(k), «coefficientGodementZ»(k))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						d.Assume()
						from, to := row(d, k)
						source := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(from))
						target := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(to))
						maps := splitVertical(d, k)
						d.Show(
							"apply the cochain construction to the cycle morphism",
							By(
								source,
								target,
								maps[0],
								coverage,
								eachPoint,
								object,
								godement_coefficients.GodementCoefficientMap.At(
									R,
									C,
									J,
									X,
									P,
									a,
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									U)))
					}))
				godementTermMaps := b.Have(
					"the coefficient morphism acts on the Godement complexes of the resolution terms",
					"∀k:num. cochain_map(R, «lerayGodementG»(k), «targetGodementG»(k), «coefficientGodementG»(k))",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")

						from, to := row(d, k)
						source := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(from))
						target := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(to))
						maps := splitVertical(d, k)
						d.Show(
							"apply the cochain construction to the term morphism",
							By(
								source,
								target,
								maps[1],
								coverage,
								eachPoint,
								object,
								godement_coefficients.GodementCoefficientMap.At(
									R,
									C,
									J,
									X,
									P,
									a,
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									U)))
					}))
				godementInclusion := b.Have(
					"the Godement coefficient maps commute with the inclusion",
					Statement{
						Binders: "∀k m:num. " +
							"∀x:(num → " +
							"        set(prod(num, num → prod(I, Z)) → " +
							"            prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))).",
						Hypotheses: []string{
							"0 < k",
							"x ∈ «lerayGodementZ»(k).terms(m)",
						},
						Conclusion: "«coefficientGodementG»(k, m, «lerayGodementIncl»(k, m, x)) = " +
							"«targetGodementIncl»(k, m, «coefficientGodementZ»(k, m, x))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						m := d.FixAs[Nat]("m")
						x := d.FixAs[godementTree]("x")
						degree := d.Conjuncts(
							d.Assume(),
							"the row is in positive degree",
							"the input is a cochain of the cycle complex")
						supported := degree[1]
						from, to := row(d, k)
						maps := splitVertical(d, k)

						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								coverage,
								eachPoint,
								object,
								supported,
								site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(from)),
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(from)),
								site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(to)),
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(to)),
								site.ShortExactInclusion.Read(from),
								site.ShortExactInclusion.Read(to),
								maps[0],
								maps[1],
								sectionNaturality[0].At(k),
								godement_coefficients.GodementCoefficientSquare.At(
									R,
									C,
									X,
									P,
									a,
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[treeMap]("«include»"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[targetTreeMap]("«targetInclude»"),
									J,
									U,
									m,
									x)))
					}))
				godementProjection := b.Have(
					"the Godement coefficient maps commute with the projection",
					Statement{
						Binders: "∀k m:num. " +
							"∀x:(num → " +
							"        set(prod(num, num → prod(I, Z)) → " +
							"            prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))).",
						Hypotheses: []string{
							"x ∈ «lerayGodementG»(k).terms(m)",
						},
						Conclusion: "«coefficientGodementZ»(k + 1, m, «lerayGodementProj»(k, m, x)) = " +
							"«targetGodementProj»(k, m, «coefficientGodementG»(k, m, x))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						m := d.FixAs[Nat]("m")
						x := d.FixAs[godementTree]("x")
						supported := d.Assume()
						from, to := row(d, k)
						maps := splitVertical(d, k)
						successorMaps := splitVertical(d, d.TermAs[Nat]("k + 1"))

						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								coverage,
								eachPoint,
								object,
								supported,
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(from)),
								site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(from)),
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(to)),
								site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(to)),
								site.ShortExactProjection.Read(from),
								site.ShortExactProjection.Read(to),
								maps[1],
								successorMaps[0],
								sectionNaturality[1].At(k),
								godement_coefficients.GodementCoefficientSquare.At(
									R,
									C,
									X,
									P,
									a,
									d.TermAs[sheafOfTrees]("«godementTerm»(k)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k)"),
									d.TermAs[sheafOfTrees]("«godementCycleSheaf»(k + 1)"),
									d.TermAs[treeRestriction]("«godementRestriction»(k + 1)"),
									d.TermAs[targetSheafOfTrees]("«targetTerm»(k)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k)"),
									d.TermAs[targetSheafOfTrees]("«targetCycleSheaf»(k + 1)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(k + 1)"),
									d.TermAs[treeMap]("«godementDifferential»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k)"),
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(k + 1)"),
									d.TermAs[targetTreeMap]("«targetDifferential»(k)"),
									J,
									U,
									m,
									x)))
					}))
				godementAugmentation := b.Have(
					"the Godement coefficient maps commute with the augmentation",
					Statement{
						Binders: "∀m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"x ∈ «lerayGodementF».terms(m)",
						},
						Conclusion: "«coefficientGodementG»(0, m, «lerayGodementUnit»(m, x)) = " +
							"«targetGodementUnit»(m, «coefficientGodementF»(m, x))",
					},
					Derive(func(d *Argument) {

						m := d.FixAs[Nat]("m")
						x := d.FixAs[godementF]("x")
						supported := d.Assume()
						from, to := sourceRows[1], targetRows[1]
						maps := splitVertical(d, d.Ctx().Nat(0))

						d.Show(
							"apply the sectionwise square to the cochain",
							By(
								coverage,
								eachPoint,
								object,
								supported,
								presheaf,
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(from)),
								targetPresheaf,
								site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(to)),
								site.ShortExactInclusion.Read(from),
								site.ShortExactInclusion.Read(to),
								coefficients,
								maps[1],
								sectionNaturality[2],
								godement_coefficients.GodementCoefficientSquare.At(
									R,
									C,
									X,
									P,
									a,
									F,
									res,
									d.TermAs[sheafOfTrees]("«godementTerm»(0)"),
									d.TermAs[treeRestriction]("«godementRestriction»(0)"),
									G,
									restrict,
									d.TermAs[targetSheafOfTrees]("«targetTerm»(0)"),
									d.TermAs[targetTreeRestriction]("«targetRestriction»(0)"),
									d.TermAs[Fun2[A, D, treeClass]]("«sourceUnit»"),
									φ,
									d.TermAs[coefficientOfTrees]("«coefficientOnTerms»(0)"),
									d.TermAs[Fun2[A, E, targetTreeClass]]("«targetUnit»"),
									J,
									U,
									m,
									x)))
					}))
				godementClassMap := b.TermAs[Fun[treeClass, Set[godementTree]]]("«GodementClassOfCycle»(n + 1)")
				godementClassIso := b.Have(
					"the source cycle sections identify the degree-zero Godement classes",
					"module_isomorphism(R, "+
						"    «godementCycleSheaf»(n + 1, U), "+
						"    cohomology_module(«lerayGodementZ»(n + 1), 0), "+
						"    «GodementClassOfCycle»(n + 1))",
					By(
						coverage,
						points,
						cycleSourceSheaf,
						object,
						sheaf_cohomology.GodementZeroSections.At(R, C, J, X, P, a, Z, rZ, U)))
				godementClassLinear := b.Have(
					"the Godement class map of cycle sections is linear",
					"module_homomorphism(R, "+
						"    «godementCycleSheaf»(n + 1, U), "+
						"    cohomology_module(«lerayGodementZ»(n + 1), 0), "+
						"    «GodementClassOfCycle»(n + 1))",
					By(
						godementClassIso,
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							b.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)"),
							b.TermAs[ModuleOps[B, Set[godementTree]]]("cohomology_module(«lerayGodementZ»(n + 1), 0)"),
							godementClassMap)))
				godementClassMember := b.Have(
					"the class of s lies in the degree-zero Godement cohomology of the cycle sheaf",
					"«GodementClassOfCycle»(n + 1, s) ∈ cohomology(«lerayGodementZ»(n + 1), 0)",
					By(
						cycle,
						module_homomorphism.HomIn.Read(godementClassLinear).AsFact().At(s),
						cochain_complex.CohomologyClassCarrier.At(
							b.TermAs[chain_complex.ComplexOps[B, godementTree]]("«lerayGodementZ»(n + 1)"), zero)))
				godementClassNaturality := b.Have(
					"the coefficient map sends the Godement class of s to the class of its image cycle section",
					"cohomology_map(«targetGodementZ»(n + 1), "+
						"    «coefficientGodementZ»(n + 1), "+
						"    0, "+
						"    «GodementClassOfCycle»(n + 1, s)) = "+
						"«targetGodementClassOfCycle»(n + 1, «imageCycleSection»)",
					By(
						coverage,
						points,
						cycleSourceSheaf,
						cycleTargetSheaf,
						cycleMap,
						object,
						cycle,
						At(
							sheaf_cohomology.GodementZeroSectionsNaturality,
							R,
							C,
							J,
							X,
							P,
							a,
							Z,
							rZ,
							targetZ,
							targetRZ,
							verticalZ,
							U,
							s)))
				godementSourceRows := b.Conjuncts(
					GroupPremises(
						coverage,
						points,
						sheaf,
						object,
						godement_acyclic.GodementCohomologyTower.At(R, C, J, X, P, a, F, res, U)),
					"the source Godement rows are short exact",
					"the source Godement augmentation row is short exact",
					"the source Godement complexes of the resolution terms are acyclic in positive degrees")
				godementSourcePositive := b.Have(
					"the source Godement tower has exact rows in positive degrees",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"0 < k",
						},
						Conclusion: "short_exact_cochain_complexes(R, " +
							"    «lerayGodementZ»(k), " +
							"    «lerayGodementG»(k), " +
							"    «lerayGodementZ»(k + 1), " +
							"    «lerayGodementIncl»(k), " +
							"    «lerayGodementProj»(k))",
					},
					By(godementSourceRows[0]))
				godementTargetRows := b.Conjuncts(
					GroupPremises(
						coverage,
						points,
						targetSheaf,
						object,
						godement_acyclic.GodementCohomologyTower.At(R, C, J, X, P, a, G, restrict, U)),
					"the target Godement rows are short exact",
					"the target Godement augmentation row is short exact",
					"the target Godement complexes of the resolution terms are acyclic in positive degrees")
				godementTargetPositive := b.Have(
					"the target Godement tower has exact rows in positive degrees",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"0 < k",
						},
						Conclusion: "short_exact_cochain_complexes(R, " +
							"    «targetGodementZ»(k), " +
							"    «targetGodementG»(k), " +
							"    «targetGodementZ»(k + 1), " +
							"    «targetGodementIncl»(k), " +
							"    «targetGodementProj»(k))",
					},
					By(godementTargetRows[0]))
				godementTowerMap := b.Have(
					"the coefficient morphism induces a morphism of the Godement towers",
					"cochain_tower_map(R, "+
						"    «lerayGodementF», "+
						"    «lerayGodementZ», "+
						"    «lerayGodementG», "+
						"    «lerayGodementIncl», "+
						"    «lerayGodementProj», "+
						"    «lerayGodementUnit», "+
						"    «targetGodementF», "+
						"    «targetGodementZ», "+
						"    «targetGodementG», "+
						"    «targetGodementIncl», "+
						"    «targetGodementProj», "+
						"    «targetGodementUnit», "+
						"    «coefficientGodementF», "+
						"    «coefficientGodementZ», "+
						"    «coefficientGodementG»)",
					Simp(Fwd(cohomology_long_exact.CochainTowerMapDef)),
					By(
						godementCoefficients,
						godementCycleMaps,
						godementTermMaps,
						godementInclusion,
						godementProjection,
						godementAugmentation))
				godementTower := b.Have(
					"the Godement connecting tower commutes with the coefficient map on zero classes",
					"cohomology_map(«targetGodementF», "+
						"    «coefficientGodementF», "+
						"    n + 1, "+
						"    «lerayGodementTower»(n, «GodementClassOfCycle»(n + 1, s))) = "+
						"«targetGodementTower»(n, "+
						"    cohomology_map(«targetGodementZ»(n + 1), "+
						"        «coefficientGodementZ»(n + 1), "+
						"        0, "+
						"        «GodementClassOfCycle»(n + 1, s)))",
					By(
						godementSourcePositive,
						godementSourceRows[1],
						godementTargetPositive,
						godementTargetRows[1],
						godementClassMember,
						cohomology_long_exact.CoconnectingTowerNaturality.Read(godementTowerMap).At(
							n, b.TermAs[Set[godementTree]]("«GodementClassOfCycle»(n + 1, s)"))))
				b.Show(
					"apply naturality to the Godement class of the cycle section",
					By(godementTower, godementClassNaturality))
			}))
		b.Show(
			"the image is a cycle section and both tower values commute with the coefficient morphism",
			By(cycleImage, cechTowerOnSections, godementTowerOnSections))
	})
}

func lerayCoefficientsInDegreeZero(ctx *Script) *GoalStackNode {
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
			"∀S:set(M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"c ∈ cohomology(«lerayCechF», 0)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    G, " +
			"    res', " +
			"    U, " +
			"    S, " +
			"    0, " +
			"    cohomology_map(«targetCechF», «coefficientCechF», 0, c)) = " +
			"cohomology_map(«targetGodementF», " +
			"    «coefficientGodementF», " +
			"    0, " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, 0, c))",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]],
		G *Arrow[A, ModuleOps[B, E]], restrict *Arrow2[M, E, E], φ *Arrow2[A, D, E],
		c *Expr[Set[cechCochain[D]]],
		coverage, points, sheaf, targetSheaf, coefficients, object, cover, class Fact,
	) {
		s, representative := b.UnpackAs[D](GroupPremises(coverage, sheaf, object, cover, class,
			lerayOrdinarySectionPreimage.At(R, C, J, F, res, U, S, c)), "s")
		rep := b.Conjuncts(
			representative,
			"s is a section over U",
			"the Čech class of s is c")
		cech := b.Have(
			"the Čech class map sends the class of s to the class of its image section",
			"cohomology_map(«targetCechF», «coefficientCechF», 0, cech_section_class(R, C, F, res, S, s)) = "+
				"cech_section_class(R, C, G, res', S, φ(U, s))",
			By(
				coverage,
				site.ModuleSheafPresheaf.Read(sheaf),
				site.ModuleSheafPresheaf.Read(targetSheaf),
				coefficients,
				object,
				cover,
				rep[0],
				At(cech_complex.CechZeroSectionsNaturality, R, C, J, F, res, G, restrict, φ, U, S, s)))
		godement := b.Have(
			"the Godement class map sends the class of s to the class of its image section",
			"cohomology_map(«targetGodementF», "+
				"    «coefficientGodementF», "+
				"    0, "+
				"    godement_section_class(R, C, X, P, a, F, res, U, s)) = "+
				"godement_section_class(R, C, X, P, a, G, res', U, φ(U, s))",
			By(
				coverage,
				points,
				sheaf,
				targetSheaf,
				coefficients,
				object,
				rep[0],
				At(
					sheaf_cohomology.GodementZeroSectionsNaturality, R, C, J, X, P, a, F, res, G, restrict, φ, U, s)))
		linear := b.Have(
			"the coefficient map at U is linear",
			"module_homomorphism(R, F(U), G(U), φ(U))",
			By(object, site.SheafMapLinear.Read(coefficients).AsFact().At(U)))
		imageSection := b.Have(
			"the image of s is a target section",
			"φ(U, s) ∈ G(U).carrier",
			By(rep[0], module_homomorphism.HomIn.Read(linear).AsFact().At(s)))
		sourceValue := b.Have(
			"the source comparison evaluates on s",
			"leray_comparison(R, C, X, P, a, F, res, U, S, 0, cech_section_class(R, C, F, res, S, s)) = "+
				"godement_section_class(R, C, X, P, a, F, res, U, s)",
			By(
				coverage,
				sheaf,
				object,
				cover,
				rep[0],
				leraySectionEvaluation.At(R, C, J, X, P, a, F, res, U, S, s)))
		targetValue := b.Have(
			"the target comparison evaluates on the image section",
			"leray_comparison(R, "+
				"    C, "+
				"    X, "+
				"    P, "+
				"    a, "+
				"    G, "+
				"    res', "+
				"    U, "+
				"    S, "+
				"    0, "+
				"    cech_section_class(R, C, G, res', S, φ(U, s))) = "+
				"godement_section_class(R, C, X, P, a, G, res', U, φ(U, s))",
			By(
				coverage,
				targetSheaf,
				object,
				cover,
				imageSection,
				leraySectionEvaluation.At(R,
					C,
					J,
					X,
					P,
					a,
					G,
					restrict,
					U,
					S,
					b.TermAs[E]("φ(U, s)"))))
		b.Show(
			"both routes give the Godement class of the image section",
			By(rep[1], cech, godement, sourceValue, targetValue))
	})
}

func lerayCoefficientsInPositiveDegree(
	ctx *Script,
	coefficientTowers *GoalStackNode,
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
			"∀S:set(M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀n:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"«acyclicOverlaps»(S)",
			"«targetAcyclicOverlaps»(S)",
			"c ∈ cohomology(«lerayCechF», n + 1)",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    G, " +
			"    res', " +
			"    U, " +
			"    S, " +
			"    n + 1, " +
			"    cohomology_map(«targetCechF», «coefficientCechF», n + 1, c)) = " +
			"cohomology_map(«targetGodementF», " +
			"    «coefficientGodementF», " +
			"    n + 1, " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, n + 1, c))",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]],
		G *Arrow[A, ModuleOps[B, E]], restrict *Arrow2[M, E, E], φ *Arrow2[A, D, E],
		n *Expr[Nat], c *Expr[Set[cechCochain[D]]],
		decomposable, points, sheaf, object, cover, targetSheaf, coefficients, acyclic, targetAcyclic, class Fact,
	) {
		s, representative := b.UnpackAs[treeClass](GroupPremises(
			decomposable, points, sheaf, object, cover, acyclic, class,
			lerayCycleSectionPreimage.At(R, C, J, X, P, a, F, res, U, S, n, c)), "s")
		rep := b.Conjuncts(
			representative,
			"s is a section of the source cycle sheaf",
			"the Čech tower sends s to c")
		naturality := b.Conjuncts(
			GroupPremises(
				decomposable,
				points,
				sheaf,
				object,
				cover,
				targetSheaf,
				coefficients,
				acyclic,
				targetAcyclic,
				rep[0],
				At(coefficientTowers, R, C, J, X, P, a, F, res, U, S, G, restrict, φ, n, s)),
			"the image of s is a section of the target cycle sheaf",
			"the Čech tower commutes with the coefficient morphism on s",
			"the Godement tower commutes with the coefficient morphism on s")
		cech := b.Have(
			"the coefficient map sends the Čech value of s to the target Čech value of its image",
			"cohomology_map(«targetCechF», «coefficientCechF», n + 1, «cechLift»(n, s)) = "+
				"«targetCechLift»(n, «imageCycleSection»)",
			Simp(Fwd(functions.ComposeApply)),
			By(naturality[1]))
		godement := b.Have(
			"the coefficient map sends the Godement value of s to the target Godement value of its image",
			"cohomology_map(«targetGodementF», «coefficientGodementF», n + 1, «godementLift»(n, s)) = "+
				"«targetGodementLift»(n, «imageCycleSection»)",
			Simp(Fwd(functions.ComposeApply)),
			By(naturality[2]))
		sourceValue := b.Have(
			"the source comparison evaluates on the section s",
			"leray_comparison(R, C, X, P, a, F, res, U, S, n + 1, «cechLift»(n, s)) = «godementLift»(n, s)",
			By(
				decomposable,
				points,
				sheaf,
				object,
				cover,
				acyclic,
				rep[0],
				lerayTowerEvaluation.At(R, C, J, X, P, a, F, res, U, S, n, s)))
		targetValue := b.Have(
			"the target comparison evaluates on the image of s",
			"leray_comparison(R, "+
				"    C, "+
				"    X, "+
				"    P, "+
				"    a, "+
				"    G, "+
				"    res', "+
				"    U, "+
				"    S, "+
				"    n + 1, "+
				"    «targetCechLift»(n, «imageCycleSection»)) = "+
				"«targetGodementLift»(n, «imageCycleSection»)",
			By(
				decomposable,
				points,
				targetSheaf,
				object,
				cover,
				targetAcyclic,
				naturality[0],
				lerayTowerEvaluation.At(R,
					C,
					J,
					X,
					P,
					a,
					G,
					restrict,
					U,
					S,
					n,
					b.TermAs[targetTreeClass]("«imageCycleSection»"))))
		b.Show(
			"both routes give the target Godement value of the image section",
			Simp(Fwd(rep[1]), Fwd(cech), Fwd(godement), Fwd(sourceValue), Fwd(targetValue)),
			Basic())
	})
}
