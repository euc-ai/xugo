package sheaf_cech_comparison

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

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
				square := d.Conjuncts(
					GroupPremises(points, sheaf, covers, acyclic, class,
						LerayComparisonRefinement.Read(decomposable).At(R, X, P, a, F, res, object, S, k, x)),
					"Leray's comparisons commute with refinement",
					"and with maps of sheaves")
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
					By(refined, coversʹ, refines, acyclicʹ, square[0].At(Sʹ, ρ)))
			}))
		b.Show(
			"Leray's comparisons carry the refinement map to the "+
				"identity of the sheaf cohomology, so it is an isomorphism",
			By(classes, leray, lerayʹ, module_homomorphism.IsomorphismTriangle))
	}),
})}
