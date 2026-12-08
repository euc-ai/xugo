package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayResolutionRows — each kernel row of the Godement resolution of a
// presheaf is short exact, and its projection is onto on the overlap
// components of the cover where the Godement complexes are exact.
var lerayResolutionRows = lerayResolutionRowsThm{family.Add(registry.ProofEntry{
	Name: "lerayResolutionRows", Key: "prop_86b0c7a77ce8a8af",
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
			"∀S:set(M). " +
			"∀k:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"∀q n:num. ∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, q) ∧ 0 < n ⇒ " +
				"    cocycles(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n) = " +
				"    coboundaries(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n)",
		},
		Conclusion: "«row»(k) ∧ «onto»(k)",
		Abbrev: Abbrev{
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "ontoAt", Text: "λk:num. " +
				"λN:set(prod(num, num → prod(M, M))). " +
				"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ N ⇒ " +
				"    image(«godementDifferential»(k, overlap_source(C, t)), " +
				"        «godementTerm»(k, overlap_source(C, t)).carrier) = " +
				"    «cycleSheaf»(k + 1, overlap_source(C, t)).carrier"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact(R, " +
				"        C, " +
				"        J, " +
				"        «cycleSheaf»(k), " +
				"        «godementRestriction»(k), " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        «cycleSheaf»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «include», " +
				"        «godementDifferential»(k))"},
			{Name: "onto", Text: "λk:num. ∀m:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, S, m, N) ∧ «ontoAt»(k, N)"},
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
		S *Expr[Set[M]],
		k *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"conservative points",
			"the coefficient module presheaf",
			"covered object",
			"cover",
			"acyclic on the overlaps")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cover := b.Have(
			"the site has coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		row := b.Have(
			"the consecutive kernel sheaves give a short exact row",
			"«row»(k)",
			By(cover, h[1], h[2], At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, a, F, res, k)))
		projection := b.Have(
			"the degree k differential corestricts to the successor kernel sheaf",
			"site_sheaf_map(R, "+
				"    C, "+
				"    «godementTerm»(k), "+
				"    «godementRestriction»(k), "+
				"    «cycleSheaf»(k + 1), "+
				"    «godementRestriction»(k + 1), "+
				"    «godementDifferential»(k))",
			By(b.Unfolded(row, site.SiteShortExactDef)))
		b.Show(
			"the upper section cohomology controls surjectivity on the components",
			By(
				h[0],
				eachPoint,
				h[2],
				h[3],
				h[4],
				h[5],
				projection,
				row,
				At(lerayGodementComponentsOnto, R, C, J, X, P, a, F, res, U, S, k)))
	}),
})}
