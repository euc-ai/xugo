// godement_augmentation_short_exact.go — for a sheaf F, the augmentation
// into the term of degree 0 and the first differential onto the first cycle
// sheaf form a short exact sequence of sheaves.

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementAugmentationShortExact — for a sheaf F, the augmentation into the degree-zero
// Godement term and the first differential onto the first cycle sheaf form a
// short exact sequence of sheaves.
var GodementAugmentationShortExact = godementAugmentationShortExactThm{family.Add(registry.ProofEntry{
	Name: "GodementAugmentationShortExact", Key: "prop_58989a3ed2108a97",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"«row»(0)",
		},
		Conclusion: "«augmented»",
		Abbrev: Abbrev{
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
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
			{Name: "unit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "augmented", Text: "site_short_exact(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «cycleSheaf»(1), " +
				"    «godementRestriction»(1), " +
				"    «unit», " +
				"    «godementDifferential»(0))"},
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
		cover, points, sheaf, row Fact,
	) {
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		term := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
		kernel0 := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(0)")
		kernel1 := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(1)")
		r0 := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		r1 := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		include := b.TermAs[Fun2[A, treeClass, treeClass]]("«include»")
		project := b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«unit»")
		cat := b.Have(
			"the site is a category",
			"category(C)",
			By(cover, site.CoverageDef.At(C, J)))
		presheaf := b.Have(
			"F is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		iso := b.Have(
			"the augmentation identifies sections with the sections of the degree-zero kernel",
			"∀V:A. V∈C.objects ⇒ module_isomorphism(R,F(V),«cycleSheaf»(0,V),«unit»(V))",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				c.Show(
					"compare the augmentation and the first kernel",
					By(
						cover,
						points,
						sheaf,
						c.Assume(),
						At(GodementAugmentationKernelIsomorphism, R, C, J, X, P, a, F, res, V)))
			}))
		natural := b.Have(
			"the augmentation is a natural map to the degree-zero kernel",
			"site_sheaf_map(R,C,F,res,«cycleSheaf»(0),«godementRestriction»(0),«unit»)",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConjAll(
				Case(
					"the section augmentations are linear",
					By(iso, module_homomorphism.ModuleIsomorphismDef)),
				Case(
					"the augmentation commutes with restriction",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						s := c.FixAs[D]("s")
						c.Show(
							"apply naturality of the unit",
							By(
								cover,
								eachPoint,
								presheaf,
								c.Assume(),
								At(godement_terms.GodementUnitRestriction, R, C, J, X, P, a, F, res, f, s)))
					}))))
		b.Show(
			"transport the kernel row to the original coefficients",
			By(
				cat,
				row,
				sheaf,
				natural,
				iso,
				site.SiteSheafIsomorphismDef.At(R, C, F, res, kernel0, r0, unit),
				At(
					site.SiteShortExactReplaceKernel,
					R,
					C,
					J,
					kernel0,
					r0,
					term,
					r0,
					kernel1,
					r1,
					F,
					res,
					include,
					project,
					unit)))
	}),
})}
