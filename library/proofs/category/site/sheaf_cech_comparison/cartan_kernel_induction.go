package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// cartanKernelProjectionOnto — for a Čech-acyclic sheaf on a site with
// decomposable coverage and conservative points, every Godement differential
// is onto its kernel sheaf on sections and every kernel sheaf is Čech-acyclic,
// by induction on the degree along the short exact kernel rows.
var cartanKernelProjectionOnto = cartanKernelProjectionOntoThm{family.Add(registry.ProofEntry{
	Name: "cartanKernelProjectionOnto", Key: "prop_4c29be62b8d6f872",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"cech_acyclic(R, C, J, F, res)",
		},
		Conclusion: "«global»(n) ∧ «kernelAcyclic»(n + 1)",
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
			{Name: "cech", Text: "λk:num. cech_acyclic(R, C, J, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "sheaf", Text: "λk:num. " +
				"    sheaf_acyclic(R, C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "kernelAcyclic", Text: "λk:num. " +
				"    cech_acyclic(R, C, J, «cycleSheaf»(k), «godementRestriction»(k))"},
			{Name: "global", Text: "λk:num. ∀U:A. " +
				"    U ∈ C.objects ⇒ " +
				"    image(«godementDifferential»(k, U), «godementTerm»(k, U).carrier) = " +
				"    «cycleSheaf»(k + 1, U).carrier"},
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
		n *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"conservative points",
			"the original sheaf",
			"the original sheaf is Čech acyclic")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cover := b.Have(
			"the site has coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		presheaf := b.Have(
			"the original sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(h[2], site.ModuleSiteSheafDef)))
		rows := b.Have(
			"every kernel inclusion and successor projection form a short exact row",
			"∀k:num. «row»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"use the consecutive kernel sequence",
					By(
						cover,
						h[1],
						presheaf,
						At(sheaf_cohomology.GodementKernelSequences, R, C, J, X, P, a, F, res, k)))
			}))
		zero := b.TermAs[Nat]("0")
		augmented := b.Have(
			"the original sheaf identifies with the degree-zero kernel",
			"«augmented»",
			By(
				cover,
				h[1],
				h[2],
				rows.At(zero),
				At(sheaf_cohomology.GodementAugmentationShortExact, R, C, J, X, P, a, F, res)))
		terms := b.Have(
			"each resolution term is both Čech and sheaf acyclic",
			"∀k:num. «cech»(k) ∧ «sheaf»(k)",
			By(
				h[0],
				cover,
				eachPoint,
				presheaf,
				At(godement_acyclic.GodementTermsCechAcyclic, R, C, J, X, P, a, F, res),
				At(godement_acyclic.GodementTermsAcyclic, R, C, J, X, P, a, F, res)))
		b.Induct(n)
		b.Base(
			"surjectivity and acyclicity for the augmented row",
			func(c *Argument) {
				G := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
				r0 := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
				H := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(1)")
				r1 := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
				i := c.TermAs[Fun2[A, D, treeClass]]("«unit»")
				p := c.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
				onto := c.Have(
					"the degree-zero differential is onto the first kernel on sections",
					"«global»(0)",
					By(
						h[0],
						h[1],
						augmented,
						h[3],
						terms.At(zero),
						At(cartanRowOnto, R, C, J, X, P, a, F, res, G, r0, H, r1, i, p)))
				next := c.Have(
					"the first term kernel is Čech acyclic",
					"«kernelAcyclic»(1)",
					By(
						h[0],
						augmented,
						onto,
						h[3],
						terms.At(zero),
						At(cartanCechRowStep, R, C, J, F, res, G, r0, H, r1, i, p)))
				c.Show(
					"assemble the degree-zero assertions",
					ByArith(onto, next))
			})
		b.Step(
			"surjectivity and acyclicity propagate along the next row",
			func(c *Argument, ind Fact) {
				k := c.TermAs[Nat]("n+1")
				F := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»(n+1)")
				G := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
				H := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleSheaf»((n+1)+1)")
				rnext := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»((n+1)+1)")
				i := c.TermAs[Fun2[A, treeClass, treeClass]]("«include»")
				p := c.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(n+1)")
				onto := c.Have(
					"the next differential is onto the next kernel on sections",
					"«global»(n+1)",
					By(
						h[0],
						h[1],
						rows.At(k),
						ind,
						terms.At(k),
						At(cartanRowOnto, R, C, J, X, P, a, F, r, G, r, H, rnext, i, p)))
				next := c.Have(
					"the next kernel is Čech acyclic",
					"«kernelAcyclic»((n+1)+1)",
					By(
						h[0],
						rows.At(k),
						onto,
						ind,
						terms.At(k),
						At(cartanCechRowStep, R, C, J, F, r, G, r, H, rnext, i, p)))
				index := c.Have(
					"the successor is n plus one",
					"suc(n)=n+1",
					ByArith())
				c.Show(
					"assemble the successor assertions",
					index.Rw(),
					By(onto, next))
			})
	}),
})}
