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
// decomposable coverage and conservative points, the differential dⁿ maps
// sections onto the kernel of dⁿ⁺¹, and this kernel sheaf Zⁿ⁺¹ is Čech-acyclic.
// Induct along the short exact kernel rows starting at the augmentation.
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
			{Name: "cech", Text: "λk:num. cech_acyclic(R, C, J, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "kernelAcyclic", Text: "λk:num. " +
				"    cech_acyclic(R, C, J, «godementCycleSheaf»(k), «godementRestriction»(k))"},
			{Name: "global", Text: "λk:num. ∀U:A. " +
				"    U ∈ C.objects ⇒ " +
				"    image(«godementDifferential»(k, U), «godementTerm»(k, U).carrier) = " +
				"    «godementCycleSheaf»(k + 1, U).carrier"},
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
		cover := cech_complex.DecomposableCoverageCoverage.Read(h[0])
		presheaf := site.ModuleSheafPresheaf.Read(h[2])
		exact := b.Conjuncts(
			GroupPremises(cover, h[1], h[2], sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the consecutive kernel rows are short exact",
			"the augmented row is short exact")
		rows, augmented := exact[0], exact[1]
		zero := b.TermAs[Nat]("0")
		terms := b.Have(
			"each resolution term is Čech acyclic",
			"∀k:num. «cech»(k)",
			By(
				h[0],
				eachPoint,
				presheaf,
				At(godement_acyclic.GodementTermsCechAcyclic, R, C, J, X, P, a, F, res)))
		b.Induct(n)
		b.Base(
			"surjectivity and acyclicity for the augmented row",
			func(c *Argument) {
				G := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
				r0 := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
				H := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementCycleSheaf»(1)")
				r1 := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
				i := c.TermAs[Fun2[A, D, treeClass]]("godement_unit(R, C, X, P, a, F, res)")
				p := c.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
				onto := c.Have(
					"the degree-zero differential is onto the first kernel on sections",
					"«global»(0)",
					By(cover, augmented, h[3], At(cartanRowOnto, R, C, J, F, res, G, r0, H, r1, i, p)))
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
				F := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementCycleSheaf»(n+1)")
				G := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
				H := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementCycleSheaf»((n+1)+1)")
				rnext := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»((n+1)+1)")
				i := c.TermAs[Fun2[A, treeClass, treeClass]]("«include»")
				p := c.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(n+1)")
				onto := c.Have(
					"the next differential is onto the next kernel on sections",
					"«global»(n+1)",
					By(cover, rows.At(k), ind, At(cartanRowOnto, R, C, J, F, r, G, r, H, rnext, i, p)))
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
