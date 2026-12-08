// godement_kernel_sheaf.go — the kernel of a map of sheaves of modules as a
// subsheaf of the source: a sheaf of modules whose inclusion is a map of
// presheaves of modules.

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// moduleSheafKernel — the kernel of a map of sheaves of modules is a sheaf of
// modules (site.KernelSheaf), and its inclusion into the source is a map of
// presheaves of modules: over each object the kernel is a submodule of the
// source, on which the identity restricts to a linear map, and the inclusion
// commutes with the restrictions, which are the source's.
var moduleSheafKernel = moduleSheafKernelThm{family.Add(registry.ProofEntry{
	Name: "moduleSheafKernel", Key: "prop_a03a1cf48ab24bf6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, rest)",
			"site_sheaf_map(R, C, F, res, G, rest, φ)",
		},
		Conclusion: "module_site_sheaf(R, C, J, «kernelModules», res) ∧ " +
			"site_sheaf_map(R, C, «kernelModules», res, F, res, λU:A. λs:D. s)",
		Abbrev: Abbrev{
			{Name: "kernels", Text: "λU:A. group_kernel(G(U).zero, F(U).carrier, φ(U))"},
			{Name: "kernelModules", Text: "λU:A. restrict_module(F(U), «kernels»(U))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, site.M]],
		J *Arrow2[A, Set[site.M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[site.M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[site.M, E, E],
		φ *Arrow2[A, D, E],
		coverage, source, target, morphism Fact,
	) {
		identity := a.Have(
			"the identity of F is a map of presheaves of modules",
			"site_sheaf_map(R, C, F, res, F, res, λU:A. λs:D. s)",
			By(source, site.ModuleSiteSheafDef.At(R, C, J, F, res), site.SiteSheafMapIdentity.At(R, C, F, res)))
		a.Show(
			"the kernel is a sheaf, and its inclusion a map of presheaves of modules",
			SplitConjAll(
				Case(
					"the kernel is a sheaf of modules",
					By(coverage, source, target, morphism, site.KernelSheaf.At(R, C, J, F, res, G, rest, φ))),
				Case(
					"the inclusion is a map of presheaves of modules",
					site.SiteSheafMapDef.Intro(
						Case(
							"over an object the identity of F restricts to the kernel, a submodule",
							Derive(func(b *Argument) {
								U := b.FixAs[A]("U")
								object := b.Assume()
								linear := b.Have(
									"φ is linear over U",
									"module_homomorphism(R, F(U), G(U), φ(U))",
									By(object, site.SheafMapLinear.Read(morphism)))
								b.Show(
									"the identity of F(U) is linear, and the kernel of φ over U a submodule",
									By(
										object,
										site.SheafMapLinear.Read(identity),
										module_homomorphism.KernelSubmodule.Read(linear),
										module_homomorphism.HomRestrictSource.At(
											R,
											F.Apply(U),
											F.Apply(U),
											b.TermAs[Fun[D, D]]("λs:D. s"),
											b.TermAs[Set[D]]("«kernels»(U)"))))
							})),
						Case(
							"the inclusion commutes with the restrictions",
							Basic())))))
	}),
})}
