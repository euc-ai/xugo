package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCoefficientCycleMap restricts the coefficient morphism to the cycle
// sheaves in every degree. The differential commutes with the morphism on the
// term modules, so a section killed by one differential maps to a section
// killed by the other.
var GodementCoefficientCycleMap = godementCoefficientCycleMapThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientCycleMap",
	Key:  "prop_96b0752369cf27b9",
	Build: family.Theorem(Statement{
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
			"∀φ:(A → D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "site_sheaf_map(R, " +
			"    C, " +
			"    «godementCycleSheaf»(n), " +
			"    «godementRestriction»(n), " +
			"    «targetCycleSheaf»(n), " +
			"    «targetRestriction»(n), " +
			"    «classMap»(n))",
		Abbrev: Abbrev{
			{Name: "targetRestriction", Text: "godement_restriction(R, C, X, P, a, G, res')"},
			{Name: "targetDifferential", Text: "godement_differential(R, C, X, P, a, G, res')"},
			{Name: "targetCycles", Text: "λk:num. λW:A. " +
				"    group_kernel(«targetTerm»(k + 1, W).zero, " +
				"        «targetTerm»(k, W).carrier, " +
				"        «targetDifferential»(k, W))"},
			{Name: "targetCycleSheaf", Text: "λk:num. λW:A. " +
				"    restrict_module(«targetTerm»(k, W), «targetCycles»(k, W))"},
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
		G *Arrow[A, ModuleOps[B, E]],
		restrict *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		n *Expr[Nat],
		coverage, eachPoint, sourcePresheaf, targetPresheaf, coefficients Fact,
	) {
		category := site.CoverageCategory.Read(coverage)
		next := b.TermAs[Nat]("n + 1")
		termMap := b.Have(
			"the coefficient map at degree n commutes with restrictions",
			"site_sheaf_map(R, "+
				"    C, "+
				"    «godementTerm»(n), "+
				"    «godementRestriction»(n), "+
				"    «targetTerm»(n), "+
				"    «targetRestriction»(n), "+
				"    «classMap»(n))",
			By(
				coverage,
				eachPoint,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				At(GodementCoefficientTermMap, R, C, X, P, a, F, res, G, restrict, φ, J, n)))
		nextMap := b.Have(
			"the successor term has the corresponding coefficient map",
			"site_sheaf_map(R, "+
				"    C, "+
				"    «godementTerm»(n + 1), "+
				"    «godementRestriction»(n + 1), "+
				"    «targetTerm»(n + 1), "+
				"    «targetRestriction»(n + 1), "+
				"    «classMap»(n + 1))",
			By(
				coverage,
				eachPoint,
				sourcePresheaf,
				targetPresheaf,
				coefficients,
				At(GodementCoefficientTermMap, R, C, X, P, a, F, res, G, restrict, φ, J, next)))
		sourceModules := b.Have(
			"the source cycles are modules at every object",
			"∀W:A. W ∈ C.objects ⇒ module_on(R, «godementCycleSheaf»(n, W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				object := c.Assume()
				linear := c.Have(
					"the source differential is linear",
					"module_homomorphism(R, "+
						"    «godementTerm»(n, W), "+
						"    «godementTerm»(n + 1, W), "+
						"    «godementDifferential»(n, W))",
					By(
						coverage,
						eachPoint,
						sourcePresheaf,
						object,
						At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, n, W)))
				kernel := c.TermAs[Set[treeClass]]("«godementCycles»(n, W)")
				c.Show(
					"the kernel of this linear map is a submodule",
					By(
						module_homomorphism.KernelSubmodule.Read(linear),
						submodule.SubmoduleModuleOn.Read(module_homomorphism.HomSource.Read(linear)).At(kernel)))
			}))
		targetModules := b.Have(
			"the target cycles are modules at every object",
			"∀W:A. W ∈ C.objects ⇒ module_on(R, «targetCycleSheaf»(n, W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				object := c.Assume()
				linear := c.Have(
					"the target differential is linear",
					"module_homomorphism(R, «targetTerm»(n, W), «targetTerm»(n + 1, W), «targetDifferential»(n, W))",
					By(
						coverage,
						eachPoint,
						targetPresheaf,
						object,
						At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, G, restrict, n, W)))
				kernel := c.TermAs[Set[targetTreeClass]]("«targetCycles»(n, W)")
				c.Show(
					"its kernel is a submodule",
					By(
						module_homomorphism.KernelSubmodule.Read(linear),
						submodule.SubmoduleModuleOn.Read(module_homomorphism.HomSource.Read(linear)).At(kernel)))
			}))
		cycleInTerm := b.Have(
			"the cycles lie in the term modules",
			"∀W:A. W ∈ C.objects ⇒ «godementCycles»(n, W) ⊆ «godementTerm»(n, W).carrier",
			Derive(func(c *Argument) {
				c.FixAs[A]("W")
				c.Assume()
				c.Show(
					"the kernel consists of vectors of the term",
					BySets(group_homomorphism.GroupKernelDef.At(
						c.TermAs[treeClass]("«godementTerm»(n + 1, W).zero"),
						c.TermAs[Set[treeClass]]("«godementTerm»(n, W).carrier"),
						c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n, W)"))))
			}))
		carriesCycles := b.Have(
			"the coefficient morphism sends cycles to cycles",
			Statement{
				Binders: "∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"s ∈ «godementCycles»(n, W)",
				},
				Conclusion: "«classMap»(n, W, s) ∈ «targetCycles»(n, W)",
			},
			Derive(func(c *Argument) {
				W, s := c.FixAs[A]("W"), c.FixAs[treeClass]("s")
				section := c.Conjuncts(
					c.Assume(),
					"the base object",
					"the source cycle")
				object, cycle := section[0], section[1]
				sourceZero := c.TermAs[treeClass]("«godementTerm»(n + 1, W).zero")
				sourceCarrier := c.TermAs[Set[treeClass]]("«godementTerm»(n, W).carrier")
				sourceDifferential := c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n, W)")
				data := c.Have(
					"the term contains the cycle and its differential is zero",
					"s ∈ «godementTerm»(n, W).carrier ∧ "+
						"«godementDifferential»(n, W, s) = «godementTerm»(n + 1, W).zero",
					By(cycle, group_homomorphism.InKernel.At(sourceZero, sourceCarrier, sourceDifferential, s)))
				fields := c.Conjuncts(
					data,
					"the cycle belongs to the source term",
					"the source differential kills the cycle")
				linearHere := c.Have(
					"the coefficient map is linear on the term at W",
					"module_homomorphism(R, «godementTerm»(n, W), «targetTerm»(n, W), «classMap»(n, W))",
					By(object, site.SheafMapLinear.Read(termMap).AsFact().At(W)))
				linearNext := c.Have(
					"the coefficient map in the next degree is linear at W",
					"module_homomorphism(R, «godementTerm»(n + 1, W), «targetTerm»(n + 1, W), «classMap»(n + 1, W))",
					By(object, site.SheafMapLinear.Read(nextMap).AsFact().At(W)))
				mapped := c.Have(
					"the image lies in the target term",
					"«classMap»(n, W, s) ∈ «targetTerm»(n, W).carrier",
					By(fields[0], module_homomorphism.HomIn.Read(linearHere).AsFact().At(s)))
				square := c.Have(
					"the coefficient maps commute with the differential at W",
					"«classMap»(n + 1, W, «godementDifferential»(n, W, s)) = "+
						"«targetDifferential»(n, W, «classMap»(n, W, s))",
					By(
						coverage,
						eachPoint,
						sourcePresheaf,
						targetPresheaf,
						coefficients,
						object,
						fields[0],
						At(GodementClassCoefficientSquare, R, C, X, P, a, F, res, G, restrict, φ, J, n, W, s)))
				killed := c.Have(
					"the target differential kills the image",
					"«targetDifferential»(n, W, «classMap»(n, W, s)) = «targetTerm»(n + 1, W).zero",
					By(fields[1], square, module_homomorphism.HomZero.Read(linearNext)))
				c.Show(
					"the image belongs to the target kernel",
					By(
						mapped,
						killed,
						group_homomorphism.InKernel.At(
							c.TermAs[targetTreeClass]("«targetTerm»(n + 1, W).zero"),
							c.TermAs[Set[targetTreeClass]]("«targetTerm»(n, W).carrier"),
							c.TermAs[Fun[targetTreeClass, targetTreeClass]]("«targetDifferential»(n, W)"),
							c.TermAs[targetTreeClass]("«classMap»(n, W, s)"))))
			}))
		b.Show(
			"restrict the coefficient morphism to the cycle modules and their restriction maps",
			By(
				category,
				termMap,
				sourceModules,
				targetModules,
				cycleInTerm,
				carriesCycles,
				site.RestrictedSheafMap.At(
					R, C,
					b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
					b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerm»(n)"),
					b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestriction»(n)"),
					b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«classMap»(n)"),
					b.TermAs[Fun2[A, treeClass, Bool]]("«godementCycles»(n)"),
					b.TermAs[Fun2[A, targetTreeClass, Bool]]("«targetCycles»(n)"))))
	}),
})}
