package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafComplexKernelShortExact — a sequence of sheaves of modules with d ∘ d =
// 0 whose cycles are locally boundaries gives, in each degree, the short exact
// sequence of the cycle sheaf, the term and the next cycle sheaf.
var SheafComplexKernelShortExact = sheafComplexKernelShortExactThm{family.Add(registry.ProofEntry{
	Name: "SheafComplexKernelShortExact", Key: "prop_e1523dbc9c4270eb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(num → A → module_ops(B, D)). " +
			"∀res:(num → M → D → D). " +
			"∀d:(num → A → D → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:num. module_site_sheaf(R, C, J, F(k), res(k))",
			"∀k:num. site_sheaf_map(R, C, F(k), res(k), F(k + 1), res(k + 1), d(k))",
			"∀U:A. ∀s:D. U ∈ C.objects ∧ s ∈ F(n, U).carrier ⇒ d(n + 1, U, d(n, U, s)) = F(n + 1 + 1, U).zero",
			"∀U:A. ∀s:D. " +
				"    U ∈ C.objects ∧ s ∈ «cycles»(n + 1, U) ⇒ " +
				"    ∃S:set(M). " +
				"        S ∈ J(U) ∧ " +
				"        (∀f:M. " +
				"            f ∈ S ⇒ " +
				"            ∃v:D. v ∈ F(n, C.source(f)).carrier ∧ d(n, C.source(f), v) = res(n + 1, f, s))",
		},
		Conclusion: "site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    «cycleSheaf»(n), " +
			"    res(n), " +
			"    F(n), " +
			"    res(n), " +
			"    «cycleSheaf»(n + 1), " +
			"    res(n + 1), " +
			"    λU:A. λv:D. v, " +
			"    d(n))",
		Abbrev: Abbrev{
			{Name: "cycles", Text: "λn:num. λU:A. group_kernel(F(n + 1, U).zero, F(n, U).carrier, d(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(F(n, U), «cycles»(n, U))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, site.M]],
		J *Arrow2[A, Set[site.M], Bool],
		F *Arrow2[Nat, A, ModuleOps[B, D]],
		res *Expr[Fun3[Nat, site.M, D, D]],
		d *Expr[Fun3[Nat, A, D, D]],
		n *Expr[Nat],
		coverage, sheaves, maps, squares, local Fact,
	) {
		succ := a.TermAs[Nat]("n + 1")
		two := a.TermAs[Nat]("(n + 1) + 1")
		F0 := a.TermAs[Fun[A, ModuleOps[B, D]]]("F(n)")
		F1 := a.TermAs[Fun[A, ModuleOps[B, D]]]("F(n + 1)")
		F2 := a.TermAs[Fun[A, ModuleOps[B, D]]]("F((n + 1) + 1)")
		res0 := a.TermAs[Fun2[site.M, D, D]]("res(n)")
		res1 := a.TermAs[Fun2[site.M, D, D]]("res(n + 1)")
		res2 := a.TermAs[Fun2[site.M, D, D]]("res((n + 1) + 1)")
		d0 := a.TermAs[Fun2[A, D, D]]("d(n)")
		d1 := a.TermAs[Fun2[A, D, D]]("d(n + 1)")
		first := a.Conjuncts(
			a.Have(
				"the degree n kernel is a sheaf with its inclusion",
				"module_site_sheaf(R, C, J, «cycleSheaf»(n), res(n)) ∧ "+
					"site_sheaf_map(R, C, «cycleSheaf»(n), res(n), F(n), res(n), λU:A. λv:D. v)",
				By(
					coverage,
					sheaves.At(n),
					sheaves.At(succ),
					maps.At(n),
					At(moduleSheafKernel, R, C, J, F0, res0, F1, res1, d0))),
			"the first kernel is a sheaf",
			"the first kernel inclusion is natural and linear")
		second := a.Have(
			"the degree n plus one kernel is a sheaf",
			"module_site_sheaf(R, C, J, «cycleSheaf»(n + 1), res(n + 1))",
			By(
				coverage,
				sheaves.At(succ),
				sheaves.At(two),
				maps.At(succ),
				At(site.KernelSheaf, R, C, J, F1, res1, F2, res2, d1)))
		maps0 := a.Conjuncts(
			a.Have(
				"the differential in degree n is a linear natural map",
				"(∀U:A. U ∈ C.objects ⇒ module_homomorphism(R, F(n, U), F(n + 1, U), d(n, U))) ∧ "+
					"(∀f:M. ∀s:D. "+
					"    f ∈ C.morphisms ∧ s ∈ F(n, C.target(f)).carrier ⇒ "+
					"    d(n, C.source(f), res(n, f, s)) = res(n + 1, f, d(n, C.target(f), s)))",
				By(maps.At(n), site.SiteSheafMapDef.At(R, C, F0, res0, F1, res1, d0))),
			"differential is linear",
			"differential commutes with restrictions")
		core := a.Have(
			"the differential corestricts to a map into the next kernel sheaf",
			"site_sheaf_map(R, C, F(n), res(n), «cycleSheaf»(n + 1), res(n + 1), d(n))",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConjAll(
				Case(
					"the corestricted differential is linear on each object",
					Derive(func(b *Argument) {
						U := b.FixAs[A]("U")
						obj := b.Assume()
						mapsHere := b.Have(
							"the two differentials are linear on U",
							"module_homomorphism(R, F(n, U), F(n + 1, U), d(n, U)) ∧ "+
								"module_homomorphism(R, F(n + 1, U), F((n + 1) + 1, U), d(n + 1, U))",
							By(obj, maps0[0].At(U), maps.At(succ), site.SheafMapLinear.At(R, C, F1, res1, F2, res2, d1, U)))
						linear := b.Conjuncts(
							mapsHere,
							"first differential is linear",
							"second differential is linear")
						sub := b.Have(
							"the next kernel is a submodule of the next degree",
							"submodule(R, F(n + 1, U), «cycles»(n + 1, U))",
							By(module_homomorphism.KernelSubmodule.Read(linear[1])))
						into := b.Have(
							"the first differential takes sections to the next kernel",
							"∀v:D. v ∈ F(n, U).carrier ⇒ d(n, U, v) ∈ «cycles»(n + 1, U)",
							Simp(Fwd(group_homomorphism.GroupKernelDef)),
							BySets(obj, squares.At(U), module_homomorphism.HomIn.Read(linear[0])))
						b.Show(
							"corestrict the differential to the submodule of cocycles",
							By(
								linear[0],
								sub,
								into,
								module_homomorphism.HomCorestrict.At(R, F.Apply(n, U), F.Apply(succ, U),
									b.TermAs[Fun[D, D]]("d(n, U)"), b.TermAs[Set[D]]("«cycles»(n + 1, U)"))))
					})),
				Case(
					"naturality uses the original restriction maps",
					By(maps0[1]))))
		a.Show(
			"the inclusions of the kernels and the differentials form short exact sheaf sequences",
			Simp(Fwd(site.SiteShortExactDef)),
			SplitConjAll(
				Case(
					"the source kernel is a sheaf",
					By(first[0])),
				Case(
					"the middle degree is a sheaf",
					By(sheaves.At(n))),
				Case(
					"the target kernel is a sheaf",
					By(second)),
				Case(
					"kernel inclusion is a sheaf map",
					By(first[1])),
				Case(
					"the differential is a sheaf map into the next kernel",
					By(core)),
				Case(
					"the inclusion of the kernel is injective on every section module",
					Simp(Fwd(functions.InjectiveOnDef)),
					BySets()),
				Case(
					"the section sequence is exact at the middle",
					Derive(func(b *Argument) {
						b.FixAs[A]("U")
						b.Assume()
						b.Show(
							"the identity inclusion has image the kernel by definition",
							Simp(
								Fwd(module_homomorphism.ExactAtDef),
								Fwd(module_record.RestrictModuleDef),
								Fwd(module_record.ModCarrierDef),
								Fwd(module_record.ModZeroDef)),
							BySets())
					})),
				Case(
					"the differential is locally onto the next kernel",
					By(local))))
	}),
})}
