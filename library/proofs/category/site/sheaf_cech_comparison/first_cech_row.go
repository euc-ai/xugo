// The row 0 → F → G⁰ → Z¹ → 0 of a sheaf, its degree-zero Godement term and
// the degree-one cycles, and the comparison witnesses it carries: the row is
// short exact over conservative points and maps to the row of a sheaf a map
// of sheaves goes to; G⁰ has no Čech cohomology, being isomorphic to the
// sheaf of families of germs; and a Godement 1-cocycle has local primitives
// on a covering family, a Čech 0-cochain of G⁰ lifting its class, whose Čech
// coboundary is the units of a Čech 1-cocycle of F.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// firstCechAugmentationData — over conservative points the Godement
// differentials are maps of sheaves, the units are a map of sheaves one-to-
// one over every object, and a degree-zero class over W is killed by the
// first differential exactly when it is the unit of a section.
var firstCechAugmentationData = firstCechAugmentationDataThm{family.Add(registry.ProofEntry{
	Name: "firstCechAugmentationData",
	Key:  "prop_55893260c63624c9",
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
		},
		Conclusion: "(∀n:num. " +
			"    site_sheaf_map(R, " +
			"        C, " +
			"        «godementTerm»(n), " +
			"        «godementRestriction»(n), " +
			"        «godementTerm»(n + 1), " +
			"        «godementRestriction»(n + 1), " +
			"        «godementDifferential»(n))) ∧ " +
			"site_sheaf_map(R, C, F, res, «godementTerm»(0), «godementRestriction»(0), «unitAt») ∧ " +
			"(∀W:A. W ∈ C.objects ⇒ injective_on(F(W).carrier, «unitAt»(W))) ∧ " +
			"(∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    W ∈ C.objects ∧ s ∈ «godementTerm»(0, W).carrier ⇒ " +
			"    («godementDifferential»(0, W, s) = «godementTerm»(1, W).zero ⇔ " +
			"        ∃x:D. x ∈ F(W).carrier ∧ «unitAt»(W, x) = s))",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the module sheaf")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		pre := b.Have(
			"the coefficient sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		b.Do(SplitConjAll(
			Case(
				"the differential is a sheaf homomorphism in all degrees",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					natural := c.Have(
						"the differential commutes with restriction",
						Statement{
							Binders: "∀f:M. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
							Hypotheses: []string{
								"f ∈ C.morphisms",
								"s ∈ «godementTerm»(n, C.target(f)).carrier",
							},
							Conclusion: "«godementDifferential»(n, C.source(f), «godementRestriction»(n, f, s)) = " +
								"«godementRestriction»(n + 1, f, «godementDifferential»(n, C.target(f), s))",
						},
						Derive(func(d *Argument) {
							f, s := d.FixAs[M]("f"), d.FixAs[treeClass]("s")
							guard := d.Conjuncts(
								d.Assume(),
								"the arrow",
								"the class")
							d.Show(
								"read restriction compatibility of the direct class differential",
								By(
									h[0],
									eachPoint,
									pre,
									guard[0],
									guard[1],
									At(godement_complex.GodementDifferentialRestriction, R, C, J, X, P, a, F, res, n, f, s)))
						}))
					c.Show(
						"the differential is linear as well as natural",
						By(
							h[0],
							eachPoint,
							pre,
							natural,
							At(godement_complex.GodementDifferentialSheafMap, R, C, J, X, P, a, F, res, n)))
				})),
			Case(
				"the unit is a morphism of sheaves",
				By(h[0], eachPoint, pre, At(godement_terms.GodementUnitSheafMap, R, C, J, X, P, a, F, res))),
			Case(
				"the unit is injective over every object",
				Derive(func(c *Argument) {
					W := c.FixAs[A]("W")
					c.Show(
						"sections are detected by the conservative points",
						By(
							h[0],
							h[1],
							h[2],
							c.Assume(),
							At(godement_terms.GodementUnitInjective, R, C, J, X, P, a, F, res, W)))
				})),
			Case(
				"the unit realizes the kernel over every object",
				Derive(func(c *Argument) {
					W, s := c.FixAs[A]("W"), c.FixAs[treeClass]("s")
					in := c.Conjuncts(
						c.Assume(),
						"the object",
						"the class")
					c.Show(
						"the classes killed by the first differential are exactly the image of the unit",
						By(
							h[0],
							h[1],
							h[2],
							in[0],
							in[1],
							At(sheaf_cohomology.GodementZeroClassKernel, R, C, J, X, P, a, F, res, W, s)))
				}))))
	}),
})}

// firstCechAugmentationMorphism — a map of sheaves F → G gives a map of the
// rows 0 → F → G⁰ → Z¹ → 0: both rows are short exact, the maps of the
// degree-zero terms and of the cycles are maps of sheaves, and the squares
// with the units and with the first differentials commute.
var firstCechAugmentationMorphism = firstCechAugmentationMorphismThm{family.Add(registry.ProofEntry{
	Name: "firstCechAugmentationMorphism",
	Key:  "prop_d3023ddcb06fa63c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀J:(A → set(set(M))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    F, " +
			"    res, " +
			"    «godementTerm»(0), " +
			"    «godementRestriction»(0), " +
			"    «ZF», " +
			"    «godementRestriction»(1), " +
			"    «iF», " +
			"    «godementDifferential»(0)) ∧ " +
			"site_short_exact(R, C, J, G, res', «SG»(0), «rG»(0), «ZG», «rG»(1), «iG», «targetDiff»(0)) ∧ " +
			"site_sheaf_map(R, " +
			"    C, " +
			"    «godementTerm»(0), " +
			"    «godementRestriction»(0), " +
			"    «SG»(0), " +
			"    «rG»(0), " +
			"    «termMap»(0)) ∧ " +
			"site_sheaf_map(R, C, «ZF», «godementRestriction»(1), «ZG», «rG»(1), «termMap»(1)) ∧ " +
			"(∀W:A. ∀s:D. " +
			"    W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ «termMap»(0, W, «iF»(W, s)) = «iG»(W, φ(W, s))) ∧ " +
			"(∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    W ∈ C.objects ∧ s ∈ «godementTerm»(0, W).carrier ⇒ " +
			"    «termMap»(1, W, «godementDifferential»(0, W, s)) = «targetDiff»(0, W, «termMap»(0, W, s)))",
		Abbrev: Abbrev{
			{Name: "coefficientCochainAt", Text: "λW:A. λk:num. " +
				"    godement_complex_map(R, C, X, P, a, G, res', W, φ)"},
			{Name: "termMap", Text: "λk:num. " +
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
				"        λm:num. COND(m = k, s, godement_module(R, C, X, P, a, F, res, m, W).zero), " +
				"        k)"},
			{Name: "targetDiff", Text: "godement_differential(R, C, X, P, a, G, res')"},
			{Name: "SG", Text: "godement_module(R, C, X, P, a, G, res')"},
			{Name: "rG", Text: "godement_restriction(R, C, X, P, a, G, res')"},
			{Name: "cyclesF", Text: "λW:A. " +
				"    group_kernel(«godementTerm»(2, W).zero, " +
				"        «godementTerm»(1, W).carrier, " +
				"        «godementDifferential»(1, W))"},
			{Name: "cyclesG", Text: "λW:A. " +
				"    group_kernel(«SG»(2, W).zero, «SG»(1, W).carrier, «targetDiff»(1, W))"},
			{Name: "ZF", Text: "λW:A. restrict_module(«godementTerm»(1, W), «cyclesF»(W))"},
			{Name: "ZG", Text: "λW:A. restrict_module(«SG»(1, W), «cyclesG»(W))"},
			{Name: "iF", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "iG", Text: "godement_unit(R, C, X, P, a, G, res')"},
			{Name: "packUnit", Text: "λW:A. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λk:num. " +
				"    COND(k = 0, s, «godementTerm»(k, W).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the source sheaf",
			"the target sheaf",
			"the coefficient morphism")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		zero := b.Ctx().Nat(0)
		suc0 := b.Have(
			"the first successor is one",
			"0+1=1",
			ByArith())
		preF := b.Have(
			"the source sheaf is a presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		preG := b.Have(
			"the target sheaf is a presheaf",
			"module_site_presheaf(R,C,G,res')",
			By(h[3], site.ModuleSiteSheafDef.At(R, C, J, G, r)))
		middle := b.Conjuncts(
			GroupPremises(
				h[0],
				eachPoint,
				preF,
				preG,
				h[4],
				At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, F, res, G, r, φ, J, zero)),
			"the source degree-zero sheaf",
			"the target degree-zero sheaf",
			"the coefficient cochain maps",
			"the degree-zero homomorphism and evaluation",
			"the degree-zero sheaf map")[4]
		b.Do(SplitConjAll(
			Case(
				"the source augmentation sequence is short exact",
				By(h[0], h[1], h[2], At(GodementFirstComparisonRow, R, C, J, X, P, a, F, res))),
			Case(
				"the target augmentation sequence is short exact",
				By(h[0], h[1], h[3], At(GodementFirstComparisonRow, R, C, J, X, P, a, G, r))),
			Case(
				"the middle vertical map is a sheaf map",
				By(middle)),
			Case(
				"the cycle vertical map is a sheaf map",
				By(
					h[0],
					eachPoint,
					preF,
					preG,
					h[4],
					At(godement_coefficients.GodementCycleCoefficientSheafMap, R, C, X, P, a, F, res, G, r, φ, J))),
			Case(
				"the unit square commutes",
				Derive(func(c *Argument) {
					W, s := c.FixAs[A]("W"), c.FixAs[D]("s")
					in := c.Conjuncts(
						c.Assume(),
						"the object",
						"the coefficient section")
					padded := c.Have(
						"the cochain coefficient map carries the padded "+
							"unit of the section to the padded unit of its image",
						"«coefficientCochainAt»(W,0,«packUnit»(W,«iF»(W,s)))=( "+
							"    λk:num. COND(k=0,«iG»(W,φ(W,s)),«SG»(k,W).zero))",
						By(
							h[0],
							eachPoint,
							preF,
							preG,
							h[4],
							in[0],
							in[1],
							At(sheaf_cohomology.GodementZeroAugmentationMap, R, C, J, X, P, a, F, res, G, r, φ, W, s)))
					c.Show(
						"evaluating degree zero gives the unit square",
						By(Normalized, padded))
				})),
			Case(
				"the differential square commutes",
				Derive(func(c *Argument) {
					W, s := c.FixAs[A]("W"), c.FixAs[treeClass]("s")
					in := c.Conjuncts(
						c.Assume(),
						"the object",
						"the degree-zero class")
					c.Show(
						"read the coefficient chain map on the active classes",
						By(
							h[0],
							eachPoint,
							preF,
							preG,
							h[4],
							in[0],
							in[1],
							suc0,
							At(
								godement_coefficients.GodementClassCoefficientSquare,
								R,
								C,
								X,
								P,
								a,
								F,
								res,
								G,
								r,
								φ,
								J,
								zero,
								W,
								s)))
				}))))
	}),
})}

// GodementFirstComparisonRow — over conservative points a sheaf of modules, the
// degree-zero term of its Godement resolution and the degree-one cycles form a
// short exact sequence of sheaves 0 → F → G⁰ → Z¹ → 0: the cycles are a sheaf as
// a kernel, the units are one-to-one onto the kernel of the first differential,
// and a cycle is locally the differential of a degree-zero class.
var GodementFirstComparisonRow = godementFirstComparisonRowThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstComparisonRow",
	Key:  "prop_ae8ee4815bda11d0",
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
		},
		Conclusion: "site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    F, " +
			"    res, " +
			"    «godementTerm»(0), " +
			"    «godementRestriction»(0), " +
			"    «cycleModule», " +
			"    «godementRestriction»(1), " +
			"    «unitAt», " +
			"    «godementDifferential»(0))",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λW:A. " +
				"    group_kernel(«godementTerm»(2, W).zero, " +
				"        «godementTerm»(1, W).carrier, " +
				"        «godementDifferential»(1, W))"},
			{Name: "cycleModule", Text: "λW:A. restrict_module(«godementTerm»(1, W), «cycles»(W))"},
			{Name: "packOne", Text: "λW:A. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = 1, s, «godementTerm»(m, W).zero)"},
			{Name: "sectionComplex", Text: "godement_complex(R, C, X, P, a, F, res)"},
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
		coverage, points, sheaf Fact,
	) {
		zero, one, two := b.Ctx().Nat(0), b.Ctx().Nat(1), b.Ctx().Nat(2)
		data := b.Conjuncts(
			GroupPremises(coverage, points, sheaf, At(firstCechAugmentationData, R, C, J, X, P, a, F, res)),
			"the differentials are maps of sheaves",
			"the units are a map of sheaves",
			"the units are one-to-one",
			"the units are the kernel of the first differential")
		differentials, unitMap, unitInjective, unitKernel := data[0], data[1], data[2], data[3]
		degrees := b.Conjuncts(
			b.Have(
				"the first successor degrees",
				"0 + 1 = 1 ∧ 1 + 1 = 2 ∧ 0 + 1 + 1 = 2",
				ByArith()),
			"zero plus one is one",
			"one plus one is two",
			"zero plus one plus one is two")
		firstMap := b.Simplified(differentials.At(zero), Fwd(degrees[0]))
		secondMap := b.Simplified(differentials.At(one), Fwd(degrees[1]))
		pre := b.Have(
			"the original sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		u := b.TermAs[Fun2[A, D, treeClass]]("«unitAt»")
		G0, G1, G2 :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(1)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(2)")
		r0, r1, r2 :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(2)")
		d0, d1 :=
			b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)"),
			b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(1)")
		Z := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»")
		zeroSheaf := b.Have(
			"the degree-zero term is a sheaf",
			"module_site_sheaf(R,C,J,«godementTerm»(0),«godementRestriction»(0))",
			By(
				coverage,
				eachPoint,
				pre,
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, zero)))
		oneSheaf := b.Have(
			"the degree-one term is a sheaf",
			"module_site_sheaf(R,C,J,«godementTerm»(1),«godementRestriction»(1))",
			By(
				coverage,
				eachPoint,
				pre,
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, one)))
		twoSheaf := b.Have(
			"the degree-two term is a sheaf",
			"module_site_sheaf(R,C,J,«godementTerm»(2),«godementRestriction»(2))",
			By(
				coverage,
				eachPoint,
				pre,
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, two)))
		ker := b.Have(
			"the degree-one cycle modules form a sheaf",
			"module_site_sheaf(R,C,J,«cycleModule»,«godementRestriction»(1))",
			By(coverage, oneSheaf, twoSheaf, secondMap, At(site.KernelSheaf, R, C, J, G1, r1, G2, r2, d1)))
		firstLinear, firstNatural :=
			site.SheafMapLinear.Read(firstMap).AsFact(), site.SheafMapNatural.Read(firstMap).AsFact()
		secondLinear := site.SheafMapLinear.Read(secondMap).AsFact()
		unitLinear := site.SheafMapLinear.Read(unitMap).AsFact()
		theKernel := b.Have(
			"the cycle module carrier consists of the degree-one classes killed by the differential",
			"∀W:A. ∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
				"    s∈«cycleModule»(W).carrier ⇔ "+
				"    s∈«godementTerm»(1,W).carrier ∧ «godementDifferential»(1,W,s)=«godementTerm»(2,W).zero",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(group_homomorphism.InKernel)),
			Basic())
		linear := b.Have(
			"the first differential corestricts linearly to the cycles",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(0, W), " +
					"    «cycleModule»(W), " +
					"    «godementDifferential»(0, W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				obj := c.Assume()
				hd := c.Have(
					"the first differential is linear at the object",
					"module_homomorphism(R,«godementTerm»(0,W),«godementTerm»(1,W),«godementDifferential»(0,W))",
					By(obj, firstLinear.At(W)))
				cycleSub := c.Have(
					"the degree-one cycles are a submodule",
					"submodule(R,«godementTerm»(1,W),«cycles»(W))",
					By(
						obj,
						secondLinear.At(W),
						module_homomorphism.KernelSubmodule.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(1,W)"),
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(2,W)"),
							c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(1,W)"))))
				complex := c.Have(
					"the sections at the object form a cochain complex",
					"cochain_complex(R,«sectionComplex»(W))",
					By(
						coverage,
						eachPoint,
						pre,
						obj,
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, W)))
				into := c.Have(
					"the first differential takes degree-zero classes into cycles",
					Statement{
						Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"s ∈ «godementTerm»(0, W).carrier",
						},
						Conclusion: "«godementDifferential»(0, W, s) ∈ «cycles»(W)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[treeClass]("s")
						in := d.Assume()
						target := d.Have(
							"the image lies in the next degree",
							"«godementDifferential»(0,W,s)∈«godementTerm»(1,W).carrier",
							By(in, module_homomorphism.HomIn.Read(hd).AsFact().At(s)))
						killed := d.Have(
							"the second differential kills the image",
							"«godementDifferential»(1,W,«godementDifferential»(0,W,s))=«godementTerm»(2,W).zero",
							By(
								in,
								complex,
								degrees[0],
								degrees[2],
								At(godement_complex.GodementClassCoboundaryTwice, R, C, X, P, a, F, res, zero, W, s)))
						d.Show(
							"both conditions give membership in the cycles",
							By(
								target,
								killed,
								group_homomorphism.InKernel.At(
									d.TermAs[treeClass]("«godementTerm»(2,W).zero"),
									d.TermAs[Set[treeClass]]("«godementTerm»(1,W).carrier"),
									d.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(1,W)"),
									d.TermAs[treeClass]("«godementDifferential»(0,W,s)"))))
					}))
				c.Show(
					"corestrict the first linear differential",
					By(
						hd,
						cycleSub,
						into,
						module_homomorphism.HomCorestrict.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0,W)"),
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(1,W)"),
							c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(0,W)"),
							c.TermAs[Set[treeClass]]("«cycles»(W)"))))
			}))
		p := b.Have(
			"the first differential with target in the cycles is a sheaf map",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(0),«godementRestriction»(0),«cycleModule»,«godementRestriction»(1),«godementDifferential»( "+
				"        0))",
			By(linear, firstNatural, site.SiteSheafMapDef.At(R, C, G0, r0, Z, r1, d0)))
		exact := b.Have(
			"the units are one-to-one, and their image is the kernel of the first differential",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "injective_on(F(W).carrier, «unitAt»(W)) ∧ " +
					"exact_at(«cycleModule»(W).zero, " +
					"    F(W).carrier, " +
					"    «godementTerm»(0, W).carrier, " +
					"    «unitAt»(W), " +
					"    «godementDifferential»(0, W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				obj := c.Assume()
				unitHom := c.Have(
					"the units over W are linear",
					"module_homomorphism(R,F(W),«godementTerm»(0,W),«unitAt»(W))",
					By(obj, unitLinear.At(W)))
				sameZero := c.Have(
					"the cycles have the zero of the degree-one term",
					"«cycleModule»(W).zero=«godementTerm»(1,W).zero",
					Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModZeroDef)),
					Basic())
				units := c.Have(
					"a unit is a class the first differential kills",
					Statement{
						Binders: "∀x:D.",
						Hypotheses: []string{
							"x ∈ F(W).carrier",
						},
						Conclusion: "«unitAt»(W, x) ∈ «godementTerm»(0, W).carrier ∧ " +
							"«godementDifferential»(0, W, «unitAt»(W, x)) = «cycleModule»(W).zero",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[D]("x")
						in := d.Assume()
						class := d.Have(
							"the unit of x is a degree-zero class",
							"«unitAt»(W,x)∈«godementTerm»(0,W).carrier",
							By(in, module_homomorphism.HomIn.Read(unitHom).AsFact().At(x)))
						fromSection := d.Have(
							"it comes from a section",
							"∃y:D. y∈F(W).carrier ∧ «unitAt»(W,y)=«unitAt»(W,x)",
							Derive(func(e *Argument) {
								e.Take(x)
								e.Show(
									"x itself",
									By(in))
							}))
						d.Show(
							"so the first differential kills it",
							By(obj, class, fromSection, sameZero, unitKernel.At(W, d.TermAs[treeClass]("«unitAt»(W,x)"))))
					}))
				killed := c.Have(
					"a class the first differential kills is a unit",
					Statement{
						Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"s ∈ «godementTerm»(0, W).carrier",
							"«godementDifferential»(0, W, s) = «cycleModule»(W).zero",
						},
						Conclusion: "∃x:D. x ∈ F(W).carrier ∧ «unitAt»(W, x) = s",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[treeClass]("s")
						d.Show(
							"the units are onto the kernel",
							By(obj, d.Assume(), sameZero, unitKernel.At(W, s)))
					}))
				c.Do(SplitConj(
					Case(
						"the units are one-to-one",
						By(obj, unitInjective.At(W))),
					Case(
						"their image is the kernel of the first differential",
						By(
							units,
							killed,
							module_homomorphism.ExactAtElementwise.At(
								c.TermAs[treeClass]("«cycleModule»(W).zero"),
								c.TermAs[Set[D]]("F(W).carrier"),
								c.TermAs[Set[treeClass]]("«godementTerm»(0,W).carrier"),
								c.TermAs[Fun[D, treeClass]]("«unitAt»(W)"),
								c.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(0,W)"))))))
			}))
		local := b.Have(
			"a section of the cycles lifts over a covering family",
			Statement{
				Binders: "∀W:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"s ∈ «cycleModule»(W).carrier",
				},
				Conclusion: "∃S:set(M). " +
					"    S ∈ J(W) ∧ " +
					"    (∀f:M. " +
					"        f ∈ S ⇒ " +
					"        ∃x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"            x ∈ «godementTerm»(0, C.source(f)).carrier ∧ " +
					"            «godementDifferential»(0, C.source(f), x) = «godementRestriction»(1, f, s))",
			},
			Derive(func(c *Argument) {
				W, s := c.FixAs[A]("W"), c.FixAs[treeClass]("s")
				in := c.Conjuncts(
					c.Assume(),
					"the object",
					"the cycle section")
				data := c.Have(
					"the cycle is in the term and killed by its differential",
					"s∈«godementTerm»(1,W).carrier ∧ «godementDifferential»(1,W,s)=«godementTerm»(2,W).zero",
					By(in[1], theKernel.At(W, s)))
				beta := c.TermAs[cochainTreeFamily]("«packOne»(W,s)")
				cocycle := c.Have(
					"inserting the section gives a cochain cocycle",
					"«packOne»(W,s)∈cocycles(«sectionComplex»(W),1)",
					By(
						data,
						At(godement_complex.GodementClassPackedCocycle, R, C, X, P, a, F, res, one, W, s),
						degrees[1]))
				cover, _, lifts := c.Obtain2As[Set[M], Fun[M, treeClass]](
					"take a cover with local primitives for the inserted cocycle",
					"∃S:set(M). ∃v:(M→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
						"    S∈J(W) ∧ "+
						"    (∀f:M. "+
						"        f∈S ⇒ "+
						"        v(f)∈«godementTerm»(0,C.source(f)).carrier ∧ "+
						"        «godementDifferential»(0,C.source(f),v(f))=«godementRestriction»(1,f,s))",
					By(
						coverage,
						points,
						pre,
						in[0],
						cocycle,
						At(godementCoverLocalValues, R, C, J, X, P, a, F, res, W, beta)))
				lift := c.Conjuncts(
					lifts,
					"the chosen covering family",
					"the primitive on each arrow")
				c.Take(cover)
				c.Do(SplitConj(
					Case(
						"use the chosen covering family",
						By(lift[0])),
					Case(
						"the chosen sections are local lifts",
						Derive(func(d *Argument) {
							f := d.FixAs[M]("f")
							in := d.Assume()
							x := d.TermAs[treeClass]("v(f)")
							d.Take(x)
							d.Show(
								"the primitive gives the local preimage",
								By(in, lift[1].At(f)))
						}))))
			}))
		b.Show(
			"the kernel, linearity and local surjectivity give the short exact sequence of sheaves",
			By(
				sheaf,
				zeroSheaf,
				ker,
				unitMap,
				p,
				exact,
				local,
				site.SiteShortExactDef.At(R, C, J, F, res, G0, r0, Z, r1, u, d0)))
	}),
})}

type localPrimitiveClass = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]

type localPrimitiveFamily = Fun[Nat, localPrimitiveClass]

// godementCoverLocalValues — a Godement 1-cocycle β over U has, on some
// covering family, degree-zero primitives whose differentials are the
// restrictions of β(1).
var godementCoverLocalValues = godementCoverLocalValuesThm{family.Add(registry.ProofEntry{
	Name: "godementCoverLocalValues",
	Key:  "prop_6446a99d5453a282",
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
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"β ∈ cocycles(«resolution»(U), 1)",
		},
		Conclusion: "∃S:set(M). ∃v:(M → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    S ∈ J(U) ∧ (∀f:M. f ∈ S ⇒ «localLift»(f, v(f)))",
		Abbrev: Abbrev{
			{Name: "resolution", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "localLift", Text: "λf:M. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    s ∈ «godementTerm»(0, C.source(f)).carrier ∧ " +
				"    «godementDifferential»(0, C.source(f), s) = «godementRestriction»(1, f, β(1))"},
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
		β *Arrow[Nat, localPrimitiveClass],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"the conservative points",
			"the coefficient presheaf",
			"the covered object",
			"the 1-cocycle")
		coverage := b.Conjuncts(
			b.Unfolded(hs[0], site.CoverageDef),
			"the category",
			"arrows of a cover",
			"identity covers",
			"cover pullbacks",
			"composite covers")
		eachPoint := site_points.ConservativePointsArePoints.Read(hs[1]).AsFact()
		zero := b.Ctx().Nat(0)
		successor := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		S, cover := b.ObtainAs[Set[M]](
			"choose a cover on which the cocycle is a coboundary",
			"∃S:set(M). "+
				"    S∈J(U) ∧ "+
				"    (∀f:M. "+
				"        f∈S ⇒ "+
				"        (λm:num. «godementRestriction»(m,f,β(m)))∈coboundaries(«resolution»(C.source(f)),1))",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[3],
				hs[4],
				At(godement_complex.GodementExactOnCover, R, C, J, X, P, a, F, res, zero, U, β)))
		coverData := b.Conjuncts(
			cover,
			"the family covers the object",
			"the restricted cocycles are coboundaries")
		preimages := b.Have(
			"there is a primitive value over each member of the cover",
			"∀f:M. f∈S ⇒ ∃s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). «localLift»(f,s)",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				in := c.Assume()
				arrow := c.Have(
					"the cover member is a morphism",
					"f∈C.morphisms",
					By(in, hs[3], coverData[0], coverage[1].At(U, S, f)))
				W := c.TermAs[A]("C.source(f)")
				source := c.Have(
					"the source of the cover member is an object",
					"C.source(f)∈C.objects",
					By(arrow, category.MorphismEnds.Read(coverage[0]).AsFact().At(f)))
				complex := c.Have(
					"the sections over the source form a cochain complex",
					"cochain_complex(R,«resolution»(C.source(f)))",
					By(
						hs[0],
						eachPoint,
						hs[2],
						source,
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, W)))
				successorBoundary := c.Have(
					"the restricted family is a boundary in the successor of degree zero",
					"(λm:num. «godementRestriction»(m,f,β(m)))∈coboundaries(«resolution»(C.source(f)),0+1)",
					successor.Rw(),
					By(in, coverData[1].At(f)))
				image := c.Have(
					"the boundary lies in the image of the degree-zero differential",
					"(λm:num. «godementRestriction»(m,f,β(m)))∈image(«resolution»(C.source(f)).d(0),«resolution»( "+
						"        C.source(f)).terms(0))",
					By(successorBoundary, cochain_complex.CoboundariesSucc.Read(complex).At(zero)))
				d := c.TermAs[Fun[localPrimitiveFamily, localPrimitiveFamily]]("«resolution»(C.source(f)).d(0)")
				terms := c.TermAs[Set[localPrimitiveFamily]]("«resolution»(C.source(f)).terms(0)")
				value := c.TermAs[localPrimitiveFamily]("λm:num. «godementRestriction»(m,f,β(m))")
				_, lift := c.ObtainAs[localPrimitiveFamily](
					"choose a degree-zero cochain with the prescribed differential",
					"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
						"    (λm:num. «godementRestriction»(m,f,β(m)))=«resolution»(C.source(f)).d(0,γ) ∧ "+
						"    γ∈«resolution»(C.source(f)).terms(0)",
					By(image, set_basic.InImage.At(d, terms, value)))
				liftData := c.Conjuncts(
					lift,
					"the prescribed coboundary",
					"the primitive cochain is supported in degree zero")
				valueIn := c.Have(
					"the active value of the primitive is a degree-zero section",
					"γ(0)∈«godementTerm»(0,C.source(f)).carrier",
					Simp(Fwd(godement_complex.GodementComplexDef), Fwd(chain_complex.ComplexTermsDef)),
					BySets(liftData[1]))
				read := c.Have(
					"at degree one the boundary equality gives the direct differential",
					"«godementDifferential»(0,C.source(f),γ(0))=«godementRestriction»(1,f,β(1))",
					Derive(func(e *Argument) {
						atOne := e.Have(
							"evaluate the given equality at degree one",
							"«resolution»(C.source(f)).d(0,γ,1)=«godementRestriction»(1,f,β(1))",
							liftData[0].RwRev(),
							Basic())
						readAtOne := e.Simplified(
							atOne,
							Fwd(godement_complex.GodementComplexDef),
							Fwd(chain_complex.ComplexDifferentialDef),
							Fwd(successor))
						e.Show(
							"the complex differential at degree one is the Godement differential",
							By(readAtOne))
					}))
				c.Take(c.TermAs[localPrimitiveClass]("γ(0)"))
				c.Show(
					"the active value solves the local differential equation",
					By(valueIn, read))
			}))
		v, choice := b.ObtainAs[Fun[M, localPrimitiveClass]](
			"choose a primitive at each member of the cover",
			"∃v:(M→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). ∀f:M. f∈S ⇒ «localLift»(f,v(f))",
			By(
				preimages,
				functions.ChooseOn.At(b.TermAs[Fun2[M, localPrimitiveClass, Bool]]("«localLift»"), S)))
		b.Take(S)
		b.Take(v)
		b.Show(
			"the chosen local values solve the differential equation",
			By(coverData[0], choice))
	}),
})}

type localCechTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// godementLocalCechPrimitive — those primitives, restricted along the tuples
// of degree zero, are a Čech 0-cochain of the degree-zero term whose
// differential at each tuple is the restriction of β(1).
var godementLocalCechPrimitive = godementLocalCechPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "godementLocalCechPrimitive",
	Key:  "prop_c03ab0114ede2ae2",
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
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"β ∈ cocycles(«resolution»(U), 1)",
			"∀f:M. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    f ∈ C.morphisms ∧ s ∈ «godementTerm»(0, C.target(f)).carrier ⇒ " +
				"    «godementDifferential»(0, C.source(f), «godementRestriction»(0, f, s)) = " +
				"    «godementRestriction»(1, f, «godementDifferential»(0, C.target(f), s))",
		},
		Conclusion: "∃S:set(M). " +
			"∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    S ∈ J(U) ∧ " +
			"    b ∈ «cechComplex»(S).terms(0) ∧ " +
			"    (∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, 0) ⇒ «primitiveEquation»(t, b(t)))",
		Abbrev: Abbrev{
			{Name: "resolution", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "localLift", Text: "λf:M. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    s ∈ «godementTerm»(0, C.source(f)).carrier ∧ " +
				"    «godementDifferential»(0, C.source(f), s) = «godementRestriction»(1, f, β(1))"},
			{Name: "termAt", Text: "λn:num. λW:A. «godementTerm»(n, W)"},
			{Name: "member", Text: "λt:prod(num, num → prod(M, M)). fst(snd(t, 0))"},
			{Name: "leg", Text: "λt:prod(num, num → prod(M, M)). snd(snd(t, 0))"},
			{Name: "cechComplex", Text: "site_cech_complex(R, C, «termAt»(0), «godementRestriction»(0))"},
			{Name: "primitiveEquation", Text: "λt:prod(num, num → prod(M, M)). " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    «godementDifferential»(0, overlap_source(C, t), s) = " +
				"    «godementRestriction»(1, C.compose(«member»(t), «leg»(t)), β(1))"},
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
		β *Arrow[Nat, localPrimitiveClass],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"the conservative points",
			"the coefficient presheaf",
			"the covered object",
			"the 1-cocycle",
			"the differential restriction square")
		coverage := b.Conjuncts(
			b.Unfolded(hs[0], site.CoverageDef),
			"the category",
			"arrows of a cover",
			"identity covers",
			"cover pullbacks",
			"composite covers")
		eachPoint := site_points.ConservativePointsArePoints.Read(hs[1]).AsFact()
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		carriers := b.Have(
			"the carriers of every term form a presheaf",
			"∀d:num. site_presheaf(C, λW:A. «termAt»(d, W).carrier, «godementRestriction»(d))",
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				level := c.TermAs[Fun[A, ModuleOps[B, localPrimitiveClass]]]("«termAt»(d)")
				restrictions := c.TermAs[Fun2[M, localPrimitiveClass, localPrimitiveClass]](
					"«godementRestriction»(d)")
				pre := c.Have(
					"the term is a module presheaf",
					"module_site_presheaf(R, C, «termAt»(d), «godementRestriction»(d))",
					By(
						hs[0],
						eachPoint,
						hs[2],
						At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, d),
						site.ModuleSiteSheafDef.At(R, C, J, level, restrictions)))
				c.Show(
					"so its carriers form a presheaf",
					By(site.ModulePresheafSets.Read(pre)))
			}))
		degreeZero := b.Conjuncts(
			b.Unfolded(carriers.At(zero), site.SitePresheafDef),
			"the category of the degree-zero term",
			"carrier restriction in degree zero",
			"identity restriction in degree zero",
			"composition of restrictions in degree zero")
		degreeOne := b.Conjuncts(
			b.Unfolded(carriers.At(one), site.SitePresheafDef),
			"the category of the degree-one term",
			"carrier restriction in degree one",
			"identity restriction in degree one",
			"composition of restrictions in degree one")
		inTerm := b.Have(
			"the cocycle belongs to the degree-one term",
			"β∈«resolution»(U).terms(1)",
			BySets(
				hs[4],
				cochain_complex.CocyclesDef.At(
					b.TermAs[chain_complex.ComplexOps[B, localPrimitiveFamily]]("«resolution»(U)"), one)))
		active := b.Have(
			"the degree-one class is a section",
			"β(1)∈«godementTerm»(1,U).carrier",
			Simp(Fwd(godement_complex.GodementComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			BySets(inTerm))
		S, _, values := b.Obtain2As[Set[M], Fun[M, localPrimitiveClass]](
			"choose local primitives on one cover",
			"∃S:set(M). ∃v:(M→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
				"    S∈J(U) ∧ (∀f:M. f∈S ⇒ «localLift»(f,v(f)))",
			By(hs[0], hs[1], hs[2], hs[3], hs[4], At(godementCoverLocalValues, R, C, J, X, P, a, F, res, U, β)))
		valueData := b.Conjuncts(
			values,
			"the chosen cover",
			"the local differential equations")
		arrows := b.Have(
			"each cover member is an arrow into the covered object",
			"∀f:M. f∈S ⇒ f∈C.morphisms ∧ C.target(f)=U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"use the arrow law of a covering family",
					By(c.Assume(), hs[3], valueData[0], coverage[1].At(U, S, f)))
			}))
		subset := b.Have(
			"the cover is a family of morphisms",
			"S⊆C.morphisms",
			BySets(arrows))
		cochain, value := b.LetAs[Fun[localCechTuple, localPrimitiveClass]](
			"w",
			"λt:prod(num,num→prod(M,M)). "+
				"    COND( "+
				"        t∈overlap_tuples(C,S,0),«godementRestriction»(0,«leg»(t),v(«member»(t))),«godementTerm»( "+
				"            0,overlap_source(C, t)).zero)")
		coordinates := b.Have(
			"each active cochain value is the restriction of the chosen primitive",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "w(t) = «godementRestriction»(0, «leg»(t), v(«member»(t)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[localCechTuple]("t")
				c.Show(
					"read the active case in the definition",
					By(c.Assume(), value))
			}))
		sections := b.Have(
			"on each zero tuple the chosen primitive restricts to a section",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "w(t) ∈ «godementTerm»(0, overlap_source(C, t)).carrier",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[localCechTuple]("t")
				in := c.Assume()
				legs := c.Conjuncts(
					GroupPremises(in, cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)),
					"the zero tuple",
					"the member",
					"the leg",
					"the target",
					"the source")
				f := c.TermAs[M]("«member»(t)")
				g := c.TermAs[M]("«leg»(t)")
				vf := c.TermAs[localPrimitiveClass]("v(«member»(t))")
				c.Show(
					"apply the carrier restriction law to the chosen section",
					By(
						in,
						legs[1],
						legs[2],
						legs[3],
						legs[4],
						coordinates.At(t),
						valueData[1].At(f),
						degreeZero[1].At(g, vf)))
			}))
		natural := b.Have(
			"the chosen family is natural under precomposition",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)). ∀h:M.",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
					"h ∈ C.morphisms",
					"C.target(h) = overlap_source(C, t)",
				},
				Conclusion: "w(overlap_pull(C, t, h)) = «godementRestriction»(0, h, w(t))",
			},
			Derive(func(c *Argument) {
				t, h := c.FixAs[localCechTuple]("t"), c.FixAs[M]("h")
				given := c.Conjuncts(
					c.Assume(),
					"the original tuple",
					"the pulling arrow",
					"its target")
				pulled := c.TermAs[localCechTuple]("overlap_pull(C,t,h)")
				legs := c.Conjuncts(
					GroupPremises(given[0], cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)),
					"the zero tuple",
					"the member",
					"the leg",
					"the target",
					"the source")
				pulledIn := c.Have(
					"the precomposed tuple is active",
					"overlap_pull(C,t,h)∈overlap_tuples(C,S,0)",
					By(
						coverage[0],
						subset,
						given[0],
						given[1],
						given[2],
						cech_complex.OverlapPullTuple.At(C, S, zero, t, h)))
				index := c.Have(
					"index zero is within the tuple",
					"0≤fst(t)",
					ByArith())
				first := c.Have(
					"the first coordinate stays and the leg is precomposed",
					"«member»(overlap_pull(C,t,h))=«member»(t) ∧ «leg»(overlap_pull(C,t,h))=C.compose(«leg»(t),h)",
					Simp(Fwd(cech_complex.OverlapPullDef), Fwd(pairs.Snd), Fwd(pairs.Fst), Fwd(index)),
					Basic())
				f, g := c.TermAs[M]("«member»(t)"), c.TermAs[M]("«leg»(t)")
				vf := c.TermAs[localPrimitiveClass]("v(«member»(t))")
				comp := c.Have(
					"restriction along the composite is iterated restriction",
					"«godementRestriction»(0,C.compose(«leg»(t),h),v(«member»(t))) = "+
						"«godementRestriction»(0,h,«godementRestriction»(0,«leg»(t),v(«member»(t))))",
					By(
						given[1],
						given[2],
						legs[1],
						legs[2],
						legs[3],
						legs[4],
						valueData[1].At(f),
						degreeZero[3].At(h, g, vf)))
				c.Show(
					"use the two active values and the composition law",
					By(given[0], pulledIn, first, comp, coordinates.At(t), coordinates.At(pulled)))
			}))
		inactive := b.Have(
			"off the tuples the cochain is zero",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∉ overlap_tuples(C, S, 0)",
				},
				Conclusion: "w(t) = «godementTerm»(0, overlap_source(C, t)).zero",
			},
			Derive(func(c *Argument) {
				c.FixAs[localCechTuple]("t")
				c.Show(
					"read the inactive case in the definition",
					By(c.Assume(), value))
			}))
		cochainIn := b.Have(
			"the zero cochain lies in the degree-zero term",
			"w∈«cechComplex»(S).terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(
				sections,
				inactive,
				natural,
				cech_complex.InSiteCechTerms.At(
					C,
					b.TermAs[Fun[A, ModuleOps[B, localPrimitiveClass]]]("«termAt»(0)"),
					b.TermAs[Fun2[M, localPrimitiveClass, localPrimitiveClass]]("«godementRestriction»(0)"),
					S,
					zero,
					cochain)))
		primitives := b.Have(
			"the cochain gives the required local primitives on all zero tuples",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,0) ⇒ «primitiveEquation»(t,w(t))",
			Derive(func(c *Argument) {
				t := c.FixAs[localCechTuple]("t")
				in := c.Assume()
				legs := c.Conjuncts(
					GroupPremises(in, cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)),
					"the zero tuple",
					"the member",
					"the leg",
					"the target",
					"the source")
				f, g := c.TermAs[M]("«member»(t)"), c.TermAs[M]("«leg»(t)")
				vf := c.TermAs[localPrimitiveClass]("v(«member»(t))")
				commutes := c.Have(
					"the differential of the restricted primitive is the restricted differential",
					"«godementDifferential»(0,overlap_source(C, t),w(t)) = "+
						"«godementRestriction»(1,«leg»(t),«godementDifferential»(0,C.source(«member»(t)),v(«member»(t))))",
					By(in, legs[1], legs[2], legs[3], legs[4], coordinates.At(t), valueData[1].At(f), hs[5].At(g, vf)))
				comp := c.Have(
					"the restrictions along the leg and member compose",
					"«godementRestriction»(1,C.compose(«member»(t),«leg»(t)),β(1)) = "+
						"«godementRestriction»(1,«leg»(t),«godementRestriction»(1,«member»(t),β(1)))",
					By(legs[1], legs[2], legs[3], active, arrows.At(f), degreeOne[3].At(g, f, β.Apply(one))))
				c.Show(
					"insert the local primitive equation and compose the restrictions",
					By(legs[1], commutes, comp, valueData[1].At(f)))
			}))
		b.Take(S)
		b.Take(cochain)
		b.Show(
			"the covering family and cochain satisfy the comparison equation",
			By(valueData[0], cochainIn, primitives))
	}),
})}

// godementCechComparisonWitness — a 1-cocycle β of the Godement resolution
// over U has a comparison witness: local primitives of β(1) on a covering
// family S make a 0-cochain b of the degree-zero term lifting the
// restrictions of β(1) along the row 0 → F → G⁰ → Z¹ → 0, so the Čech
// coboundary of b is the units of a Čech 1-cocycle c₀ of F, and c = −c₀ makes
// the negative Čech coboundary of b the units of c.
var godementCechComparisonWitness = godementCechComparisonWitnessThm{family.Add(registry.ProofEntry{
	Name: "godementCechComparisonWitness",
	Key:  "prop_40a08902b542a527",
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
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"β ∈ cocycles(godement_complex(R, C, X, P, a, F, res, U), 1)",
		},
		Conclusion: "∃S:set(M). " +
			"∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∃c:(prod(num, num → prod(M, M)) → D). " +
			"    S ∈ J(U) ∧ " +
			"    c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ " +
			"    «comparisonWitness»(β, S, b, c)",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "cycleModule", Text: "λW:A. " +
				"    restrict_module(«godementTerm»(1, W), " +
				"        group_kernel(«godementTerm»(2, W).zero, " +
				"            «godementTerm»(1, W).carrier, " +
				"            «godementDifferential»(1, W)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S)"},
			{Name: "coefficientCech", Text: "site_cech_complex(R, C, F, res, S)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		β *Arrow[Nat, treeClass],
		given Fact,
	) {
		type germCochain = Fun[augmentationCechTuple, treeClass]
		type coefficientCochain = Fun[augmentationCechTuple, D]
		h := arg.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the sheaf",
			"the object",
			"the Godement cocycle")
		pre := arg.Have(
			"the sheaf is a presheaf of modules",
			"module_site_presheaf(R, C, F, res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		points := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		successors := arg.Have(
			"the successors of zero and one",
			"0 + 1 = 1 ∧ 1 + 1 = 2",
			ByArith())
		data := arg.Conjuncts(
			GroupPremises(h[0], h[1], h[2], At(firstCechAugmentationData, R, C, J, X, P, a, F, res)),
			"the differentials are maps of sheaves",
			"the units are a map of sheaves",
			"the units are one-to-one",
			"the units are onto the kernel of the first differential")
		d0 := arg.Simplified(data[0].At(zero), Fwd(successors))
		row := arg.Have(
			"the sheaf, the degree-zero term and the degree-one cycles form a short exact sequence",
			"site_short_exact(R, "+
				"    C, "+
				"    J, "+
				"    F, "+
				"    res, "+
				"    «godementTerm»(0), "+
				"    «godementRestriction»(0), "+
				"    «cycleModule», "+
				"    «godementRestriction»(1), "+
				"    «unitAt», "+
				"    «godementDifferential»(0))",
			By(h[0], h[1], h[2], At(GodementFirstComparisonRow, R, C, J, X, P, a, F, res)))
		laws := arg.Conjuncts(
			arg.Unfolded(row, site.SiteShortExactDef),
			"the sheaf",
			"the degree-zero term",
			"the degree-one cycles",
			"the units",
			"the first differential",
			"injectivity and exactness over each object",
			"local surjectivity")
		G0, r0 :=
			arg.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			arg.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		Z1, r1 :=
			arg.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»"),
			arg.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		units, differential :=
			arg.TermAs[Fun2[A, D, treeClass]]("«unitAt»"),
			arg.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		preG0 := arg.Have(
			"the degree-zero term is a presheaf of modules",
			"module_site_presheaf(R, C, «godementTerm»(0), «godementRestriction»(0))",
			By(laws[1], site.ModuleSiteSheafDef.At(R, C, J, G0, r0)))
		preZ1 := arg.Have(
			"so are the degree-one cycles",
			"module_site_presheaf(R, C, «cycleModule», «godementRestriction»(1))",
			By(laws[2], site.ModuleSiteSheafDef.At(R, C, J, Z1, r1)))
		complex := arg.Have(
			"the Godement sections over U form a complex",
			"cochain_complex(R, godement_complex(R, C, X, P, a, F, res, U))",
			By(h[0], points, pre, h[3], At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		linear := arg.Have(
			"the differential of degree one is linear",
			"module_homomorphism(R, «godementTerm»(1, U), «godementTerm»(2, U), «godementDifferential»(1, U))",
			By(
				h[0],
				points,
				pre,
				h[3],
				successors,
				At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, U)))
		evaluation := arg.Have(
			"reading degree one is linear from the 1-cocycles to the degree-one cycles",
			"module_homomorphism(R, "+
				"    restrict_module(complex_module(godement_complex(R, C, X, P, a, F, res, U), 1), "+
				"        cocycles(godement_complex(R, C, X, P, a, F, res, U), 1)), "+
				"    «cycleModule»(U), "+
				"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(1))",
			By(
				complex,
				linear,
				successors,
				At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, one, U)))
		section := arg.Have(
			"β(1) is a cycle of degree one",
			"β(1) ∈ «cycleModule»(U).carrier",
			By(
				h[4],
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef,
				module_homomorphism.HomIn.Read(evaluation).AsFact().At(β)))
		S, b, primitive := arg.Obtain2As[Set[M], germCochain](
			"local primitives of β(1) on a covering family make a 0-cochain of the degree-zero term",
			"∃S:set(M). "+
				"∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). "+
				"    S ∈ J(U) ∧ "+
				"    b ∈ site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S).terms(0) ∧ "+
				"    (∀t:prod(num, num → prod(M, M)). "+
				"        t ∈ overlap_tuples(C, S, 0) ⇒ "+
				"        «godementDifferential»(0, overlap_source(C, t), b(t)) = "+
				"        «godementRestriction»(1, C.compose(fst(snd(t, 0)), snd(snd(t, 0))), β(1)))",
			By(
				h[0],
				h[1],
				pre,
				h[3],
				h[4],
				site.SheafMapNatural.Read(d0).AsFact(),
				At(godementLocalCechPrimitive, R, C, J, X, P, a, F, res, U, β)))
		prim := arg.Conjuncts(
			primitive,
			"the covering family",
			"the 0-cochain",
			"its differential is the restriction of β(1)")
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"a member of a covering family is a morphism",
					By(h[3], prim[0], e.Assume(), site.CoverageArrows.Read(h[0]).AsFact().At(U, S, f)))
			}))
		bTerms := arg.Simplified(
			prim[1],
			Fwd(cech_complex.SiteCechComplexDef),
			Fwd(chain_complex.ComplexTermsDef))
		cycleCech := arg.TermAs[chain_complex.ComplexOps[B, germCochain]](
			"site_cech_complex(R, C, «cycleModule», «godementRestriction»(1), S)")
		differentialCochains := arg.Have(
			"the first differential acts on Čech cochains",
			"cochain_map(R, "+
				"    «germCech», "+
				"    site_cech_complex(R, C, «cycleModule», «godementRestriction»(1), S), "+
				"    λn:num. site_cech_map(C, «cycleModule», S, «godementDifferential»(0)))",
			By(
				preG0,
				preZ1,
				arrows,
				laws[4],
				At(cech_complex.CechCochainMap, R, C, G0, r0, Z1, r1, S, differential)))
		differentialLinear := arg.Have(
			"it is linear on 0-cochains",
			"module_homomorphism(R, "+
				"    complex_module(«germCech», 0), "+
				"    complex_module(site_cech_complex(R, C, «cycleModule», «godementRestriction»(1), S), 0), "+
				"    site_cech_map(C, «cycleModule», S, «godementDifferential»(0)))",
			By(cochain_complex.CochainMapHom.Read(differentialCochains).AsFact().At(zero)))
		image := arg.Have(
			"its image of b is a 0-cochain of the cycles",
			"site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b) ∈ "+
				"site_cech_terms(C, «cycleModule», «godementRestriction»(1), S, 0)",
			By(
				prim[1],
				module_homomorphism.HomIn.Read(differentialLinear).AsFact().At(b),
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef))
		augmentationCocycle := arg.Have(
			"the restrictions of β(1) are a 0-cocycle of the cycles",
			"site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, β(1)) ∈ "+
				"cocycles(site_cech_complex(R, C, «cycleModule», «godementRestriction»(1), S), 0)",
			By(
				h[0],
				preZ1,
				h[3],
				prim[0],
				section,
				At(site.CoveringFamilyArrows, C, J, U, S),
				At(cech_complex.CechAugmentationCocycle, R, C, Z1, r1, U, S, β.Apply(one))))
		augmentation := arg.Have(
			"so they are a 0-cochain of the cycles",
			"site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, β(1)) ∈ "+
				"site_cech_terms(C, «cycleModule», «godementRestriction»(1), S, 0)",
			BySets(
				augmentationCocycle,
				cochain_complex.CocyclesDef.At(cycleCech, zero),
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef))
		atTuples := arg.Have(
			"the two agree at each tuple of degree zero",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b, t) = " +
					"site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, β(1), t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				degree := c.Have(
					"the tuple has degree zero",
					"fst(t) = 0",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, S, zero)))
				c.Show(
					"at the tuple both are the restriction of β(1)",
					Simp(
						Fwd(cech_complex.SiteCechMapDef),
						Fwd(cech_complex.SiteCechAugmentationDef),
						Fwd(degree),
						Fwd(in)),
					By(in, prim[2].At(t)))
			}))
		lift := arg.Have(
			"b lifts the restrictions of β(1) along the first differential",
			"site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b) = "+
				"site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, β(1))",
			By(
				image,
				augmentation,
				atTuples,
				At(
					cech_complex.CechCochainExtensionality,
					C,
					Z1,
					r1,
					S,
					zero,
					arg.TermAs[germCochain]("site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b)"),
					arg.TermAs[germCochain](
						"site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, β(1))"))))
		c0, connecting := arg.ObtainAs[coefficientCochain](
			"so the Čech coboundary of b is the units of a 1-cocycle of the sheaf",
			"∃c:(prod(num, num → prod(M, M)) → D). "+
				"    c ∈ cocycles(«coefficientCech», 1) ∧ "+
				"    site_cech_map(C, «godementTerm»(0), S, «unitAt», c) = «germCech».d(0, b)",
			By(
				h[0],
				row,
				h[3],
				prim[0],
				section,
				bTerms,
				lift,
				At(
					first_cech_sequence.CechLiftConnectingCocycle,
					R,
					C,
					J,
					F,
					res,
					G0,
					r0,
					Z1,
					r1,
					units,
					differential,
					U,
					β.Apply(one),
					S,
					b)))
		cocycle := arg.Conjuncts(
			connecting,
			"the 1-cocycle",
			"its units are the coboundary of b")
		coefficientComplex := arg.Have(
			"the Čech cochains of the sheaf form a complex",
			"cochain_complex(R, «coefficientCech»)",
			By(pre, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		cocycles := arg.Have(
			"its 1-cocycles are a submodule",
			"submodule(R, complex_module(«coefficientCech», 1), cocycles(«coefficientCech», 1))",
			By(cochain_complex.CocyclesSubmodule.Read(coefficientComplex).AsFact().At(one)))
		negative := arg.Have(
			"the negative of c₀ is a 1-cocycle",
			"«coefficientCech».neg(c) ∈ cocycles(«coefficientCech», 1)",
			By(
				cocycle[0],
				submodule.SubmoduleNeg.Read(cocycles).AsFact().At(c0),
				chain_complex.ComplexModuleDef,
				module_record.ModNegDef))
		unitCochains := arg.Have(
			"the units act on Čech cochains",
			"cochain_map(R, "+
				"    «coefficientCech», "+
				"    «germCech», "+
				"    λn:num. site_cech_map(C, «godementTerm»(0), S, «unitAt»))",
			By(pre, preG0, arrows, laws[3], At(cech_complex.CechCochainMap, R, C, F, res, G0, r0, S, units)))
		unitsLinear := arg.Have(
			"linearly in degree one",
			"module_homomorphism(R, "+
				"    complex_module(«coefficientCech», 1), "+
				"    complex_module(«germCech», 1), "+
				"    site_cech_map(C, «godementTerm»(0), S, «unitAt»))",
			By(cochain_complex.CochainMapHom.Read(unitCochains).AsFact().At(one)))
		cocycleTerm := arg.Have(
			"c₀ is a 1-cochain",
			"c ∈ complex_module(«coefficientCech», 1).carrier",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets(
				cocycle[0],
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, coefficientCochain]]("«coefficientCech»"), one)))
		negativeUnits := arg.Have(
			"the units of −c₀ are the negative Čech coboundary of b",
			"site_cech_map(C, «godementTerm»(0), S, «unitAt», «coefficientCech».neg(c)) = "+
				"«germCech».neg(«germCech».d(0, b))",
			By(
				cocycleTerm,
				cocycle[1],
				chain_complex.ComplexModuleDef,
				module_record.ModNegDef,
				module_homomorphism.HomNeg.Read(unitsLinear).AsFact().At(c0)))
		operations := arg.Conjuncts(
			At(cech_complex.CechDegreeOperations, R, C, G0, r0, S, one),
			"the cochains of degree one are the degree-one module",
			"its zero is zero at every tuple",
			"its operations are those of the sections at the tuples of degree one")
		pointwise := arg.Have(
			"at each tuple of degree one, the unit of −c₀ is the negative of the coboundary of b",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 1)",
				},
				Conclusion: "«unitAt»(overlap_source(C, t), «coefficientCech».neg(c, t)) = " +
					"«godementTerm»(0, overlap_source(C, t)).neg(«germCech».d(0, b, t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				degree := c.Have(
					"the tuple has degree one",
					"fst(t) = 1",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, S, one)))
				negation := c.Conjuncts(
					GroupPremises(in, operations[2].At(t)),
					"the sum at the tuple",
					"the negative at the tuple",
					"the scalar multiple at the tuple")[1]
				atT := c.Have(
					"the two cochains agree at the tuple",
					"site_cech_map(C, «godementTerm»(0), S, «unitAt», «coefficientCech».neg(c), t) = "+
						"«germCech».neg(«germCech».d(0, b), t)",
					By(Normalized, negativeUnits))
				c.Show(
					"read the units and the negative at the tuple",
					By(
						in,
						c.Simplified(atT, Fwd(cech_complex.SiteCechMapDef), Fwd(degree), Fwd(in)),
						chain_complex.ComplexModuleDef,
						module_record.ModNegDef,
						negation.At(c.TermAs[germCochain]("«germCech».d(0, b)"))))
			}))
		arg.Take(S)
		arg.Take(b)
		arg.Take(arg.TermAs[coefficientCochain]("«coefficientCech».neg(c)"))
		arg.Show(
			"S, b and −c₀ are a comparison witness for β",
			By(prim[0], negative, prim[1], prim[2], pointwise))
	}),
})}

// godementZeroCechAcyclic — the degree-zero Godement term has no Čech
// cohomology: reading the germs of the leaves is an isomorphism of presheaves
// onto the sheaf of families of germs, which has none, and an isomorphism
// carries the exactness of each Čech complex back.
var godementZeroCechAcyclic = godementZeroCechAcyclicThm{family.Add(registry.ProofEntry{
	Name: "godementZeroCechAcyclic",
	Key:  "prop_41361226e271bfd5",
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
			"decomposable_coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "cech_acyclic(R, C, J, «godementTerm»(0), «godementRestriction»(0))",
		Abbrev: Abbrev{
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "germsOfLeaves", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        ⋃{ " +
				"            site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res, fst(τ(«singlePath»(q))), fst(snd(τ(«singlePath»(q)))), snd(snd(τ(«singlePath»(q))))):set( " +
				"                prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ γ}, " +
				"        site_stalk(C, P(fst(q)), a(fst(q)), F, res).zero)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the decomposable coverage",
			"each index is a point",
			"the coefficient presheaf")
		coverage := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"the decompositions over covers")[0]
		zeroGerms := b.Conjuncts(
			GroupPremises(
				coverage, h[1], h[2], At(godement_terms.GodementDegreeZeroGerms, R, C, J, X, P, a, F, res)),
			"reading the germs of the leaves is an isomorphism over each object",
			"it commutes with the restrictions")
		G0, r0 :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		G, r :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		read := b.TermAs[Fun2[A, treeClass, germFamily]]("«germsOfLeaves»")
		pre0 := b.Have(
			"the degree-zero term is a presheaf of modules",
			"module_site_presheaf(R, C, «godementTerm»(0), «godementRestriction»(0))",
			By(
				coverage,
				h[1],
				h[2],
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, b.Ctx().Nat(0)),
				site.ModuleSiteSheafDef.At(R, C, J, G0, r0)))
		preG := b.Have(
			"so are the families of germs",
			"module_site_presheaf(R, C, «germFamilies», «germRestriction»)",
			By(
				site.CoverageCategory.Read(coverage).AsFact(),
				h[1],
				h[2],
				At(godement_germ_families.GodementFamiliesPresheaf, R, C, J, X, P, a, F, res)))
		iso := b.Have(
			"reading the germs of the leaves is an isomorphism of presheaves",
			"site_sheaf_isomorphism(R, "+
				"    C, "+
				"    «godementTerm»(0), "+
				"    «godementRestriction»(0), "+
				"    «germFamilies», "+
				"    «germRestriction», "+
				"    «germsOfLeaves»)",
			Simp(Fwd(site.SiteSheafIsomorphismDef), Fwd(site.SiteSheafMapDef)),
			SplitConjAll(
				Case(
					"it is linear over every object",
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						component := d.Have(
							"it is an isomorphism over W",
							"module_isomorphism(R, «godementTerm»(0, W), «germFamilies»(W), «germsOfLeaves»(W))",
							By(d.Assume(), zeroGerms[0].At(W)))
						d.Show(
							"an isomorphism is linear",
							By(
								component,
								module_homomorphism.ModuleIsomorphismDef.At(
									R,
									d.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0, W)"),
									d.TermAs[ModuleOps[B, germFamily]]("«germFamilies»(W)"),
									d.TermAs[Fun[treeClass, germFamily]]("«germsOfLeaves»(W)"))))
					})),
				Case(
					"it commutes with the restrictions",
					By(zeroGerms[1])),
				Case(
					"it is an isomorphism over every object",
					By(zeroGerms[0]))))
		acyclic := b.Have(
			"the families of germs have no Čech cohomology",
			"cech_acyclic(R, C, J, «germFamilies», «germRestriction»)",
			By(h[0], h[1], h[2], At(godement_germ_families.GodementCechAcyclic, R, C, J, X, P, a, F, res)))
		germsExact := b.Unfolded(acyclic, godement_germ_families.CechAcyclicDef)
		b.Do(Unfold(godement_germ_families.CechAcyclicDef))
		U, S, n := b.FixAs[A]("U"), b.FixAs[Set[M]]("S"), b.FixAs[Nat]("n")
		cover := b.Conjuncts(
			b.Assume(),
			"the object",
			"the covering family",
			"the positive degree")
		arrows := b.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"a member of a covering family is a morphism",
					By(cover[0], cover[1], e.Assume(), site.CoverageArrows.Read(coverage).AsFact().At(U, S, f)))
			}))
		exact := b.Have(
			"the Čech complex of the families of germs on S is exact in degree n",
			"cocycles(site_cech_complex(R, C, «germFamilies», «germRestriction», S), n) = "+
				"coboundaries(site_cech_complex(R, C, «germFamilies», «germRestriction», S), n)",
			By(cover[0], cover[1], cover[2], germsExact.At(U, S, n)))
		b.Show(
			"the isomorphism carries the exactness back to the degree-zero term",
			By(
				pre0,
				preG,
				iso,
				arrows,
				exact,
				At(cech_complex.CechExactTransport, R, C, G0, r0, G, r, read, S, n)))
	}),
})}
