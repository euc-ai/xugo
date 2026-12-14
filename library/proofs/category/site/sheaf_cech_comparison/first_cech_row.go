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
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_acyclic"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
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
		pre := site.ModuleSheafPresheaf.Read(h[2])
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
		preF := site.ModuleSheafPresheaf.Read(h[2])
		preG := site.ModuleSheafPresheaf.Read(h[3])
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

// GodementFirstComparisonRow is the augmented row of the Godement kernel sequences.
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
		successor := b.Have(
			"one has successor two",
			"1 + 1 = 2",
			ByArith())
		rows := b.Conjuncts(
			GroupPremises(coverage, points, sheaf,
				sheaf_cohomology.GodementKernelRows.At(R, C, J, X, P, a, F, res)),
			"the consecutive kernel rows",
			"the augmented row")
		b.Show(
			"use the augmented row in degrees zero and one",
			By(b.Simplified(rows[1], Fwd(successor))))
	}),
})}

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
		β *Arrow[Nat, treeClass],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"the conservative points",
			"the coefficient presheaf",
			"the covered object",
			"the 1-cocycle")
		coveringArrows := site.CoverageArrows.Read(hs[0]).AsFact()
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
					By(in, hs[3], coverData[0], coveringArrows.At(U, S, f)))
				W := c.TermAs[A]("C.source(f)")
				source := c.Have(
					"the source of the cover member is an object",
					"C.source(f)∈C.objects",
					By(arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(hs[0])).AsFact().At(f)))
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
				d := c.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«resolution»(C.source(f)).d(0)")
				terms := c.TermAs[Set[cochainTreeFamily]]("«resolution»(C.source(f)).terms(0)")
				value := c.TermAs[cochainTreeFamily]("λm:num. «godementRestriction»(m,f,β(m))")
				_, lift := c.ObtainAs[cochainTreeFamily](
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
					Simp(
						Fwd(godement_complex.GodementComplexDef),
						Fwd(cochain_complex.SupportedComplexDef),
						Fwd(chain_complex.ComplexTermsDef)),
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
							Fwd(cochain_complex.SupportedComplexDef),
							Fwd(chain_complex.ComplexDifferentialDef),
							Fwd(successor))
						e.Show(
							"the complex differential at degree one is the Godement differential",
							By(readAtOne))
					}))
				c.Take(c.TermAs[treeClass]("γ(0)"))
				c.Show(
					"the active value solves the local differential equation",
					By(valueIn, read))
			}))
		v, choice := b.ObtainAs[Fun[M, treeClass]](
			"choose a primitive at each member of the cover",
			"∃v:(M→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). ∀f:M. f∈S ⇒ «localLift»(f,v(f))",
			By(preimages, functions.ChooseOn.At(b.TermAs[Fun2[M, treeClass, Bool]]("«localLift»"), S)))
		b.Take(S)
		b.Take(v)
		b.Show(
			"the chosen local values solve the differential equation",
			By(coverData[0], choice))
	}),
})}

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
		β *Arrow[Nat, treeClass],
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
		coveringArrows := site.CoverageArrows.Read(hs[0]).AsFact()
		eachPoint := site_points.ConservativePointsArePoints.Read(hs[1]).AsFact()
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		carriers := b.Have(
			"the carriers of every term form a presheaf",
			"∀d:num. site_presheaf(C, λW:A. «termAt»(d, W).carrier, «godementRestriction»(d))",
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				level := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«termAt»(d)")
				restrictions := c.TermAs[Fun2[M, treeClass, treeClass]](
					"«godementRestriction»(d)")
				pre := c.Have(
					"the term is a module presheaf",
					"module_site_presheaf(R, C, «termAt»(d), «godementRestriction»(d))",
					By(
						hs[0],
						eachPoint,
						hs[2],
						At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, d),
						site.ModuleSheafPresheaf.At(R, C, J, level, restrictions)))
				c.Show(
					"so its carriers form a presheaf",
					By(site.ModulePresheafSets.Read(pre)))
			}))
		zeroSections := b.Have(
			"the carriers of the degree-zero term form a presheaf",
			"site_presheaf(C, λW:A. «termAt»(0, W).carrier, «godementRestriction»(0))",
			By(carriers.At(zero)))
		oneSections := b.Have(
			"so do those of the degree-one term",
			"site_presheaf(C, λW:A. «termAt»(1, W).carrier, «godementRestriction»(1))",
			By(carriers.At(one)))
		inTerm := b.Have(
			"the cocycle belongs to the degree-one term",
			"β∈«resolution»(U).terms(1)",
			BySets(
				hs[4],
				cochain_complex.CocyclesDef.At(
					b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«resolution»(U)"), one)))
		active := b.Have(
			"the degree-one class is a section",
			"β(1)∈«godementTerm»(1,U).carrier",
			Simp(
				Fwd(godement_complex.GodementComplexDef),
				Fwd(cochain_complex.SupportedComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			BySets(inTerm))
		S, _, values := b.Obtain2As[Set[M], Fun[M, treeClass]](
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
					By(c.Assume(), hs[3], valueData[0], coveringArrows.At(U, S, f)))
			}))
		subset := b.Have(
			"the cover is a family of morphisms",
			"S⊆C.morphisms",
			BySets(arrows))
		cochain, value := b.LetAs[Fun[overlapTuple, treeClass]](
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
				c.FixAs[overlapTuple]("t")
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
				t := c.FixAs[overlapTuple]("t")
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
				vf := c.TermAs[treeClass]("v(«member»(t))")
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
						site.PresheafRestricts.Read(zeroSections).AsFact().At(g, vf)))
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
				t, h := c.FixAs[overlapTuple]("t"), c.FixAs[M]("h")
				given := c.Conjuncts(
					c.Assume(),
					"the original tuple",
					"the pulling arrow",
					"its target")
				pulled := c.TermAs[overlapTuple]("overlap_pull(C,t,h)")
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
						site.CoverageCategory.Read(hs[0]),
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
				vf := c.TermAs[treeClass]("v(«member»(t))")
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
						site.PresheafCompose.Read(zeroSections).AsFact().At(h, g, vf)))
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
				c.FixAs[overlapTuple]("t")
				c.Show(
					"read the inactive case in the definition",
					By(c.Assume(), value))
			}))
		cochainIn := b.Have(
			"the zero cochain lies in the degree-zero term",
			"w∈«cechComplex»(S).terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexTerms)),
			By(
				sections,
				inactive,
				natural,
				cech_complex.InSiteCechTerms.At(
					C,
					b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«termAt»(0)"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
					S,
					zero,
					cochain)))
		primitives := b.Have(
			"the cochain gives the required local primitives on all zero tuples",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,0) ⇒ «primitiveEquation»(t,w(t))",
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				legs := c.Conjuncts(
					GroupPremises(in, cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)),
					"the zero tuple",
					"the member",
					"the leg",
					"the target",
					"the source")
				f, g := c.TermAs[M]("«member»(t)"), c.TermAs[M]("«leg»(t)")
				vf := c.TermAs[treeClass]("v(«member»(t))")
				commutes := c.Have(
					"the differential of the restricted primitive is the restricted differential",
					"«godementDifferential»(0,overlap_source(C, t),w(t)) = "+
						"«godementRestriction»(1,«leg»(t),«godementDifferential»(0,C.source(«member»(t)),v(«member»(t))))",
					By(in, legs[1], legs[2], legs[3], legs[4], coordinates.At(t), valueData[1].At(f), hs[5].At(g, vf)))
				comp := c.Have(
					"the restrictions along the leg and member compose",
					"«godementRestriction»(1,C.compose(«member»(t),«leg»(t)),β(1)) = "+
						"«godementRestriction»(1,«leg»(t),«godementRestriction»(1,«member»(t),β(1)))",
					By(
						legs[1],
						legs[2],
						legs[3],
						active,
						arrows.At(f),
						site.PresheafCompose.Read(oneSections).AsFact().At(g, f, β.Apply(one))))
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
		type germCochain = Fun[overlapTuple, treeClass]
		type coefficientCochain = Fun[overlapTuple, D]
		h := arg.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the sheaf",
			"the object",
			"the Godement cocycle")
		pre := site.ModuleSheafPresheaf.Read(h[2])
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
		G0, r0 :=
			arg.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			arg.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		Z1, r1 :=
			arg.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»"),
			arg.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		units, differential :=
			arg.TermAs[Fun2[A, D, treeClass]]("«unitAt»"),
			arg.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		preG0 := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row))
		preZ1 := site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(row))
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
		bTerms := arg.Simplified(prim[1], Fwd(cech_complex.SiteCechComplexTerms))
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
				site.ShortExactProjection.Read(row),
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
				cech_complex.SiteCechComplexTerms.At(R, C, Z1, r1, S)))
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
			BySets(augmentationCocycle, cochain_complex.CocyclesDef.At(cycleCech, zero)))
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
				t := c.FixAs[overlapTuple]("t")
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
			By(
				pre,
				preG0,
				arrows,
				site.ShortExactInclusion.Read(row),
				At(cech_complex.CechCochainMap, R, C, F, res, G0, r0, S, units)))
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
				t := c.FixAs[overlapTuple]("t")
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

// godementZeroCechAcyclic specializes Čech acyclicity of the terms to degree zero.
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
		cover, points, presheaf Fact,
	) {
		b.Show(
			"use Čech acyclicity of the zeroth term",
			By(
				cover,
				points,
				presheaf,
				godement_acyclic.GodementTermsCechAcyclic.At(R, C, J, X, P, a, F, res, b.TermAs[Nat]("0"))))
	}),
})}
