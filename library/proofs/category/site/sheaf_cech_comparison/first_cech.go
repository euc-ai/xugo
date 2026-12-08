// The first cohomology of a sheaf is its first Čech cohomology. The
// connecting map of the row 0 → F → G⁰ → Z¹ → 0 (first_cech_row.go) is onto
// the first Čech cohomology of F with kernel d(G⁰(U)), so the signed map
// β ↦ δ(−β(1)) induces an isomorphism from H¹(U, F); the comparison
// sheaf_cech_comparison takes a class to the Čech class of any comparison
// witness of a cocycle in it, and that class is the signed connecting value.
// The comparison is natural in the sheaf, and it carries the connecting map
// of the long exact sequence to that of Čech cohomology: the two lifts the
// connecting maps take differ by a primitive (first_cech_lifts.go) that
// makes the Čech cocycle a comparison witness of the Godement connecting
// cocycle.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstCohomologyIsCech — the first cohomology of a sheaf is its first Čech
// cohomology: the connecting map of the row 0 → F → G⁰ → Z¹ → 0 of the
// sheaf, the degree-zero Godement term and its degree-one cycles, is onto
// the first Čech cohomology of F because G⁰ has none, and its kernel is
// d(G⁰(U)), so it induces an isomorphism from H¹(U, F); this comparison is
// natural in the sheaf and carries the connecting map of the long exact
// sequence to that of Čech cohomology.
var FirstCohomologyIsCech = firstCohomologyIsCechThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyIsCech",
	Key:  "prop_4bfeafba1292784d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, 1), " +
			"    site_first_cohomology(R, C, J, F, res, U), " +
			"    sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)) ∧ " +
			"(∀K:(A → module_ops(B, E)). ∀r:(M → E → E). ∀φ:(A → D → E). " +
			"    module_site_sheaf(R, C, J, K, r) ∧ site_sheaf_map(R, C, F, res, K, r, φ) ⇒ " +
			"    ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, 1).carrier ⇒ " +
			"        sheaf_cech_comparison(R, " +
			"            C, " +
			"            J, " +
			"            X, " +
			"            P, " +
			"            a, " +
			"            K, " +
			"            r, " +
			"            U, " +
			"            cohomology_map(godement_complex(R, C, X, P, a, K, r, U), " +
			"                λn:num. godement_complex_map(R, C, X, P, a, K, r, U, φ), " +
			"                1, " +
			"                κ)) = " +
			"        site_first_cohomology_map(R, " +
			"            C, " +
			"            J, " +
			"            K, " +
			"            r, " +
			"            U, " +
			"            φ, " +
			"            sheaf_cech_comparison(R, C, J, X, P, a, F, res, U, κ))) ∧ " +
			"(∀K:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀L:(A → module_ops(B, H)). " +
			"∀v:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"    site_short_exact(R, C, J, F, res, K, r, L, v, i, p) ⇒ " +
			"    ∀x:H. " +
			"        x ∈ L(U).carrier ⇒ " +
			"        sheaf_cech_comparison(R, " +
			"            C, " +
			"            J, " +
			"            X, " +
			"            P, " +
			"            a, " +
			"            F, " +
			"            res, " +
			"            U, " +
			"            coconnecting_hom(godement_complex(R, C, X, P, a, F, res, U), " +
			"                godement_complex(R, C, X, P, a, K, r, U), " +
			"                λn:num. godement_complex_map(R, C, X, P, a, K, r, U, i), " +
			"                λn:num. godement_complex_map(R, C, X, P, a, L, v, U, p), " +
			"                0, " +
			"                {λm:num. " +
			"                    COND(m = 0, " +
			"                        godement_unit(R, C, X, P, a, L, v, U, x), " +
			"                        godement_module(R, C, X, P, a, L, v, m, U).zero)})) = " +
			"        site_connecting_map(R, C, J, F, res, K, r, L, v, i, p, U, x))",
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the decomposable coverage",
			"the conservative points",
			"the sheaf",
			"the object")
		b.Do(SplitConjAll(
			Case(
				"the comparison is a module isomorphism",
				By(given, At(GodementFirstCechIsomorphism, R, C, J, X, P, a, F, res, U))),
			Case(
				"the comparison is natural in the sheaf",
				Derive(func(c *Argument) {
					K := c.FixAs[Fun[A, ModuleOps[B, E]]]("K")
					r := c.FixAs[Fun2[M, E, E]]("r")
					phi := c.FixAs[Fun2[A, D, E]]("φ")
					in := c.Conjuncts(
						c.Assume(),
						"the target sheaf",
						"the coefficient morphism")
					c.Show(
						"use the morphism of degree-one augmentation sequences",
						By(
							h[0],
							h[1],
							h[2],
							in[0],
							in[1],
							h[3],
							At(firstCechComparisonNaturality, R, C, X, P, a, F, res, K, r, phi, J, U)))
				})),
			Case(
				"the comparison carries the connecting map to the Čech connecting map",
				Derive(func(c *Argument) {
					K := c.FixAs[Fun[A, ModuleOps[B, E]]]("K")
					r := c.FixAs[Fun2[M, E, E]]("r")
					L := c.FixAs[Fun[A, ModuleOps[B, H]]]("L")
					v := c.FixAs[Fun2[M, H, H]]("v")
					i := c.FixAs[Fun2[A, D, E]]("i")
					p := c.FixAs[Fun2[A, E, H]]("p")
					exact := c.Assume()
					x := c.FixAs[H]("x")
					c.Show(
						"the two connecting maps use the same covering cocycle",
						By(
							h[0],
							h[1],
							exact,
							h[3],
							c.Assume(),
							At(firstCechComparisonConnecting, R, C, J, X, P, a, F, res, K, r, L, v, i, p, U, x)))
				}))))
	}),
	Reading: "The comparison goes from the cohomology of the resolution to Čech cohomology. " +
		"The third clause takes F as the kernel of a short exact sequence with middle K and " +
		"quotient L: the class of the 0-cocycle of the quotient that the section x is, a one-point " +
		"set, goes under cohomology_long_exact's connecting map to a class whose comparison is " +
		"first_cech_sequence's connecting class of x. The sign in sheaf_cech_comparison is the one " +
		"that makes this an equality. The decompositions of the coverage are read in one place: " +
		"GodementCechAcyclic, through which G⁰ has no first Čech cohomology and the connecting map " +
		"is onto; the comparison witnesses and both connecting maps read none. The comparison " +
		"takes the opposite of the Čech differential of a local primitive: with that sign the two " +
		"connecting maps agree, and with the other they would differ by a sign.",
})}

// GodementFirstCechIsomorphism — the comparison is an isomorphism from the first
// cohomology of the resolution over U to the first Čech cohomology at U,
// the map induced by the signed connecting map of the row
// 0 → F → G⁰ → Z¹ → 0: that connecting map is onto because the degree-zero
// term G⁰ has no first Čech cohomology, its kernel is the image d(G⁰(U)),
// and every Godement 1-cocycle has a comparison witness whose class is the
// connecting value.
var GodementFirstCechIsomorphism = godementFirstCechIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstCechIsomorphism",
	Key:  "prop_4f2ebb2f97862486",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, «derived», «cech», «comparison») ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «derived».carrier ⇒ «comparison»(κ) = induced_map(«signed», κ)) ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «derived».carrier ∧ β ∈ κ ⇒ «comparison»(κ) = «signed»(β))",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0))"},
			{Name: "coefficientCech", Text: "site_cech_complex(R, C, F, res)"},
			{Name: "rawClass", Text: "site_cech_class(R, C, J, F, res, U)"},
			{Name: "cycleModule", Text: "λW:A. " +
				"    restrict_module(«godementTerm»(1, W), " +
				"        group_kernel(«godementTerm»(2, W).zero, " +
				"            «godementTerm»(1, W).carrier, " +
				"            «godementDifferential»(1, W)))"},
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "derived", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, 1)"},
			{Name: "cech", Text: "site_first_cohomology(R, C, J, F, res, U)"},
			{Name: "quotientMap", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «cycleModule», " +
				"    «godementRestriction»(1), " +
				"    «unitAt», " +
				"    «godementDifferential»(0), " +
				"    U)"},
			{Name: "negativeActive", Text: "λβ:(num → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «cycleModule»(U).neg(β(1))"},
			{Name: "signed", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «quotientMap»(«negativeActive»(β))"},
			{Name: "comparison", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)"},
			{Name: "fits", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"        «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"        «unitAt»(overlap_source(C, t), c(t)) = " +
				"        «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t)))"},
			{Name: "ordinaryLift", Text: "λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b) = " +
				"    site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, s) ∧ " +
				"    site_cech_map(C, «godementTerm»(0), S, «unitAt», c) = «germCech»(S).d(0, b)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the decomposable coverage",
			"the conservative points",
			"the sheaf",
			"the object")
		coverage := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"the overlap decompositions")[0]
		pre := b.Have(
			"the sheaf is a presheaf of modules",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		points := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		successors := b.Have(
			"the successors of zero and one",
			"0+1=1 ∧ 0+1+1=2 ∧ 1+1=2",
			ByArith())
		data := b.Conjuncts(
			GroupPremises(coverage, h[1], h[2], At(firstCechAugmentationData, R, C, J, X, P, a, F, res)),
			"the differentials are maps of sheaves",
			"the units are a map of sheaves",
			"the units are one-to-one",
			"the units are onto the kernel of the first differential")
		d1 := b.Simplified(data[0].At(one), Fwd(successors))
		row := b.Have(
			"the sheaf, the degree-zero term and the degree-one cycles form a short exact sequence",
			"site_short_exact( "+
				"    R,C,J,F,res,«godementTerm»(0),«godementRestriction»(0),«cycleModule»,«godementRestriction»(1),«unitAt»,«godementDifferential»( "+
				"        0))",
			By(coverage, h[1], h[2], At(GodementFirstComparisonRow, R, C, J, X, P, a, F, res)))
		complex := b.Have(
			"the Godement sections over U form a complex",
			"cochain_complex(R,«Q»)",
			By(
				coverage,
				points,
				pre,
				h[3],
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		G0 := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
		r0, r1 :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		differential := b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		units := b.TermAs[Fun2[A, D, treeClass]]("«unitAt»")
		Z1 := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»")
		T := b.TermAs[ModuleOps[B, comparisonCechClass]]("«cech»")
		delta := b.TermAs[Fun[treeClass, comparisonCechClass]]("«quotientMap»")
		linear := b.Have(
			"the differential of degree one is linear at U",
			"module_homomorphism(R,«godementTerm»(1,U),«godementTerm»(2,U),«godementDifferential»(1,U))",
			By(h[3], site.SheafMapLinear.Read(d1).AsFact().At(U)))
		acyclic := b.Have(
			"the degree-zero term has no Čech cohomology",
			"cech_acyclic(R,C,J,«godementTerm»(0),«godementRestriction»(0))",
			By(h[0], points, pre, At(godementZeroCechAcyclic, R, C, J, X, P, a, F, res)))
		trivial := b.Have(
			"in particular no first Čech cohomology at U",
			Statement{
				Binders: "∀γ:set(prod(set(M), " +
					"            prod(num, num → prod(M, M)) → " +
					"            set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))).",
				Hypotheses: []string{
					"γ ∈ site_first_cohomology(R, C, J, «godementTerm»(0), «godementRestriction»(0), U).carrier",
				},
				Conclusion: "γ = " +
					"site_first_cohomology(R, C, J, «godementTerm»(0), «godementRestriction»(0), U).zero",
			},
			By(
				coverage,
				points,
				pre,
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, zero),
				h[3],
				acyclic,
				At(acyclicFirstCechTrivial, R, C, J, G0, r0, U)))
		onto := b.Conjuncts(
			GroupPremises(
				coverage,
				row,
				h[3],
				trivial,
				At(
					first_cech_sequence.CechConnectingOntoKernel,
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
					U)),
			"the connecting map is linear",
			"it is onto",
			"its kernel is the image of the degree-zero sections")
		quotient := b.Conjuncts(
			b.Have(
				"the signed connecting map induces an isomorphism and reads each representative",
				"module_isomorphism(R,«derived»,«cech»,induced_map(«signed»)) ∧ "+
					"(∀κ:set((num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))). "+
					"∀β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
					"    κ∈«derived».carrier ∧ β∈κ ⇒ β∈cocycles(«Q»,1) ∧ induced_map(«signed»,κ)=«signed»(β))",
				Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
				By(
					complex,
					linear,
					onto[0],
					onto[1],
					onto[2],
					successors,
					At(godementConnectingQuotient, R, C, X, P, a, F, res, zero, U, T, delta))),
			"the signed quotient isomorphism",
			"the signed quotient reads representatives")
		witnesses := b.Have(
			"every degree-one cocycle has a comparison witness",
			Statement{
				Binders: "∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"β ∈ cocycles(«Q», 1)",
				},
				Conclusion: "∃S:set(M). " +
					"∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"∃c:(prod(num, num → prod(M, M)) → D). " +
					"    S ∈ J(U) ∧ c ∈ cocycles(«coefficientCech»(S), 1) ∧ «fits»(β, S, b, c)",
			},
			Derive(func(c *Argument) {
				beta := c.FixAs[cochainTreeFamily]("β")
				c.Show(
					"build it from local primitives",
					By(
						coverage,
						h[1],
						h[2],
						h[3],
						c.Assume(),
						At(godementCechComparisonWitness, R, C, J, X, P, a, F, res, U, beta)))
			}))
		values := b.Have(
			"the connecting map takes a cycle with an ordinary lift to the class of its cocycle",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀S:set(M). " +
					"∀b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"∀c:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"s ∈ «cycleModule»(U).carrier",
					"S ∈ J(U)",
					"c ∈ cocycles(«coefficientCech»(S), 1)",
					"«ordinaryLift»(s, S, b, c)",
				},
				Conclusion: "«quotientMap»(s) = «rawClass»(S, c)",
			},
			Derive(func(c *Argument) {
				s, S, lift, cocycle :=
					c.FixAs[treeClass]("s"),
					c.FixAs[Set[M]]("S"),
					c.FixAs[Fun[augmentationCechTuple, treeClass]]("b"),
					c.FixAs[Fun[augmentationCechTuple, D]]("c")
				parts := c.Conjuncts(
					c.Assume(),
					"the cycle",
					"the cover",
					"the cocycle",
					"the lift is a 0-cochain",
					"it lifts the restrictions of the cycle",
					"its coboundary is the units of the cocycle")
				exists := c.Have(
					"the cocycle has a lift",
					"∃v:(prod(num,num→prod(M,M))→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
						"    «ordinaryLift»(s,S,v,c)",
					Derive(func(d *Argument) {
						d.Take(lift)
						d.Show(
							"the given lift",
							By(parts[3], parts[4], parts[5]))
					}))
				c.Show(
					"the connecting value of the cycle is the class of the cocycle",
					By(
						coverage,
						row,
						h[3],
						parts[0],
						parts[1],
						parts[2],
						exists,
						At(
							first_cech_sequence.CechConnectingWitnessValue,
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
							s,
							S,
							cocycle)))
			}))
		b.Show(
			"the comparison is the signed connecting isomorphism",
			By(
				coverage,
				h[3],
				complex,
				row,
				linear,
				quotient[0],
				quotient[1],
				witnesses,
				values,
				At(cechComparisonFromConnecting, R, C, J, X, P, a, F, res, U)))
	}),
})}

// firstCechComparisonNaturality — the comparison is natural in the sheaf: a
// map of sheaves carries the comparison of a class to the comparison of its
// image.
var firstCechComparisonNaturality = firstCechComparisonNaturalityThm{family.Add(registry.ProofEntry{
	Name: "firstCechComparisonNaturality",
	Key:  "prop_94ea82b08ef6048b",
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
			"∀J:(A → set(set(M))). " +
			"∀U:A. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"U ∈ C.objects",
			"κ ∈ «derivedF».carrier",
		},
		Conclusion: "«compG»(«cohMap»(κ)) = «firstMap»(«compF»(κ))",
		Abbrev: Abbrev{
			{Name: "sourceComplexAt", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "targetComplexAt", Text: "godement_complex(R, C, X, P, a, G, res')"},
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
			{Name: "QF", Text: "«sourceComplexAt»(U)"},
			{Name: "QG", Text: "«targetComplexAt»(U)"},
			{Name: "derivedF", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, 1)"},
			{Name: "derivedG", Text: "sheaf_cohomology(R, C, X, P, a, G, res', U, 1)"},
			{Name: "compF", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)"},
			{Name: "compG", Text: "sheaf_cech_comparison(R, C, J, X, P, a, G, res', U)"},
			{Name: "cohMap", Text: "cohomology_map(«QG», «coefficientCochainAt»(U), 1)"},
			{Name: "firstMap", Text: "site_first_cohomology_map(R, C, J, G, res', U, φ)"},
			{Name: "deltaF", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «ZF», " +
				"    «godementRestriction»(1), " +
				"    «iF», " +
				"    «godementDifferential»(0), " +
				"    U)"},
			{Name: "deltaG", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    G, " +
				"    res', " +
				"    «SG»(0), " +
				"    «rG»(0), " +
				"    «ZG», " +
				"    «rG»(1), " +
				"    «iG», " +
				"    «targetDiff»(0), " +
				"    U)"},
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
		U *Expr[A],
		κ *Expr[Set[cochainTreeFamily]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the decomposable coverage",
			"the conservative points",
			"the source coefficient sheaf",
			"the target coefficient sheaf",
			"the coefficient morphism",
			"the object",
			"the class")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		coverage := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"the overlap decompositions")[0]
		preF := b.Have(
			"the source module sheaf is a presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		preG := b.Have(
			"the target module sheaf is a presheaf",
			"module_site_presheaf(R,C,G,res')",
			By(h[3], site.ModuleSiteSheafDef.At(R, C, J, G, r)))
		one := b.Ctx().Nat(1)
		first := b.Have(
			"the first successor is one",
			"0+1=1",
			ByArith())
		second := b.Have(
			"the second successor is two",
			"1+1=2",
			ByArith())
		morphism := b.Conjuncts(
			GroupPremises(
				coverage,
				h[1],
				h[2],
				h[3],
				h[4],
				At(firstCechAugmentationMorphism, R, C, X, P, a, F, res, G, r, φ, J)),
			"the source augmentation sequence",
			"the target augmentation sequence",
			"the degree-zero map",
			"the cycle map",
			"the unit square",
			"the differential square")
		SF0 := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
		SG0 := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«SG»(0)")
		ZF := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«ZF»")
		ZG := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«ZG»")
		rF0, rF1 :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		rG0, rG1 :=
			b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«rG»(0)"),
			b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«rG»(1)")
		iF, iG := b.TermAs[Fun2[A, D, treeClass]]("«iF»"), b.TermAs[Fun2[A, E, targetTreeClass]]("«iG»")
		pF, pG :=
			b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)"),
			b.TermAs[Fun2[A, targetTreeClass, targetTreeClass]]("«targetDiff»(0)")
		map0, map1 :=
			b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«termMap»(0)"),
			b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«termMap»(1)")
		seq := b.Conjuncts(
			GroupPremises(coverage, morphism[0], h[5], first_cech_sequence.CechFirstSequence.Inst(
				TypeBinder.BindB[B](),
				TypeBinder.BindA[A](),
				TypeBinder.BindM[M](),
				TypeBinder.BindD[D](),
				TypeBinder.BindE[treeClass](),
				TypeBinder.BindH[treeClass](),
				TypeBinder.BindI[E](),
				TypeBinder.BindN[targetTreeClass](),
				TypeBinder.BindZ[targetTreeClass]()).At(R, C, J, F, res, SF0, rF0, ZF, rF1, iF, pF, U)),
			"the source connecting map is linear",
			"the map induced by the inclusion is linear",
			"the map induced by the projection is linear",
			"exactness at quotient sections",
			"exactness at the first source Čech module",
			"exactness at the middle first Čech module",
			"naturality of the connecting map")
		natural := b.Have(
			"the connecting maps commute with the coefficient morphism of the augmentation sequences",
			Statement{
				Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «ZF»(U).carrier",
				},
				Conclusion: "«firstMap»(«deltaF»(s)) = «deltaG»(«termMap»(1, U, s))",
			},
			By(
				morphism[1],
				h[4],
				morphism[2],
				morphism[3],
				morphism[4],
				morphism[5],
				seq[6].At(G, r, SG0, rG0, ZG, rG1, iG, pG, φ, map0, map1)))
		readF := b.Conjuncts(
			GroupPremises(
				h[0], h[1], h[2], h[5], At(GodementFirstCechIsomorphism, R, C, J, X, P, a, F, res, U)),
			"the source comparison is an isomorphism",
			"the source comparison is the signed quotient map",
			"the source comparison reads each representative")[2]
		readG := b.Conjuncts(
			GroupPremises(h[0], h[1], h[3], h[5], At(GodementFirstCechIsomorphism, R, C, J, X, P, a, G, r, U)),
			"the target comparison is an isomorphism",
			"the target comparison is the signed quotient map",
			"the target comparison reads each representative")[2]
		coefficient := b.Conjuncts(
			GroupPremises(
				coverage,
				eachPoint,
				preF,
				preG,
				h[4],
				At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, F, res, G, r, φ, J, one)),
			"the source degree sheaf",
			"the target degree sheaf",
			"the cochain map over each object",
			"evaluation in degree one",
			"the degree-one term map")
		cochains := b.Conjuncts(
			GroupPremises(h[5], coefficient[2].At(U)),
			"the source complex",
			"the target complex",
			"the coefficient cochain map")
		value := b.Conjuncts(
			GroupPremises(h[5], coefficient[3].At(U)),
			"linearity of the active map",
			"the coefficient map read on the active class")[1]
		linear := b.Conjuncts(
			b.Unfolded(morphism[3], site.SiteSheafMapDef),
			"linearity of the cycle map",
			"naturality of the cycle map")[0]
		cycleMap := b.Have(
			"the cycle coefficient map is linear at the object",
			"module_homomorphism(R,«ZF»(U),«ZG»(U),«termMap»(1,U))",
			By(h[5], linear.At(U)))
		linearD := b.Have(
			"the source differential is linear at degree one",
			"module_homomorphism(R,«godementTerm»(1,U),«godementTerm»(2,U),«godementDifferential»(1,U))",
			By(
				coverage,
				eachPoint,
				preF,
				h[5],
				second,
				At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, U)))
		eval := b.Have(
			"evaluation on degree-one cocycles is linear to the cycle sections",
			"module_homomorphism( "+
				"    R,restrict_module(complex_module(«QF»,1),cocycles(«QF»,1)),«ZF»(U),λβ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β(1))",
			By(
				cochains[0],
				linearD,
				second,
				At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, one, U)))
		QF := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«QF»")
		QG := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«QG»")
		fm := b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]]("«coefficientCochainAt»(U)")
		kcoh := b.Simplified(h[6], Fwd(sheaf_cohomology.SheafCohomologyDef))
		class := b.Have(
			"κ is a class of the source sections",
			"κ∈cohomology(«QF»,1)",
			By(kcoh, first, cochain_complex.CohomologyClassCarrier.At(QF, one)))
		beta, rep := b.ObtainAs[cochainTreeFamily](
			"choose a cocycle representing the source class",
			"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β∈κ ∧ β∈cocycles(«QF»,1)",
			By(class, Read(cochain_complex.CohomologyClassRepresentative, cochains[0]).At(one, κ)))
		representative := b.Conjuncts(
			rep,
			"the representative belongs to the class",
			"the representative is a source cocycle")
		mapped := b.Have(
			"the mapped cocycle represents the image cohomology class",
			"«cohMap»(κ)∈«derivedG».carrier ∧ «coefficientCochainAt»(U,1,β)∈«cohMap»(κ)",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(
				cochains[1],
				cochains[2],
				class,
				representative[0],
				cochain_complex.CohomologyClassCarrier.At(QG, one),
				Read(cochain_complex.CohomologyMapRepresentative, cochains[0]).At(QG, fm, one, κ, beta)))
		mappedRep := b.Conjuncts(
			mapped,
			"the image lies in the target cohomology module",
			"the mapped cocycle lies in the image class")
		left := b.Have(
			"the source comparison reads the signed augmentation connecting class",
			"«compF»(κ)=«deltaF»(«ZF»(U).neg(β(1)))",
			By(h[6], representative[0], readF.At(κ, beta)))
		right := b.Have(
			"the target comparison reads the signed class of the image cocycle",
			"«compG»(«cohMap»(κ))=«deltaG»(«ZG»(U).neg(«termMap»(1,U,β(1))))",
			By(
				mappedRep[0],
				mappedRep[1],
				value.At(beta),
				readG.At(
					b.TermAs[Set[targetCochainTreeFamily]]("«cohMap»(κ)"),
					b.TermAs[targetCochainTreeFamily]("«coefficientCochainAt»(U,1,β)"))))
		cycle := b.Have(
			"the representing cocycle is in the cycle submodule carrier",
			"β∈restrict_module(complex_module(«QF»,1),cocycles(«QF»,1)).carrier",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			By(representative[1]))
		active := b.TermAs[treeClass]("β(1)")
		activeIn := b.Have(
			"its active class is a cycle section",
			"β(1)∈«ZF»(U).carrier",
			By(cycle, module_homomorphism.HomIn.Read(eval).AsFact().At(beta)))
		negIn := b.Have(
			"its negative active class is a cycle section",
			"«ZF»(U).neg(β(1))∈«ZF»(U).carrier",
			By(
				activeIn,
				group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(cycleMap))).AsFact().At(
					active)))
		neg := b.Have(
			"the coefficient map of cycles preserves negation",
			"«termMap»(1,U,«ZF»(U).neg(β(1)))=«ZG»(U).neg(«termMap»(1,U,β(1)))",
			By(
				activeIn,
				cycleMap,
				module_homomorphism.HomNeg.At(
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«ZF»(U)"),
					b.TermAs[ModuleOps[B, targetTreeClass]]("«ZG»(U)"),
					b.TermAs[Fun[treeClass, targetTreeClass]]("«termMap»(1,U)"),
					active)))
		b.Show(
			"connecting naturality on the negative cycle gives naturality of the comparison",
			By(negIn, neg, left, right, natural.At(b.TermAs[treeClass]("«ZF»(U).neg(β(1))"))))
	}),
})}

// firstCechComparisonConnecting — the comparison carries the connecting
// class of a section x of the quotient to the Čech connecting class of x:
// the Godement lift of x and a Čech lift of it differ by a primitive that
// makes the Čech cocycle a comparison witness for the Godement connecting
// cocycle.
var firstCechComparisonConnecting = firstCechComparisonConnectingThm{family.Add(registry.ProofEntry{
	Name: "firstCechComparisonConnecting",
	Key:  "prop_23344db2b69e1ee0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀x:H.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"x ∈ F''(U).carrier",
		},
		Conclusion: "«comparison»(«connecting») = «cechConnecting»",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftRestrictions", Text: "godement_restriction(R, C, X, P, a, F', res')"},
			{Name: "leftComplex", Text: "godement_complex(R, C, X, P, a, F', res')"},
			{Name: "middleComplex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "inclCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F, res, W, i)"},
			{Name: "projCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F'', res'', W, p)"},
			{Name: "unitLeft", Text: "godement_unit(R, C, X, P, a, F', res')"},
			{Name: "unitRight", Text: "godement_unit(R, C, X, P, a, F'', res'')"},
			{Name: "augmentation", Text: "λx:H. λm:num. " +
				"    COND(m = 0, «unitRight»(U, x), «rightLevel»(m, U).zero)"},
			{Name: "connecting", Text: "coconnecting_hom(«leftComplex»(U), " +
				"    «middleComplex»(U), " +
				"    «inclCochain»(U), " +
				"    «projCochain»(U), " +
				"    0, " +
				"    {«augmentation»(x)})"},
			{Name: "comparison", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F', res', U)"},
			{Name: "class", Text: "site_cech_class(R, C, J, F', res', U)"},
			{Name: "cechConnecting", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    F', " +
				"    res', " +
				"    F, " +
				"    res, " +
				"    F'', " +
				"    res'', " +
				"    i, " +
				"    p, " +
				"    U, " +
				"    x)"},
			{Name: "germF", Text: "site_cech_complex(R, C, «leftLevel»(0), «leftRestrictions»(0), S)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, D]],
		resp *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		Fpp *Arrow[A, ModuleOps[B, H]],
		respp *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		x *Expr[H],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the decomposable coverage",
			"the conservative points",
			"the short exact sequence",
			"the object",
			"the quotient section")
		coverage := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"overlap decompositions")[0]
		global := b.Simplified(GroupPremises(
			coverage,
			h[1],
			h[2],
			h[3],
			h[4],
			At(godementConnectingData, R, C, J, X, P, a, Fp, resp, F, res, Fpp, respp, i, p, U, x)))
		_, w, active := b.Unpack2As[targetCochainTreeFamily, cochainTreeFamily](global, "u", "w")
		lift := b.Conjuncts(
			active,
			"the global Godement lift",
			"the lift's quotient value",
			"the connecting cocycle",
			"the connection differential equation",
			"the connecting class",
			"the connecting cocycle represents the class")
		local := b.Simplified(GroupPremises(
			coverage,
			h[2],
			h[3],
			h[4],
			At(
				first_cech_sequence.CechConnectingWitnessExists,
				R,
				C,
				J,
				Fp,
				resp,
				F,
				res,
				Fpp,
				respp,
				i,
				p,
				U,
				x)))
		S, c, localRep := b.Unpack2As[Set[M], Fun[augmentationCechTuple, D]](local, "S", "c")
		parts := b.Conjuncts(
			localRep,
			"the covering family",
			"the ordinary Čech cocycle",
			"the ordinary local lift exists")
		beta, witness := b.UnpackAs[Fun[augmentationCechTuple, E]](parts[2], "b")
		data := b.Conjuncts(
			witness,
			"the local lift is a degree-zero cochain",
			"the local lift's quotient equation",
			"the local lift's differential equation")
		activeLift := b.TermAs[targetTreeClass]("u(0)")
		one := b.Ctx().Nat(1)
		wTerm := b.Have(
			"the connecting cocycle is a 1-cochain",
			"w∈«leftComplex»(U).terms(1)",
			BySets(
				lift[2],
				cochain_complex.CocyclesDef.At(
					b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«leftComplex»(U)"), one)))
		w1 := b.Have(
			"its class of degree one is a section of the first Godement term",
			"w(1)∈«leftLevel»(1,U).carrier",
			By(wTerm, At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, Fp, resp, U, one, w)))
		v, primitive := b.ObtainAs[Fun[augmentationCechTuple, treeClass]](
			"the two lifts differ on the cover by the image of a 0-cochain v of the kernel's germs",
			"∃v:(prod(num,num→prod(M,M))→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
				"    v∈«germF».terms(0) ∧ "+
				"    site_cech_map(C,«leftLevel»(1),S,godement_differential(R,C,X,P,a,F',res',0),v)=site_cech_augmentation( "+
				"        C,«leftLevel»(1),«leftRestrictions»(1),S,w(1)) ∧ "+
				"    site_cech_map(C,«leftLevel»(0),S,«unitLeft»,c)=«germF».neg(«germF».d(0,v))",
			By(
				coverage,
				h[1],
				h[2],
				h[3],
				h[4],
				parts[0],
				lift[0],
				lift[1],
				w1,
				lift[3],
				data[0],
				data[1],
				parts[1],
				data[2],
				At(
					godementCechLiftsPrimitive,
					R,
					C,
					J,
					X,
					P,
					a,
					Fp,
					resp,
					F,
					res,
					Fpp,
					respp,
					i,
					p,
					U,
					x,
					S,
					activeLift,
					b.Term("w(1)"),
					beta,
					c)))
		prim := b.Conjuncts(
			primitive,
			"v is a 0-cochain",
			"its Godement differential is the restriction of w(1)",
			"its negative Čech coboundary is the units of c")
		qualifies := b.Have(
			"the cover, primitive and cocycle have the prescribed pointwise equations",
			"v∈«germF».terms(0) ∧ "+
				"(∀t:prod(num,num→prod(M,M)). "+
				"    t∈overlap_tuples(C,S,0) ⇒ "+
				"    godement_differential(R,C,X,P,a,F',res',0,overlap_source(C, t),v(t))=«leftRestrictions»( "+
				"        1,«composite»(t),w(1))) ∧ "+
				"(∀t:prod(num,num→prod(M,M)). "+
				"    t∈overlap_tuples(C,S,1) ⇒ "+
				"    «unitLeft»(overlap_source(C, t),c(t))=«leftLevel»(0,overlap_source(C, t)).neg( "+
				"        «germF».d(0,v,t)))",
			By(
				prim[0],
				prim[1],
				prim[2],
				At(godementChosenWitnessCoordinates, R, C, J, X, P, a, Fp, resp, S, w, v, c)))
		original := b.Conjuncts(
			b.Unfolded(h[2], site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the projection map",
			"objectwise exactness",
			"local surjectivity")
		left := b.Have(
			"the Godement comparison is represented by the covering cocycle",
			"«comparison»(«connecting»)=«class»(S,c)",
			By(
				h[0],
				h[1],
				original[0],
				h[3],
				lift[4],
				lift[5],
				lift[2],
				parts[0],
				parts[1],
				qualifies,
				At(godementChosenWitnessValue, R, C, J, X, P, a, Fp, resp, U, b.Term("«connecting»"), S, w, v, c)))
		right := b.Have(
			"the ordinary Čech connecting map is represented by the same covering cocycle",
			"«cechConnecting»=«class»(S,c)",
			By(
				coverage,
				h[2],
				h[3],
				h[4],
				parts[0],
				parts[1],
				parts[2],
				At(
					first_cech_sequence.CechConnectingWitnessValue,
					R,
					C,
					J,
					Fp,
					resp,
					F,
					res,
					Fpp,
					respp,
					i,
					p,
					U,
					x,
					S,
					c)))
		b.Show(
			"the two connecting classes agree under comparison",
			By(left, right))
	}),
})}

// cechComparisonFromConnecting — when the signed connecting map induces an
// isomorphism, every cocycle has a comparison witness, and the connecting
// value of an ordinary witness is its class, the comparison is that
// isomorphism and reads each member of a class.
var cechComparisonFromConnecting = cechComparisonFromConnectingThm{family.Add(registry.ProofEntry{
	Name: "cechComparisonFromConnecting",
	Key:  "prop_48f79d8fe5e8e8f6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"U ∈ C.objects",
			"cochain_complex(R, «Q»)",
			"site_short_exact(R, " +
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
			"module_homomorphism(R, «godementTerm»(1, U), «godementTerm»(2, U), «godementDifferential»(1, U))",
			"module_isomorphism(R, «derived», «cech», induced_map(«signed»))",
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    κ ∈ «derived».carrier ∧ β ∈ κ ⇒ β ∈ cocycles(«Q», 1) ∧ induced_map(«signed», κ) = «signed»(β)",
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    β ∈ cocycles(«Q», 1) ⇒ " +
				"    ∃S:set(M). " +
				"    ∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    ∃c:(prod(num, num → prod(M, M)) → D). " +
				"        S ∈ J(U) ∧ c ∈ cocycles(«coefficientCech»(S), 1) ∧ «fits»(β, S, b, c)",
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"∀S:set(M). " +
				"∀b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"∀c:(prod(num, num → prod(M, M)) → D). " +
				"    s ∈ «cycleModule»(U).carrier ∧ " +
				"    S ∈ J(U) ∧ " +
				"    c ∈ cocycles(«coefficientCech»(S), 1) ∧ " +
				"    «ordinaryLift»(s, S, b, c) ⇒ " +
				"    «quotientMap»(s) = «rawClass»(S, c)",
		},
		Conclusion: "module_isomorphism(R, «derived», «cech», «comparison») ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «derived».carrier ⇒ «comparison»(κ) = induced_map(«signed», κ)) ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «derived».carrier ∧ β ∈ κ ⇒ «comparison»(κ) = «signed»(β))",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0))"},
			{Name: "coefficientCech", Text: "site_cech_complex(R, C, F, res)"},
			{Name: "rawClass", Text: "site_cech_class(R, C, J, F, res, U)"},
			{Name: "witness", Text: "λS:set(M). λc:(prod(num, num → prod(M, M)) → D). " +
				"    S ∈ J(U) ∧ " +
				"    c ∈ cocycles(«coefficientCech»(S), 1) ∧ " +
				"    (∃β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    ∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"        β ∈ κ ∧ " +
				"        b ∈ «germCech»(S).terms(0) ∧ " +
				"        (∀t:prod(num, num → prod(M, M)). " +
				"            t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"            «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"            «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"        (∀t:prod(num, num → prod(M, M)). " +
				"            t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"            «unitAt»(overlap_source(C, t), c(t)) = " +
				"            «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t))))"},
			{Name: "cycleModule", Text: "λW:A. " +
				"    restrict_module(«godementTerm»(1, W), " +
				"        group_kernel(«godementTerm»(2, W).zero, " +
				"            «godementTerm»(1, W).carrier, " +
				"            «godementDifferential»(1, W)))"},
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "derived", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, 1)"},
			{Name: "cech", Text: "site_first_cohomology(R, C, J, F, res, U)"},
			{Name: "quotientMap", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «cycleModule», " +
				"    «godementRestriction»(1), " +
				"    «unitAt», " +
				"    «godementDifferential»(0), " +
				"    U)"},
			{Name: "negativeActive", Text: "λβ:(num → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «cycleModule»(U).neg(β(1))"},
			{Name: "signed", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «quotientMap»(«negativeActive»(β))"},
			{Name: "comparison", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)"},
			{Name: "fits", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"        «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"        «unitAt»(overlap_source(C, t), c(t)) = " +
				"        «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t)))"},
			{Name: "ordinaryLift", Text: "λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b) = " +
				"    site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, s) ∧ " +
				"    site_cech_map(C, «godementTerm»(0), S, «unitAt», c) = «germCech»(S).d(0, b)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the object",
			"the Godement section complex",
			"the augmentation short exact sequence",
			"linearity of the second differential",
			"the signed quotient isomorphism",
			"the signed quotient representative formula",
			"existence of the signed comparison witnesses",
			"the connecting witness value law")
		one := b.Ctx().Nat(1)
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		L := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
		Z := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«cycleModule»")
		lr, zr :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(1)")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«unitAt»")
		diff := b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(0)")
		succ := b.Have(
			"the first two successor degrees have their numeral values",
			"0+1=1 ∧ 1+1=2",
			ByArith())
		succs := b.Conjuncts(
			succ,
			"zero plus one is one",
			"one plus one is two")
		eval := b.Have(
			"evaluation on degree-one cocycles is a homomorphism to the cycle sections",
			"module_homomorphism( "+
				"    R,restrict_module(complex_module(«Q»,1),cocycles(«Q»,1)),«cycleModule»(U),λβ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β(1))",
			By(
				h[2],
				h[4],
				succs[1],
				At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, one, U)))
		agree := b.Have(
			"the prescribed comparison agrees with the induced signed map on the carrier",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «derived».carrier",
				},
				Conclusion: "«comparison»(κ) = induced_map(«signed», κ)",
			},
			Derive(func(c *Argument) {
				kappa := c.FixAs[Set[cochainTreeFamily]]("κ")
				in := c.Assume()
				exists := c.Have(
					"there is at least one qualifying comparison class",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). «witness»(S,c)",
					Derive(func(d *Argument) {
						actual := d.Simplified(in, Fwd(sheaf_cohomology.SheafCohomologyDef))
						β, rep := d.ObtainAs[cochainTreeFamily](
							"choose a representing cocycle of the degree-one class",
							"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β∈κ ∧ β∈cocycles(«Q»,1)",
							By(
								actual,
								succs[0],
								cochain_complex.CohomologyClassCarrier.At(Q, one),
								Read(cochain_complex.CohomologyClassRepresentative, h[2]).At(one, kappa)))
						S, b0, c0, w := d.Obtain3As[Set[M], Fun[augmentationCechTuple, treeClass], Fun[augmentationCechTuple, D]](
							"choose a signed comparison witness for the representative",
							"∃S:set(M). "+
								"∃b:(prod(num,num→prod(M,M))→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
								"∃c:(prod(num,num→prod(M,M))→D). "+
								"    S∈J(U) ∧ c∈cocycles(«coefficientCech»(S),1) ∧ «fits»(β,S,b,c)",
							By(rep, h[7].At(β)))
						d.Take(S)
						d.Take(c0)
						parts := d.Conjuncts(
							w,
							"the cover",
							"the coefficient cocycle",
							"the primitive term membership",
							"the primitive differential equation",
							"the signed unit equation")
						inside := d.Have(
							"the chosen core data satisfy the primitive conditions",
							"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
								"∃b:(prod(num,num→prod(M,M))→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
								"    β∈κ ∧ "+
								"    b∈«germCech»(S).terms(0) ∧ "+
								"    (∀t:prod(num,num→prod(M,M)). "+
								"        t∈overlap_tuples(C,S,0) ⇒ "+
								"        «godementDifferential»(0,overlap_source(C, t),b(t))=«godementRestriction»( "+
								"            1,«composite»(t),β(1))) ∧ "+
								"    (∀t:prod(num,num→prod(M,M)). "+
								"        t∈overlap_tuples(C,S,1) ⇒ "+
								"        «unitAt»(overlap_source(C, t),c(t))=«godementTerm»(0,overlap_source(C, t)).neg( "+
								"            «germCech»(S).d(0,b,t)))",
							Derive(func(e *Argument) {
								e.Take(β)
								e.Take(b0)
								e.Show(
									"use the representative and its primitive",
									By(rep, parts[2], parts[3], parts[4]))
							}))
						d.Do(SplitConjAll(
							Case(
								"the chosen family is a cover",
								By(parts[0])),
							Case(
								"the chosen coefficient cochain is a cocycle",
								By(parts[1])),
							Case(
								"the chosen comparison primitive has the required data",
								By(inside))))
					}))
				all := c.Have(
					"each qualifying comparison class is the induced signed value",
					Statement{
						Binders: "∀S:set(M). ∀c:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"«witness»(S, c)",
						},
						Conclusion: "«rawClass»(S, c) = induced_map(«signed», κ)",
					},
					Derive(func(d *Argument) {
						S, cc := d.FixAs[Set[M]]("S"), d.FixAs[Fun[augmentationCechTuple, D]]("c")
						valid := d.Conjuncts(
							d.Assume(),
							"the comparison cover",
							"the coefficient cocycle",
							"the comparison has a primitive witness")
						beta, lift, conditions := d.Unpack2As[cochainTreeFamily, Fun[augmentationCechTuple, treeClass]](
							valid[2], "β", "b")
						data := d.Conjuncts(
							conditions,
							"the representative is in the class",
							"the primitive is a degree-zero cochain",
							"the pointwise differential equation",
							"the pointwise signed unit equation")
						reading := d.Have(
							"the signed quotient reads this representative",
							"β∈cocycles(«Q»,1) ∧ induced_map(«signed»,κ)=«signed»(β)",
							By(in, data[0], h[6].At(kappa, beta)))
						cocycle := d.Conjuncts(
							reading,
							"the representative is a cocycle",
							"the quotient value at the class")
						inCycle := d.Have(
							"the representative is in the source cycle module carrier",
							"β∈restrict_module(complex_module(«Q»,1),cocycles(«Q»,1)).carrier",
							Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
							By(cocycle[0]))
						active := d.TermAs[treeClass]("β(1)")
						activeIn := d.Have(
							"the active class lies in the cycle sections",
							"β(1)∈«cycleModule»(U).carrier",
							By(inCycle, module_homomorphism.HomIn.Read(eval).AsFact().At(beta)))
						negIn := d.Have(
							"the negative active class also lies in the cycle sections",
							"«negativeActive»(β)∈«cycleModule»(U).carrier",
							By(
								activeIn,
								group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(eval))).AsFact().At(
									active)))
						term := d.Have(
							"the Čech coefficient cocycle lies in its degree-one term",
							"c∈«coefficientCech»(S).terms(1)",
							BySets(
								valid[1],
								cochain_complex.CocyclesDef.At(
									d.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, D]]]("«coefficientCech»(S)"),
									one)))
						negativeLift := d.Have(
							"the negative primitive is a connecting witness for the negative active class",
							"«ordinaryLift»(«negativeActive»(β),S,«germCech»(S).neg(b),c)",
							By(
								h[0],
								h[1],
								h[3],
								valid[0],
								activeIn,
								term,
								data[1],
								data[2],
								data[3],
								At(cechSignedLiftCoordinates, R, C, J, F, res, L, lr, Z, zr, unit, diff, U, S, active, lift, cc)))
						value := d.Have(
							"the connecting value at the negative active class is this Čech class",
							"«signed»(β)=«rawClass»(S,c)",
							By(
								negIn,
								valid[0],
								valid[1],
								negativeLift,
								h[8].At(d.TermAs[treeClass]("«negativeActive»(β)"), S,
									d.TermAs[Fun[augmentationCechTuple, treeClass]]("«germCech»(S).neg(b)"), cc)))
						d.Show(
							"both the connecting and quotient readings give the candidate class",
							By(cocycle[1], value))
					}))
				c.Show(
					"the union of qualifying comparison classes therefore gives the induced map",
					By(
						exists,
						all,
						At(
							cechComparisonUnion,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							U,
							kappa,
							c.TermAs[comparisonCechClass]("induced_map(«signed»,κ)"))))
			}))
		b.Do(SplitConjAll(Case(
			"the comparison agrees with a module isomorphism on the source carrier",
			By(
				h[5],
				agree,
				module_homomorphism.IsomorphismCongruence.At(
					R,
					b.TermAs[ModuleOps[B, Set[cochainTreeFamily]]]("«derived»"),
					b.TermAs[ModuleOps[B, comparisonCechClass]]("«cech»"),
					b.TermAs[Fun[Set[cochainTreeFamily], comparisonCechClass]]("induced_map(«signed»)"),
					b.TermAs[Fun[Set[cochainTreeFamily], comparisonCechClass]]("«comparison»")))),
			Case(
				"the comparison has the stated signed quotient values",
				By(agree)),
			Case(
				"the comparison reads the signed connecting value on each representative",
				Derive(func(c *Argument) {
					kappa, beta := c.FixAs[Set[cochainTreeFamily]]("κ"), c.FixAs[cochainTreeFamily]("β")
					in := c.Conjuncts(
						c.Assume(),
						"the class lies in cohomology",
						"the cocycle represents the class")
					c.Show(
						"the comparison and the quotient agree on this representative",
						By(in[0], in[1], agree.At(kappa), h[6].At(kappa, beta)))
				}))))
	}),
})}

type comparisonCechPair = Prod[Set[M], Fun[augmentationCechTuple, D]]

type comparisonCechClass = Set[comparisonCechPair]

// cechComparisonUnion — when a class has a comparison witness and all of
// them give one Čech class η, the comparison of the class is η.
var cechComparisonUnion = cechComparisonUnionThm{family.Add(registry.ProofEntry{
	Name: "cechComparisonUnion",
	Key:  "prop_6e8c3db221a3107c",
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
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀η:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). «witness»(S, c)",
			"∀S:set(M). ∀c:(prod(num, num → prod(M, M)) → D). «witness»(S, c) ⇒ «rawClass»(S, c) = η",
		},
		Conclusion: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U, κ) = η",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0))"},
			{Name: "coefficientCech", Text: "site_cech_complex(R, C, F, res)"},
			{Name: "rawClass", Text: "site_cech_class(R, C, J, F, res, U)"},
			{Name: "witness", Text: "λS:set(M). λc:(prod(num, num → prod(M, M)) → D). " +
				"    S ∈ J(U) ∧ " +
				"    c ∈ cocycles(«coefficientCech»(S), 1) ∧ " +
				"    (∃β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    ∃b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"        β ∈ κ ∧ " +
				"        b ∈ «germCech»(S).terms(0) ∧ " +
				"        (∀t:prod(num, num → prod(M, M)). " +
				"            t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"            «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"            «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"        (∀t:prod(num, num → prod(M, M)). " +
				"            t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"            «unitAt»(overlap_source(C, t), c(t)) = " +
				"            «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t))))"},
			{Name: "candidateClasses", Text: "{«rawClass»(S, c):set( " +
				"        prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
				"    S:set(M), " +
				"    c:prod(num, num → prod(M, M)) → D | " +
				"    «witness»(S, c)}"},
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
		κ *Expr[Set[cochainTreeFamily]],
		η *Expr[comparisonCechClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"there is a comparison witness",
			"all comparison witnesses give the specified class")
		read := b.Have(
			"membership in the family is being the class of a qualifying witness",
			"∀δ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). "+
				"    δ ∈ «candidateClasses» ⇔ "+
				"    (∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). «witness»(S, c) ∧ δ = «rawClass»(S, c))",
			BySets())
		nonempty := b.Have(
			"the family has a member",
			"∃δ:set(prod(set(M),prod(num,num→prod(M,M))→D)). δ∈«candidateClasses»",
			Derive(func(d *Argument) {
				S, c, chosen := d.Unpack2As[Set[M], Fun[augmentationCechTuple, D]](h[0], "S", "c")
				class := d.TermAs[comparisonCechClass]("«rawClass»(S,c)")
				witness := d.Have(
					"the given witness supplies its class",
					"∃S':set(M). ∃c':(prod(num,num→prod(M,M))→D). «witness»(S',c') ∧ «rawClass»(S,c)=«rawClass»(S',c')",
					Derive(func(e *Argument) {
						e.Take(S)
						e.Take(c)
						e.Show(
							"the given witness",
							By(chosen))
					}))
				d.Take(class)
				d.Show(
					"the class of the given witness is a member",
					By(witness, read.At(class)))
			}))
		constant := b.Have(
			"every member of the family is η",
			"∀δ:set(prod(set(M),prod(num,num→prod(M,M))→D)). δ∈«candidateClasses» ⇒ δ=η",
			Derive(func(d *Argument) {
				delta := d.FixAs[comparisonCechClass]("δ")
				in := d.Assume()
				otherCover, v, rep := d.Obtain2As[Set[M], Fun[augmentationCechTuple, D]](
					"read the cover and cocycle of the member",
					"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). «witness»(S, c) ∧ δ = «rawClass»(S, c)",
					By(in, read.At(delta)))
				parts := d.Conjuncts(
					rep,
					"the cover",
					"the coefficient cocycle",
					"the primitive witness",
					"the member is its class")
				d.Show(
					"the witness gives η",
					By(parts[0], parts[1], parts[2], parts[3], h[1].At(otherCover, v)))
			}))
		b.Show(
			"the comparison is the union of a nonempty family each of whose members is η",
			By(
				nonempty,
				constant,
				SheafCechComparisonDef.At(R, C, J, X, P, a, F, res, U, κ),
				set_algebra.UnionOfConstantFamily.At(
					b.TermAs[Set[comparisonCechClass]]("«candidateClasses»"), η)))
	}),
})}

// godementConnectingQuotient — a linear map δ from the cycles of degree n +
// 1 onto T with kernel the image of the differential makes β ↦ δ(−β(n + 1))
// induce an isomorphism from cohomology, read on each member of a class.
var godementConnectingQuotient = godementConnectingQuotientThm{family.Add(registry.ProofEntry{
	Name: "godementConnectingQuotient",
	Key:  "prop_f33101d16e12f7c4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀T:module_ops(B, E). " +
			"∀δ:(set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → E).",
		Hypotheses: []string{
			"cochain_complex(R, «Q»)",
			"module_homomorphism(R, " +
				"    «godementTerm»(n + 1, U), " +
				"    «godementTerm»(n + 1 + 1, U), " +
				"    «godementDifferential»(n + 1, U))",
			"module_homomorphism(R, «Z», T, δ)",
			"image(δ, «Z».carrier) = T.carrier",
			"group_kernel(T.zero, «Z».carrier, δ) = " +
				"image(«godementDifferential»(n, U), «godementTerm»(n, U).carrier)",
		},
		Conclusion: "module_isomorphism(R, «classes», T, induced_map(«signed»)) ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ «classes».carrier ∧ β ∈ κ ⇒ β ∈ «cycles» ∧ induced_map(«signed», κ) = «signed»(β))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "cocycles(«Q», n + 1)"},
			{Name: "boundaries", Text: "coboundaries(«Q», n + 1)"},
			{Name: "cochainCycles", Text: "restrict_module(complex_module(«Q», n + 1), «cycles»)"},
			{Name: "cycleSections", Text: "group_kernel(«godementTerm»(n + 1 + 1, U).zero, " +
				"    «godementTerm»(n + 1, U).carrier, " +
				"    «godementDifferential»(n + 1, U))"},
			{Name: "Z", Text: "restrict_module(«godementTerm»(n + 1, U), «cycleSections»)"},
			{Name: "value", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    β(n + 1)"},
			{Name: "positive", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    δ(β(n + 1))"},
			{Name: "signed", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    δ(«Z».neg(β(n + 1)))"},
			{Name: "classes", Text: "cohomology_module(«Q», n + 1)"},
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
		n *Expr[Nat],
		U *Expr[A],
		T *Expr[ModuleOps[B, E]],
		δ *Arrow[treeClass, E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the Godement complex",
			"linearity of the next differential",
			"the connecting map is linear",
			"the connecting map is onto",
			"the connecting kernel")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		next := b.TermAs[Nat]("n+1")
		Cyc := b.TermAs[ModuleOps[B, cochainTreeFamily]]("«cochainCycles»")
		Z := b.TermAs[ModuleOps[B, treeClass]]("«Z»")
		Zc := b.TermAs[Set[treeClass]]("«Z».carrier")
		ev := b.TermAs[Fun[cochainTreeFamily, treeClass]]("«value»")
		pos := b.TermAs[Fun[cochainTreeFamily, E]]("«positive»")
		signed := b.TermAs[Fun[cochainTreeFamily, E]]("«signed»")
		cycles := b.Have(
			"evaluation on the active class is linear and onto the cycle sections",
			"module_homomorphism(R,«cochainCycles»,«Z»,«value») ∧ "+
				"image(«value»,«cochainCycles».carrier)=«Z».carrier",
			By(h[0], h[1], At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, next, U)))
		evaluation := b.Conjuncts(
			cycles,
			"evaluation is linear",
			"evaluation is onto the cycle sections")
		posLinear := b.Have(
			"evaluation followed by the connecting map is linear",
			"module_homomorphism(R,«cochainCycles»,T,«positive»)",
			By(
				evaluation[0],
				h[2],
				module_homomorphism.HomCompose.At(R, Cyc, Z, T, ev, δ),
				functions.ComposeApply))
		negLinear := b.Have(
			"negating the connecting values preserves linearity",
			"module_homomorphism( "+
				"    R,«cochainCycles»,T,λβ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). T.neg(«positive»(β)))",
			By(posLinear, module_homomorphism.HomPointwiseNeg.At(R, Cyc, T, pos)))
		imageValues := b.Have(
			"every cocycle evaluates to a section in the cycle module",
			Statement{
				Binders: "∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"β ∈ «cochainCycles».carrier",
				},
				Conclusion: "β(n + 1) ∈ «Z».carrier",
			},
			By(module_homomorphism.HomIn.Read(evaluation[0])))
		sign := b.Have(
			"the signed map is the negative of the positive value on cocycles",
			Statement{
				Binders: "∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"β ∈ «cochainCycles».carrier",
				},
				Conclusion: "«signed»(β) = T.neg(«positive»(β))",
			},
			Derive(func(c *Argument) {
				beta := c.FixAs[cochainTreeFamily]("β")
				c.Show(
					"apply the negation law to the evaluated cycle section",
					By(
						c.Assume(),
						imageValues.At(beta),
						h[2],
						module_homomorphism.HomNeg.At(R, Z, T, δ, c.TermAs[treeClass]("β(n+1)"))))
			}))
		linear := b.Have(
			"the signed map on cocycles is linear",
			"module_homomorphism(R,«cochainCycles»,T,«signed»)",
			By(
				negLinear,
				sign,
				module_homomorphism.HomCongruence.At(R, Cyc, T, b.TermAs[Fun[cochainTreeFamily, E]](
					"λβ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). T.neg(«positive»(β))"), signed)))
		add := module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(h[2]))
		onto := b.Have(
			"the signed map is onto",
			"image(«signed»,«cochainCycles».carrier)=T.carrier",
			Derive(func(c *Argument) {
				members := c.Have(
					"membership in the image of the signed map is membership in the target",
					"∀y:E. y∈image(«signed»,«cochainCycles».carrier) ⇔ y∈T.carrier",
					Derive(func(d *Argument) {
						y := d.FixAs[E]("y")
						readImage := set_basic.InImage.At(
							signed, d.TermAs[Set[cochainTreeFamily]]("«cochainCycles».carrier"), y)
						d.Iff()
						d.Forward(
							"an image point is in the target carrier",
							func(e *Argument, in Fact) {
								beta, rep := e.ObtainAs[cochainTreeFamily](
									"choose its preimage",
									"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
										"    y=«signed»(β) ∧ β∈«cochainCycles».carrier",
									By(in, readImage))
								e.Show(
									"linearity puts the image in the carrier",
									By(rep, module_homomorphism.HomIn.Read(linear).AsFact().At(beta)))
							})
						d.Backward(
							"lift the negative of a target point through both surjections",
							func(e *Argument, in Fact) {
								negative := e.TermAs[E]("T.neg(y)")
								negIn := e.Have(
									"the negative of the target section lies in the carrier",
									"T.neg(y)∈T.carrier",
									By(in, group.InvIn.Read(add).AsFact().At(y)))
								z, zData := e.ObtainAs[treeClass](
									"choose a cycle section mapping to the negative target",
									"∃z:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). z∈«Z».carrier ∧ δ(z)=T.neg(y)",
									By(negIn, h[3], set_basic.InImage.At(δ, Zc, negative)))
								beta, betaData := e.ObtainAs[cochainTreeFamily](
									"choose a cocycle evaluating to that section",
									"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β∈«cochainCycles».carrier ∧ β(n+1)=z",
									By(
										zData,
										evaluation[1],
										set_basic.InImage.At(ev, e.TermAs[Set[cochainTreeFamily]]("«cochainCycles».carrier"), z)))
								negNeg := e.Have(
									"double negation gives the original target value",
									"T.neg(T.neg(y))=y",
									By(in, group.InvInvOn.Read(add).AsFact().At(y)))
								chosen := e.Have(
									"the cocycle is a preimage of the target under the signed map",
									"∃β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
										"    y=«signed»(β) ∧ β∈«cochainCycles».carrier",
									Derive(func(f *Argument) {
										f.Take(beta)
										f.Show(
											"the two negatives cancel",
											By(betaData, zData, negNeg, sign.At(beta)))
									}))
								e.Show(
									"the target point is in the signed image",
									By(chosen, readImage))
							})
					}))
				c.Show(
					"the image and the target carrier agree",
					By(
						members,
						set_basic.Extension.At(
							c.TermAs[Set[E]]("image(«signed»,«cochainCycles».carrier)"), c.TermAs[Set[E]]("T.carrier"))))
			}))
		negZero := b.Have(
			"negation preserves the target zero",
			"T.neg(T.zero)=T.zero",
			By(group.InvOneOn.Read(add)))
		vanish := b.Have(
			"the signed value vanishes on a cocycle exactly when its positive value vanishes",
			Statement{
				Binders: "∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"β ∈ «cochainCycles».carrier",
				},
				Conclusion: "«signed»(β) = T.zero ⇔ «positive»(β) = T.zero",
			},
			Derive(func(c *Argument) {
				beta := c.FixAs[cochainTreeFamily]("β")
				in := c.Assume()
				active := c.TermAs[E]("«positive»(β)")
				carrier := c.Have(
					"the positive value is in the target carrier",
					"«positive»(β)∈T.carrier",
					By(in, module_homomorphism.HomIn.Read(posLinear).AsFact().At(beta)))
				double := c.Have(
					"the negative of the signed value is the positive value",
					"T.neg(«signed»(β))=«positive»(β)",
					By(in, carrier, sign.At(beta), group.InvInvOn.Read(add).AsFact().At(active)))
				c.Show(
					"the two signs give the same zero condition",
					By(in, sign.At(beta), double, negZero))
			}))
		characterized := b.Have(
			"a cocycle maps to zero exactly when it is a cochain boundary",
			Statement{
				Binders: "∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"β ∈ «cochainCycles».carrier",
				},
				Conclusion: "«signed»(β) = T.zero ⇔ β ∈ «boundaries»",
			},
			Derive(func(c *Argument) {
				beta := c.FixAs[cochainTreeFamily]("β")
				in := c.Assume()
				cycle := c.Simplified(in, Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef))
				term := c.Have(
					"the cocycle lies in the active degree",
					"β∈«Q».terms(n+1)",
					BySets(cycle, cochain_complex.CocyclesDef.At(Q, next)))
				active := c.TermAs[treeClass]("β(n+1)")
				cycleIn := c.Have(
					"the active value is a cycle section",
					"β(n+1)∈«Z».carrier",
					By(in, imageValues.At(beta)))
				kernel := c.Have(
					"the connecting value is zero exactly on the image of the preceding differential",
					"«positive»(β)=T.zero ⇔ β(n+1)∈image(«godementDifferential»(n,U),«godementTerm»(n,U).carrier)",
					By(cycleIn, h[4], group_homomorphism.InKernel.At(c.TermAs[E]("T.zero"), Zc, δ, active)))
				c.Show(
					"read the cochain boundary condition on the active class",
					By(
						in,
						vanish.At(beta),
						kernel,
						h[0],
						term,
						At(godement_complex.GodementBoundarySection, R, C, X, P, a, F, res, n, U, beta)))
			}))
		K := b.TermAs[Set[cochainTreeFamily]]("group_kernel(T.zero,«cochainCycles».carrier,«signed»)")
		Bn := b.TermAs[Set[cochainTreeFamily]]("«boundaries»")
		sameKernel := b.Have(
			"the kernel of the signed map is the cochain boundaries",
			"group_kernel(T.zero,«cochainCycles».carrier,«signed»)=«boundaries»",
			Derive(func(c *Argument) {
				all := c.Have(
					"the kernel and the boundaries contain exactly the same cochains",
					"∀β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
						"    β∈group_kernel(T.zero,«cochainCycles».carrier,«signed») ⇔ β∈«boundaries»",
					Derive(func(d *Argument) {
						beta := d.FixAs[cochainTreeFamily]("β")
						inKer := group_homomorphism.InKernel.At(
							d.TermAs[E]("T.zero"), d.TermAs[Set[cochainTreeFamily]]("«cochainCycles».carrier"), signed, beta)
						d.Iff()
						d.Forward(
							"a kernel element is a cohomology boundary",
							func(e *Argument, in Fact) {
								e.Show(
									"use the zero criterion on the kernel member",
									By(in, inKer, characterized.At(beta)))
							})
						d.Backward(
							"a boundary is a cycle with signed value zero",
							func(e *Argument, in Fact) {
								cycle := e.Have(
									"the boundary is a cocycle",
									"β∈«cycles»",
									BySets(in, cochain_complex.CoboundariesSubsetCocycles.Read(h[0]).AsFact().At(next)))
								inCarrier := e.Have(
									"the cocycle belongs to the domain carrier",
									"β∈«cochainCycles».carrier",
									Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
									By(cycle))
								e.Show(
									"the carrier and zero conditions give kernel membership",
									By(in, inCarrier, characterized.At(beta), inKer))
							})
					}))
				c.Show(
					"use equality by members",
					By(all, set_basic.Extension.At(K, Bn)))
			}))
		carrier := b.Have(
			"the cocycle module's carrier is the cocycles",
			"«cochainCycles».carrier=«cycles»",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		induced := b.Conjuncts(
			b.Have(
				"the signed map descends to an isomorphism from the cohomology, computed on members",
				"module_isomorphism(R,«classes»,T,induced_map(«signed»)) ∧ "+
					"(∀κ:set((num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))). "+
					"∀β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
					"    κ∈cohomology(«Q»,n+1) ∧ β∈κ ⇒ induced_map(«signed»,κ)=«signed»(β))",
				By(
					linear,
					onto,
					sameKernel,
					carrier,
					Read(cochain_complex.CohomologyInducedIsomorphism, h[0]).At(next, T, signed))),
			"the induced isomorphism",
			"its values on members")
		reads := b.Have(
			"a member of a class is a cocycle at which the induced map reads the class",
			Statement{
				Binders: "∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"κ ∈ «classes».carrier",
					"β ∈ κ",
				},
				Conclusion: "β ∈ «cycles» ∧ induced_map(«signed», κ) = «signed»(β)",
			},
			Derive(func(c *Argument) {
				kappa, beta := c.FixAs[Set[cochainTreeFamily]]("κ"), c.FixAs[cochainTreeFamily]("β")
				in := c.Conjuncts(
					c.Assume(),
					"κ is a class",
					"β lies in κ")
				class := c.Have(
					"the carrier of the cohomology module is the classes",
					"κ∈cohomology(«Q»,n+1)",
					By(in[0], cochain_complex.CohomologyClassCarrier.At(Q, next)))
				c.Show(
					"β is a cocycle and the induced map reads κ at β",
					By(
						class,
						in[1],
						induced[1].At(kappa, beta),
						Read(cochain_complex.CohomologyClassOfMember, h[0]).At(next, kappa, beta)))
			}))
		b.Show(
			"the signed map induces the isomorphism and reads each member",
			By(induced[0], reads))
	}),
})}

type quotientCochainTreeFamily = Fun[Nat, lastStageClass]

// godementConnectingData — the connecting class of a section x of the
// quotient of a short exact sequence of sheaves contains a Godement
// 1-cocycle w of the kernel whose class of degree one is included as the
// differential of a degree-zero lift of the unit of x.
var godementConnectingData = godementConnectingDataThm{family.Add(registry.ProofEntry{
	Name: "godementConnectingData",
	Key:  "prop_4bb093fa2969093a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀x:H.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"x ∈ F''(U).carrier",
		},
		Conclusion: "∃u:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
			"∃w:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    u(0) ∈ «middleLevel»(0, U).carrier ∧ " +
			"    «projDegree»(0, U, u(0)) = «unitRight»(U, x) ∧ " +
			"    w ∈ cocycles(«leftComplex»(U), 1) ∧ " +
			"    «inclDegree»(1, U, w(1)) = «godementDifferential»(0, U, u(0)) ∧ " +
			"    «connecting» ∈ «derivedLeft».carrier ∧ " +
			"    w ∈ «connecting»",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftComplex", Text: "godement_complex(R, C, X, P, a, F', res')"},
			{Name: "leftPack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λk:num. " +
				"    COND(k = d, σ, «leftLevel»(k, W).zero)"},
			{Name: "middleLevel", Text: "λd:num. godement_module(R, C, X, P, a, F, res, d)"},
			{Name: "middleComplex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "middlePack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λk:num. " +
				"    COND(k = d, σ, «middleLevel»(k, W).zero)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "rightComplex", Text: "godement_complex(R, C, X, P, a, F'', res'')"},
			{Name: "inclDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, C, X, P, a, F, res, W, i, «leftPack»(d, W, σ), d)"},
			{Name: "inclCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F, res, W, i)"},
			{Name: "projDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    godement_complex_map(R, C, X, P, a, F'', res'', W, p, «middlePack»(d, W, σ), d)"},
			{Name: "projCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F'', res'', W, p)"},
			{Name: "unitRight", Text: "godement_unit(R, C, X, P, a, F'', res'')"},
			{Name: "augmentation", Text: "λx:H. λm:num. " +
				"    COND(m = 0, «unitRight»(U, x), «rightLevel»(m, U).zero)"},
			{Name: "connecting", Text: "coconnecting_hom(«leftComplex»(U), " +
				"    «middleComplex»(U), " +
				"    «inclCochain»(U), " +
				"    «projCochain»(U), " +
				"    0, " +
				"    {«augmentation»(x)})"},
			{Name: "classConnecting", Text: "coconnecting_hom(«leftComplex»(U), " +
				"    «middleComplex»(U), " +
				"    «inclCochain»(U), " +
				"    «projCochain»(U), " +
				"    0, " +
				"    left_coset(«rightComplex»(U).add, «augmentation»(x), coboundaries(«rightComplex»(U), 0)))"},
			{Name: "derivedLeft", Text: "sheaf_cohomology(R, C, X, P, a, F', res', U, 1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, D]],
		resp *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		Fpp *Arrow[A, ModuleOps[B, H]],
		respp *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		x *Expr[H],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the short exact sheaf sequence",
			"the object",
			"the quotient section")
		eachPoint := b.Simplified(site_points.ConservativePointsArePoints.Read(h[1]))
		seq := b.Conjuncts(
			b.Unfolded(h[2], site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the projection map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		MC := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«middleComplex»(U)")
		FC := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«leftComplex»(U)")
		z := b.TermAs[quotientCochainTreeFamily]("«augmentation»(x)")
		L0 := b.TermAs[ModuleOps[B, H]]("F''(U)")
		LCyc := b.TermAs[ModuleOps[B, quotientCochainTreeFamily]](
			"restrict_module(complex_module(«rightComplex»(U),0),cocycles(«rightComplex»(U),0))")
		aug := b.TermAs[Fun[H, quotientCochainTreeFamily]]("«augmentation»")
		iso := b.Have(
			"the quotient augmentation maps isomorphically onto the degree-zero cocycles",
			"module_isomorphism( "+
				"    R,F''(U),restrict_module(complex_module(«rightComplex»(U),0),cocycles(«rightComplex»(U),0)),«augmentation»)",
			By(
				h[0],
				h[1],
				seq[2],
				h[3],
				At(sheaf_cohomology.GodementZeroAugmentation, R, C, J, X, P, a, Fpp, respp, U)))
		hom := b.Have(
			"the quotient augmentation is linear into the cocycle module",
			"module_homomorphism( "+
				"    R,F''(U),restrict_module(complex_module(«rightComplex»(U),0),cocycles(«rightComplex»(U),0)),«augmentation»)",
			By(iso, module_homomorphism.ModuleIsomorphismDef.At(R, L0, LCyc, aug)))
		cyc := b.Have(
			"the augmented quotient section is a degree-zero cocycle",
			"«augmentation»(x)∈cocycles(«rightComplex»(U),0)",
			By(
				h[4],
				module_homomorphism.HomIn.Read(hom).AsFact().At(x),
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef))
		exact := b.Have(
			"the section complexes form a short exact sequence",
			"short_exact_cochain_complexes( "+
				"    R,«leftComplex»(U),«middleComplex»(U),«rightComplex»(U),«inclCochain»(U),«projCochain»(U))",
			By(
				h[0],
				eachPoint,
				h[2],
				h[3],
				At(
					sheaf_cohomology.SheafCohomologyLongExact,
					R,
					C,
					J,
					X,
					P,
					a,
					Fp,
					resp,
					F,
					res,
					Fpp,
					respp,
					i,
					p,
					U)))
		singleton := b.Have(
			"in degree zero the class of the augmented section is the section alone",
			"left_coset(«rightComplex»(U).add,«augmentation»(x),coboundaries(«rightComplex»(U),0))={ "+
				"    «augmentation»(x)}",
			By(
				cyc,
				Read(
					cochain_complex.DegreeZeroClassSingleton,
					Read(cohomology_long_exact.ShortExactCochainQuotientComplex, exact)).At(
					z)))
		successor := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		u, w, chosen := b.Obtain2As[targetCochainTreeFamily, cochainTreeFamily](
			"lift the augmented section and pull the coboundary of the lift back to the kernel complex",
			"∃u:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))). "+
				"∃w:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
				"    u∈«middleComplex»(U).terms(0) ∧ "+
				"    «projCochain»(U,0,u)=«augmentation»(x) ∧ "+
				"    w∈cocycles(«leftComplex»(U),1) ∧ "+
				"    «inclCochain»(U,1,w)=«middleComplex»(U).d(0,u) ∧ "+
				"    «classConnecting»∈cohomology(«leftComplex»(U),1) ∧ "+
				"    w∈«classConnecting»",
			By(cyc, successor, Read(cohomology_long_exact.CoconnectingRepresentative, exact).At(zero, z)))
		data := b.Conjuncts(
			chosen,
			"the lift is supported in degree zero",
			"the lift projects to the augmented section",
			"the connecting cochain is a cocycle",
			"the cocycle maps to the lift differential",
			"the connecting class is a class",
			"the cocycle represents the connecting class")
		u0 := b.Have(
			"the active lift belongs to the middle degree-zero module",
			"u(0)∈«middleLevel»(0,U).carrier",
			By(
				data[0],
				At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, zero, u),
				chain_complex.ComplexModuleDef.At(MC, zero),
				module_record.ModCarrierDef))
		pre := b.Conjuncts(
			b.Have(
				"the three module sheaves are module presheaves",
				"module_site_presheaf(R,C,F',res') ∧ "+
					"module_site_presheaf(R,C,F,res) ∧ "+
					"module_site_presheaf(R,C,F'',res'')",
				By(
					seq[0],
					seq[1],
					seq[2],
					site.ModuleSiteSheafDef.At(R, C, J, Fp, resp),
					site.ModuleSiteSheafDef.At(R, C, J, F, res),
					site.ModuleSiteSheafDef.At(R, C, J, Fpp, respp))),
			"the kernel presheaf",
			"the middle presheaf",
			"the quotient presheaf")
		pRead := b.Conjuncts(
			GroupPremises(
				h[0],
				eachPoint,
				pre[1],
				pre[2],
				seq[4],
				At(
					godement_coefficients.GodementCoefficientResolution,
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					Fpp,
					respp,
					p,
					J,
					zero)),
			"the middle term sheaf",
			"the quotient term sheaf",
			"the objectwise cochain maps",
			"readback of coefficient degree zero",
			"term morphism")[3]
		iRead := b.Conjuncts(
			GroupPremises(
				h[0],
				eachPoint,
				pre[0],
				pre[1],
				seq[3],
				At(
					godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, Fp, resp, F, res, i, J, one)),
			"the kernel term sheaf",
			"the middle term sheaf",
			"the objectwise cochain maps",
			"readback of coefficient degree one",
			"term morphism")[3]
		p0 := b.Have(
			"the active middle lift projects to the quotient unit",
			"«projDegree»(0,U,u(0))=«unitRight»(U,x)",
			By(
				data[1],
				b.Conjuncts(
					GroupPremises(h[3], pRead.At(U)),
					"linearity of the quotient term map",
					"the active quotient value")[1].At(u)))
		d0 := b.Have(
			"the degree-one entry of the lift differential is the active differential",
			"«middleComplex»(U).d(0,u,1)=«godementDifferential»(0,U,u(0))",
			Simp(Fwd(godement_complex.GodementComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			ByArith())
		cochainValue := b.Have(
			"read the degree-one component of the cocycle image",
			"«inclCochain»(U,1,w,1)=«godementDifferential»(0,U,u(0))",
			Simp(Fwd(data[3])),
			By(d0))
		i1 := b.Have(
			"the active connecting cocycle maps to the direct differential of the active lift",
			"«inclDegree»(1,U,w(1))=«godementDifferential»(0,U,u(0))",
			By(
				cochainValue,
				b.Conjuncts(
					GroupPremises(h[3], iRead.At(U)),
					"linearity of the inclusion term map",
					"the active inclusion value")[1].At(w)))
		b.Take(u)
		b.Take(w)
		b.Show(
			"the active entries and class have the required properties",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(
				u0,
				p0,
				data[2],
				i1,
				b.Simplified(data[4], Fwd(singleton)),
				b.Simplified(data[5], Fwd(singleton)),
				cochain_complex.CohomologyClassCarrier.At(FC, one)))
	}),
})}

// godementChosenWitnessCoordinates — the cochain equations of a 0-cochain b
// and a 1-cochain c, read at each tuple, are the conditions of a comparison
// witness.
var godementChosenWitnessCoordinates = godementChosenWitnessCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "godementChosenWitnessCoordinates",
	Key:  "prop_ab3551838c929a55",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"b ∈ «germCech»(S).terms(0)",
			"«cechDiff»(b) = «nextAug» ∧ «cechUnit»(c) = «germCech»(S).neg(«germCech»(S).d(0, b))",
		},
		Conclusion: "«fits»(β, S, b, c)",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0))"},
			{Name: "fits", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"        «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"        «unitAt»(overlap_source(C, t), c(t)) = " +
				"        «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t)))"},
			{Name: "nextAug", Text: "site_cech_augmentation(C, " +
				"    «godementTerm»(1), " +
				"    «godementRestriction»(1), " +
				"    S, " +
				"    β(1))"},
			{Name: "cechDiff", Text: "site_cech_map(C, «godementTerm»(1), S, «godementDifferential»(0))"},
			{Name: "cechUnit", Text: "site_cech_map(C, «godementTerm»(0), S, «unitAt»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		S *Expr[Set[M]],
		_ *Expr[cochainTreeFamily],
		_ *Arrow[augmentationCechTuple, treeClass],
		_ *Arrow[augmentationCechTuple, D],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the supported primitive",
			"the Godement differential equation",
			"the signed Čech equation")
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		b.Do(SplitConjAll(
			Case(
				"the primitive is a degree-zero cochain",
				By(h[0])),
			Case(
				"its Godement differential is the restricted cycle at each tuple",
				Derive(func(c *Argument) {
					c.FixAs[augmentationCechTuple]("t")
					in := c.Assume()
					degree := c.Have(
						"the tuple has degree zero",
						"fst(t)=0",
						BySets(in, cech_complex.OverlapTuplesDef.At(C, S, zero)))
					value := c.Have(
						"the two cochains agree at the tuple",
						"«cechDiff»(b,t)=«nextAug»(t)",
						By(h[1]))
					c.Show(
						"evaluate the coefficient map and augmentation on the active tuple",
						By(c.Simplified(
							value,
							Fwd(cech_complex.SiteCechMapDef),
							Fwd(cech_complex.SiteCechAugmentationDef),
							Fwd(degree),
							Fwd(in))))
				})),
			Case(
				"its negative Čech differential is the unit of the coefficient cocycle",
				Derive(func(c *Argument) {
					t := c.FixAs[augmentationCechTuple]("t")
					in := c.Assume()
					degree := c.Have(
						"the tuple has degree one",
						"fst(t)=1",
						BySets(in, cech_complex.OverlapTuplesDef.At(C, S, one)))
					value := c.Have(
						"the unit cochain equals the negative at the tuple",
						"«cechUnit»(c,t)=«germCech»(S).neg(«germCech»(S).d(0,b),t)",
						By(Normalized, h[2]))
					c.Show(
						"evaluate unit and negation on the active tuple",
						By(
							in,
							c.Simplified(value, Fwd(cech_complex.SiteCechMapDef), Fwd(degree), Fwd(in)),
							chain_complex.ComplexModuleDef,
							module_record.ModNegDef,
							c.Conjuncts(
								GroupPremises(
									in,
									c.Conjuncts(
										At(
											cech_complex.CechDegreeOperations,
											R,
											C,
											c.Term("«godementTerm»(0)"),
											c.Term("«godementRestriction»(0)"),
											S,
											one),
										"the cochains of degree one",
										"their zero",
										"their operations at the tuples of degree one")[2].At(t)),
								"the sum at the tuple",
								"the negative at the tuple",
								"the scalar multiple at the tuple")[1].At(c.Term("«germCech»(S).d(0,b)"))))
				}))))
	}),
})}

// godementChosenWitnessValue — the comparison of a class is the Čech class
// of any comparison witness of any cocycle in it.
var godementChosenWitnessValue = godementChosenWitnessValueThm{family.Add(registry.ProofEntry{
	Name: "godementChosenWitnessValue",
	Key:  "prop_c940aa0038e5c559",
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
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀S:set(M). " +
			"∀β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀b:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"κ ∈ «derived».carrier",
			"β ∈ κ",
			"β ∈ cocycles(«Q», 1)",
			"S ∈ J(U)",
			"c ∈ cocycles(«coefficientCech»(S), 1)",
			"«fits»(β, S, b, c)",
		},
		Conclusion: "«comparison»(κ) = «rawClass»(S, c)",
		Abbrev: Abbrev{
			{Name: "unitAt", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
			{Name: "germCech", Text: "site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0))"},
			{Name: "coefficientCech", Text: "site_cech_complex(R, C, F, res)"},
			{Name: "rawClass", Text: "site_cech_class(R, C, J, F, res, U)"},
			{Name: "cycleModule", Text: "λW:A. " +
				"    restrict_module(«godementTerm»(1, W), " +
				"        group_kernel(«godementTerm»(2, W).zero, " +
				"            «godementTerm»(1, W).carrier, " +
				"            «godementDifferential»(1, W)))"},
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "derived", Text: "sheaf_cohomology(R, C, X, P, a, F, res, U, 1)"},
			{Name: "quotientMap", Text: "site_connecting_map(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «cycleModule», " +
				"    «godementRestriction»(1), " +
				"    «unitAt», " +
				"    «godementDifferential»(0), " +
				"    U)"},
			{Name: "negativeActive", Text: "λβ:(num → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «cycleModule»(U).neg(β(1))"},
			{Name: "signed", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    «quotientMap»(«negativeActive»(β))"},
			{Name: "comparison", Text: "sheaf_cech_comparison(R, C, J, X, P, a, F, res, U)"},
			{Name: "fits", Text: "λβ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
				"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
				"        «godementRestriction»(1, «composite»(t), β(1))) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"        «unitAt»(overlap_source(C, t), c(t)) = " +
				"        «godementTerm»(0, overlap_source(C, t)).neg(«germCech»(S).d(0, b, t)))"},
			{Name: "ordinaryLift", Text: "λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λS:set(M). " +
				"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"    b ∈ «germCech»(S).terms(0) ∧ " +
				"    site_cech_map(C, «cycleModule», S, «godementDifferential»(0), b) = " +
				"    site_cech_augmentation(C, «cycleModule», «godementRestriction»(1), S, s) ∧ " +
				"    site_cech_map(C, «godementTerm»(0), S, «unitAt», c) = «germCech»(S).d(0, b)"},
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
		κ *Expr[Set[cochainTreeFamily]],
		S *Expr[Set[M]],
		β *Expr[cochainTreeFamily],
		b *Arrow[augmentationCechTuple, treeClass],
		c *Arrow[augmentationCechTuple, D],
		given Fact,
	) {
		h := arg.Conjuncts(
			given,
			"the decomposable coverage",
			"the conservative points",
			"the sheaf",
			"the object",
			"the cohomology class",
			"the representative",
			"the Godement cocycle",
			"the cover",
			"the coefficient cocycle",
			"the supported primitive",
			"the pointwise primitive equation",
			"the pointwise sign equation")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		coverage := arg.Conjuncts(
			arg.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"the coverage",
			"the overlap decompositions")[0]
		one := arg.Ctx().Nat(1)
		suc1 := arg.Have(
			"the second successor is two",
			"1+1=2",
			ByArith())
		row := arg.Have(
			"the first augmentation sequence is short exact",
			"site_short_exact( "+
				"    R,C,J,F,res,«godementTerm»(0),«godementRestriction»(0),«cycleModule»,«godementRestriction»(1),«unitAt»,«godementDifferential»( "+
				"        0))",
			By(coverage, h[1], h[2], At(GodementFirstComparisonRow, R, C, J, X, P, a, F, res)))
		pre := arg.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		complex := arg.Have(
			"the Godement sections form a cochain complex",
			"cochain_complex(R,«Q»)",
			By(
				coverage,
				eachPoint,
				pre,
				h[3],
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		linear := arg.Have(
			"the degree-one differential is linear",
			"module_homomorphism(R,«godementTerm»(1,U),«godementTerm»(2,U),«godementDifferential»(1,U))",
			By(
				coverage,
				eachPoint,
				pre,
				h[3],
				suc1,
				At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, U)))
		eval := arg.Have(
			"the active degree of a cocycle evaluates linearly to the cycle sections",
			"module_homomorphism( "+
				"    R,restrict_module(complex_module(«Q»,1),cocycles(«Q»,1)),«cycleModule»(U),λβ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β(1))",
			By(
				complex,
				linear,
				suc1,
				At(godement_complex.GodementCycleSectionMap, R, C, X, P, a, F, res, one, U)))
		cycle := arg.Have(
			"the representative is in the degree-one cycle module",
			"β∈restrict_module(complex_module(«Q»,1),cocycles(«Q»,1)).carrier",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			By(h[6]))
		active := arg.TermAs[treeClass]("β(1)")
		member := arg.Have(
			"the active class is a section of the cycle sheaf",
			"β(1)∈«cycleModule»(U).carrier",
			By(cycle, module_homomorphism.HomIn.Read(eval).AsFact().At(β)))
		negMember := arg.Have(
			"the negative class is also a cycle section",
			"«negativeActive»(β)∈«cycleModule»(U).carrier",
			By(
				member,
				group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(eval))).AsFact().At(
					active)))
		term := arg.Have(
			"the Čech cocycle belongs to the degree-one term",
			"c∈«coefficientCech»(S).terms(1)",
			BySets(
				h[8],
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, D]]]("«coefficientCech»(S)"),
					one)))
		L, rL, Z, rZ :=
			arg.Term("«godementTerm»(0)"),
			arg.Term("«godementRestriction»(0)"),
			arg.Term("«cycleModule»"),
			arg.Term("«godementRestriction»(1)")
		i, p := arg.Term("«unitAt»"), arg.Term("«godementDifferential»(0)")
		ordinary := arg.Have(
			"the negative of the primitive is an ordinary connecting lift",
			"«ordinaryLift»(«negativeActive»(β),S,«germCech»(S).neg(b),c)",
			By(
				coverage,
				h[3],
				row,
				h[7],
				member,
				term,
				h[9],
				h[10],
				h[11],
				At(cechSignedLiftCoordinates, R, C, J, F, res, L, rL, Z, rZ, i, p, U, S, active, b, c)))
		witness := arg.Have(
			"there exists an ordinary connecting lift",
			"∃v:(prod(num,num→prod(M,M))→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
				"    «ordinaryLift»(«negativeActive»(β),S,v,c)",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[sourceGermCech]("«germCech»(S).neg(b)"))
				c.Show(
					"use the negative primitive",
					By(ordinary))
			}))
		value := arg.Have(
			"the augmentation connecting map takes the negative active cycle to the covering class",
			"«signed»(β)=«rawClass»(S,c)",
			By(
				coverage,
				row,
				h[3],
				negMember,
				h[7],
				h[8],
				witness,
				At(
					first_cech_sequence.CechConnectingWitnessValue,
					R,
					C,
					J,
					F,
					res,
					L,
					rL,
					Z,
					rZ,
					i,
					p,
					U,
					arg.Term("«negativeActive»(β)"),
					S,
					c)))
		reading := arg.Conjuncts(
			GroupPremises(
				h[0], h[1], h[2], h[3], At(GodementFirstCechIsomorphism, R, C, J, X, P, a, F, res, U)),
			"the comparison is an isomorphism",
			"the comparison is the signed quotient map",
			"the comparison reads any representative")[2]
		arg.Show(
			"the comparison and the connecting witness give the same class",
			By(h[4], h[5], reading.At(κ, β), value))
	}),
})}

// cechSignedLift — on a cover S of U, for a map of sheaves of modules p from
// G to L, a 0-cochain b of G projecting to the augmentation of a section s of
// L, and a 1-cochain e equal to minus the differential of b, the negative of
// b is a 0-cochain projecting to the augmentation of −s whose differential
// is e: the projection, the augmentation and the differential are linear.
var cechSignedLift = cechSignedLiftThm{family.Add(registry.ProofEntry{
	Name: "cechSignedLift",
	Key:  "prop_dac43103a1dacff2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀L:(A → module_ops(B, H)). " +
			"∀v:(M → H → H). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s:H. " +
			"∀b e:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, G, r)",
			"module_site_sheaf(R, C, J, L, v)",
			"site_sheaf_map(R, C, G, r, L, v, p)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ L(U).carrier",
			"b ∈ «middle».terms(0)",
			"«toQuotient»(b) = «augment»(s)",
			"e = «middle».neg(«middle».d(0, b))",
		},
		Conclusion: "«negLift» ∈ «middle».terms(0) ∧ " +
			"«toQuotient»(«negLift») = «augment»(L(U).neg(s)) ∧ " +
			"e = «middle».d(0, «negLift»)",
		Abbrev: Abbrev{
			{Name: "middle", Text: "site_cech_complex(R, C, G, r, S)"},
			{Name: "quotient", Text: "site_cech_complex(R, C, L, v, S)"},
			{Name: "toQuotient", Text: "site_cech_map(C, L, S, p)"},
			{Name: "augment", Text: "site_cech_augmentation(C, L, v, S)"},
			{Name: "augModule", Text: "restrict_module(complex_module(«quotient», 0), " +
				"    cocycles(«quotient», 0))"},
			{Name: "negLift", Text: "«middle».neg(b)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, H]],
		v *Arrow2[M, H, H],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		s *Expr[H],
		b, _ *Arrow[augmentationCechTuple, E],
		given Fact,
	) {
		h := arg.Conjuncts(
			given,
			"the coverage",
			"the middle sheaf",
			"the quotient sheaf",
			"the projection",
			"the object",
			"the cover",
			"the quotient section",
			"the primitive cochain",
			"the projection equation",
			"the signed unit equation")
		Gpre := arg.Have(
			"the middle sheaf is a module presheaf",
			"module_site_presheaf(R,C,G,r)",
			By(h[1], site.ModuleSiteSheafDef.At(R, C, J, G, r)))
		Lpre := arg.Have(
			"the quotient sheaf is a module presheaf",
			"module_site_presheaf(R,C,L,v)",
			By(h[2], site.ModuleSiteSheafDef.At(R, C, J, L, v)))
		cover := arg.Conjuncts(
			arg.Unfolded(h[0], site.CoverageDef),
			"the category",
			"the arrows of a cover",
			"the identity covers",
			"pullback of covers",
			"composition of covers")
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"read the morphism clause for members of a cover",
					By(h[4], h[5], c.Assume(), cover[1].At(U, S, f)))
			}))
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		Q := arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, E]]]("«middle»")
		T := arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, H]]]("«quotient»")
		Q0, Q1 :=
			arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, E]]]("complex_module(«middle»,0)"),
			arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, E]]]("complex_module(«middle»,1)")
		T0 := arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, H]]]("complex_module(«quotient»,0)")
		projection := arg.TermAs[Fun[Fun[augmentationCechTuple, E], Fun[augmentationCechTuple, H]]](
			"«toQuotient»")
		d := arg.TermAs[Fun[Fun[augmentationCechTuple, E], Fun[augmentationCechTuple, E]]]("«middle».d(0)")
		complex := arg.Have(
			"the middle Čech cochains form a complex",
			"cochain_complex(R,«middle»)",
			By(Gpre, arrows, cech_complex.SiteCechComplex.At(R, C, G, r, S)))
		pMap := arg.Have(
			"the projection induces a cochain map",
			"cochain_map(R,«middle»,«quotient»,λn:num. «toQuotient»)",
			By(Gpre, Lpre, arrows, h[3], cech_complex.CechCochainMap.At(R, C, G, r, L, v, S, p)))
		pHom := arg.Have(
			"the projection is linear in degree zero",
			"module_homomorphism(R,complex_module(«middle»,0),complex_module(«quotient»,0),«toQuotient»)",
			By(cochain_complex.CochainMapHom.Read(pMap).AsFact().At(zero)))
		dHom := arg.Have(
			"the differential is linear from degree zero to degree one",
			"module_homomorphism(R,complex_module(«middle»,0),complex_module(«middle»,1),«middle».d(0))",
			By(
				arg.Have(
					"zero plus one is one",
					"0+1=1",
					ByArith()),
				cochain_complex.CochainCoboundaryHom.Read(complex).AsFact().At(zero)))
		liftIn := arg.Have(
			"the primitive lies in the degree-zero carrier",
			"b∈complex_module(«middle»,0).carrier",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			By(h[7]))
		minus := arg.Have(
			"the negative of the primitive is again a degree-zero cochain",
			"«negLift»∈«middle».terms(0)",
			By(
				liftIn,
				group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(pHom))).AsFact().At(
					b),
				chain_complex.ComplexModuleDef.At(Q, zero),
				module_record.ModuleAdditiveGroupFields,
				module_record.ModCarrierDef,
				module_record.ModNegDef))
		aug := arg.Have(
			"augmentation at degree zero is linear into its cocycle module",
			"module_homomorphism(R,L(U),«augModule»,«augment»)",
			By(
				h[0],
				h[2],
				h[4],
				h[5],
				cech_complex.CechZero.At(R, C, J, L, v, U, S),
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					L.Apply(U),
					arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, H]]]("«augModule»"),
					arg.TermAs[Fun[H, Fun[augmentationCechTuple, H]]]("«augment»"))))
		augNeg := arg.Have(
			"augmentation commutes with the negative of the quotient section",
			"«augment»(L(U).neg(s))=«quotient».neg(«augment»(s))",
			By(
				h[6],
				aug,
				module_homomorphism.HomNeg.At(
					R,
					L.Apply(U),
					arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, H]]]("«augModule»"),
					arg.TermAs[Fun[H, Fun[augmentationCechTuple, H]]]("«augment»"),
					s),
				module_record.RestrictModuleFields,
				chain_complex.ComplexModuleDef.At(T, zero),
				module_record.ModNegDef))
		pNeg := arg.Have(
			"the negative primitive projects to the negative augmented cochain",
			"«toQuotient»(«negLift»)=«quotient».neg(«augment»(s))",
			By(
				liftIn,
				pHom,
				h[8],
				module_homomorphism.HomNeg.At(R, Q0, T0, projection, b),
				chain_complex.ComplexModuleDef.At(Q, zero),
				chain_complex.ComplexModuleDef.At(T, zero),
				module_record.ModNegDef))
		dNeg := arg.Have(
			"the negative primitive has the stipulated unit image as differential",
			"«middle».d(0, «negLift») = e",
			By(
				liftIn,
				dHom,
				h[9],
				module_homomorphism.HomNeg.At(R, Q0, Q1, d, b),
				chain_complex.ComplexModuleDef.At(Q, zero),
				chain_complex.ComplexModuleDef.At(Q, one),
				module_record.ModNegDef))
		arg.Do(SplitConjAll(
			Case(
				"the negative primitive is supported in degree zero",
				By(minus)),
			Case(
				"the projection lifts the negative section",
				By(pNeg, augNeg)),
			Case(
				"its differential is the unit image of the original cocycle",
				By(dNeg))))
	}),
})}

// cechSignedLiftCoordinates converts the signed tuple equations to a Čech connecting lift.
var cechSignedLiftCoordinates = cechSignedLiftCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "cechSignedLiftCoordinates",
	Key:  "prop_d36c89773236b5de",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀L:(A → module_ops(B, H)). " +
			"∀v:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s:H. " +
			"∀b:(prod(num, num → prod(M, M)) → E). " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F, res, G, r, L, v, i, p)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ L(U).carrier",
			"b ∈ «middle».terms(0)",
			"c ∈ «kernel».terms(1)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, 0) ⇒ p(overlap_source(C, t), b(t)) = v(«composite»(t), s)",
			"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, 1) ⇒ " +
				"    i(overlap_source(C, t), c(t)) = G(overlap_source(C, t)).neg(«middle».d(0, b, t))",
		},
		Conclusion: "«negLift» ∈ «middle».terms(0) ∧ " +
			"«toQuotient»(«negLift») = «augment»(L(U).neg(s)) ∧ " +
			"«toMiddle»(c) = «middle».d(0, «negLift»)",
		Abbrev: Abbrev{
			{Name: "middle", Text: "site_cech_complex(R, C, G, r, S)"},
			{Name: "quotient", Text: "site_cech_complex(R, C, L, v, S)"},
			{Name: "toQuotient", Text: "site_cech_map(C, L, S, p)"},
			{Name: "toMiddle", Text: "site_cech_map(C, G, S, i)"},
			{Name: "augment", Text: "site_cech_augmentation(C, L, v, S)"},
			{Name: "augModule", Text: "restrict_module(complex_module(«quotient», 0), " +
				"    cocycles(«quotient», 0))"},
			{Name: "negLift", Text: "«middle».neg(b)"},
			{Name: "kernel", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "composite", Text: "λt:prod(num, num → prod(M, M)). " +
				"    C.compose(fst(snd(t, 0)), snd(snd(t, 0)))"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, H]],
		v *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		s *Expr[H],
		b *Arrow[augmentationCechTuple, E],
		c *Arrow[augmentationCechTuple, D],
		given Fact,
	) {
		h := arg.Conjuncts(
			given,
			"the coverage",
			"the short exact row",
			"the object",
			"the cover",
			"the quotient section",
			"the primitive cochain",
			"the coefficient cochain",
			"the pointwise lift equation",
			"the pointwise signed boundary equation")
		exact := arg.Conjuncts(
			arg.Unfolded(h[1], site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the projection",
			"injectivity and the kernel",
			"local surjectivity")
		Fpre := arg.Have(
			"the kernel sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(exact[0], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		Gpre := arg.Have(
			"the middle sheaf is a module presheaf",
			"module_site_presheaf(R,C,G,r)",
			By(exact[1], site.ModuleSiteSheafDef.At(R, C, J, G, r)))
		Lpre := arg.Have(
			"the quotient sheaf is a module presheaf",
			"module_site_presheaf(R,C,L,v)",
			By(exact[2], site.ModuleSiteSheafDef.At(R, C, J, L, v)))
		cover := arg.Conjuncts(
			arg.Unfolded(h[0], site.CoverageDef),
			"the category",
			"the arrows of a cover",
			"the identity covers",
			"pullback of covers",
			"composition of covers")
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"read the morphism clause for members of a cover",
					By(h[2], h[3], c.Assume(), cover[1].At(U, S, f)))
			}))
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		Q := arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, E]]]("«middle»")
		T := arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, H]]]("«quotient»")
		P := arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, D]]]("«kernel»")
		augModule := arg.TermAs[ModuleOps[B, Fun[augmentationCechTuple, H]]]("«augModule»")
		db := arg.TermAs[Fun[augmentationCechTuple, E]]("«middle».d(0,b)")
		pMap := arg.Have(
			"the projection induces a cochain map",
			"cochain_map(R,«middle»,«quotient»,λn:num. «toQuotient»)",
			By(Gpre, Lpre, arrows, exact[4], cech_complex.CechCochainMap.At(R, C, G, r, L, v, S, p)))
		iMap := arg.Have(
			"the inclusion induces a cochain map",
			"cochain_map(R,«kernel»,«middle»,λn:num. «toMiddle»)",
			By(Fpre, Gpre, arrows, exact[3], cech_complex.CechCochainMap.At(R, C, F, res, G, r, S, i)))
		pHom := arg.Have(
			"the projection is linear at degree zero",
			"module_homomorphism(R,complex_module(«middle»,0),complex_module(«quotient»,0),«toQuotient»)",
			By(cochain_complex.CochainMapHom.Read(pMap).AsFact().At(zero)))
		iHom := arg.Have(
			"the inclusion is linear at degree one",
			"module_homomorphism(R,complex_module(«kernel»,1),complex_module(«middle»,1),«toMiddle»)",
			By(cochain_complex.CochainMapHom.Read(iMap).AsFact().At(one)))
		complex := arg.Have(
			"the middle Čech cochains form a complex",
			"cochain_complex(R,«middle»)",
			By(Gpre, arrows, cech_complex.SiteCechComplex.At(R, C, G, r, S)))
		pImage := arg.Have(
			"the projection of the primitive is a degree-zero quotient cochain",
			"«toQuotient»(b)∈«quotient».terms(0)",
			By(
				h[5],
				module_homomorphism.HomIn.Read(pHom).AsFact().At(b),
				chain_complex.ComplexModuleDef.At(Q, zero),
				chain_complex.ComplexModuleDef.At(T, zero),
				module_record.ModCarrierDef))
		iImage := arg.Have(
			"the image of the coefficient cochain is a degree-one middle cochain",
			"«toMiddle»(c)∈«middle».terms(1)",
			By(
				h[6],
				module_homomorphism.HomIn.Read(iHom).AsFact().At(c),
				chain_complex.ComplexModuleDef.At(P, one),
				chain_complex.ComplexModuleDef.At(Q, one),
				module_record.ModCarrierDef))
		dImage := arg.Have(
			"the differential of the primitive is a degree-one cochain",
			"«middle».d(0,b)∈«middle».terms(1)",
			By(h[5], At(cochain_complex.CochainCoboundaryIn.Read(complex), zero, b)))
		negDiff := arg.Have(
			"the negative differential is supported in degree one",
			"«middle».neg(«middle».d(0,b))∈«middle».terms(1)",
			By(
				dImage,
				group.InvIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(iHom))).AsFact().At(db),
				chain_complex.ComplexModuleDef.At(Q, one),
				module_record.ModCarrierDef,
				module_record.ModNegDef,
				module_record.ModuleAdditiveGroupFields))
		augHom := arg.Have(
			"augmentation is linear into the quotient cocycles",
			"module_homomorphism(R,L(U),«augModule»,«augment»)",
			By(
				h[0],
				exact[2],
				h[2],
				h[3],
				cech_complex.CechZero.At(R, C, J, L, v, U, S),
				module_homomorphism.ModuleIsomorphismDef.At(R, L.Apply(U), augModule,
					arg.TermAs[Fun[H, Fun[augmentationCechTuple, H]]]("«augment»"))))
		aImage := arg.Have(
			"the augmented section is a degree-zero quotient cochain",
			"«augment»(s)∈«quotient».terms(0)",
			BySets(
				h[4],
				module_homomorphism.HomIn.Read(augHom).AsFact().At(s),
				cochain_complex.CocyclesDef.At(T, zero)))
		liftValues := arg.Have(
			"projection and augmentation agree on the degree-zero overlap tuples",
			"∀t:prod(num,num→prod(M,M)). t∈overlap_tuples(C,S,0) ⇒ «toQuotient»(b,t)=«augment»(s,t)",
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				length := c.Have(
					"the tuple has degree zero",
					"fst(t)=0",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, S, zero)))
				c.Show(
					"evaluate the map and augmentation on the active tuple",
					Simp(
						Fwd(cech_complex.SiteCechMapDef),
						Fwd(cech_complex.SiteCechAugmentationDef),
						Fwd(length),
						Fwd(in)),
					By(in, h[7].At(t)))
			}))
		unitValues := arg.Have(
			"the unit image and the negative differential agree on the degree-one overlap tuples",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 1)",
				},
				Conclusion: "«toMiddle»(c, t) = «middle».neg(«middle».d(0, b), t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				length := c.Have(
					"the tuple has degree one",
					"fst(t)=1",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, S, one)))
				negation := c.Conjuncts(
					GroupPremises(
						in,
						c.Conjuncts(
							At(cech_complex.CechDegreeOperations, R, C, G, r, S, one),
							"the cochains of degree one",
							"their zero",
							"their operations at the tuples of degree one")[2].At(t)),
					"the sum at the tuple",
					"the negative at the tuple",
					"the scalar multiple at the tuple")[1]
				negative := c.Have(
					"the cochain negative gives the negative of the value",
					"«middle».neg(«middle».d(0,b),t)=G(overlap_source(C, t)).neg(«middle».d(0,b,t))",
					By(negation.At(db), chain_complex.ComplexModuleDef, module_record.ModNegDef))
				c.Show(
					"read the signed equation at the chosen tuple",
					Simp(Fwd(cech_complex.SiteCechMapDef), Fwd(length), Fwd(in), Fwd(negative)),
					By(in, h[8].At(t)))
			}))
		liftEq := arg.Have(
			"the degree-zero cochains agree everywhere",
			"«toQuotient»(b)=«augment»(s)",
			By(
				pImage,
				aImage,
				liftValues,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef,
				At(
					cech_complex.CechCochainExtensionality,
					C,
					L,
					v,
					S,
					zero,
					arg.TermAs[Fun[augmentationCechTuple, H]]("«toQuotient»(b)"),
					arg.TermAs[Fun[augmentationCechTuple, H]]("«augment»(s)"))))
		unitEq := arg.Have(
			"the degree-one cochains agree everywhere",
			"«toMiddle»(c)=«middle».neg(«middle».d(0,b))",
			By(
				iImage,
				negDiff,
				unitValues,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef,
				At(
					cech_complex.CechCochainExtensionality,
					C,
					G,
					r,
					S,
					one,
					arg.TermAs[Fun[augmentationCechTuple, E]]("«toMiddle»(c)"),
					arg.TermAs[Fun[augmentationCechTuple, E]]("«middle».neg(«middle».d(0,b))"))))
		arg.Show(
			"negate the primitive to recover the usual connecting sign",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				liftEq,
				unitEq,
				exact[1],
				exact[2],
				exact[4],
				At(
					cechSignedLift,
					R,
					C,
					J,
					G,
					r,
					L,
					v,
					p,
					U,
					S,
					s,
					b,
					arg.TermAs[Fun[augmentationCechTuple, E]]("«toMiddle»(c)"))))
	}),
})}

type augmentationCechTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

type sourceGermCech = Fun[augmentationCechTuple, treeClass]
