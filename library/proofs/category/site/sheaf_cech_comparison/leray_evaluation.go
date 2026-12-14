package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayOrdinarySectionPreimage — every degree-zero Čech class comes from a section
// over U.
var lerayOrdinarySectionPreimage = lerayOrdinarySectionPreimageThm{family.Add(registry.ProofEntry{
	Name: "lerayOrdinarySectionPreimage",
	Key:  "prop_1dd6b1595e8bfccc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"c ∈ cohomology(«lerayCechF», 0)",
		},
		Conclusion: "∃s:D. s ∈ F(U).carrier ∧ c = cech_section_class(R, C, F, res, S, s)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]],
		c *Expr[Set[cechCochain[D]]], coverage, sheaf, object, cover, class Fact,
	) {
		f := b.TermAs[Fun[D, Set[cechCochain[D]]]]("cech_section_class(R, C, F, res, S)")
		M := b.TermAs[ModuleOps[B, Set[cechCochain[D]]]]("cohomology_module(«lerayCechF», 0)")
		carrier := b.TermAs[Set[D]]("F(U).carrier")
		Q := b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«lerayCechF»")
		iso := b.Have(
			"every zero class on the cover comes from a section",
			"module_isomorphism(R, "+
				"    F(U), "+
				"    cohomology_module(«lerayCechF», 0), "+
				"    cech_section_class(R, C, F, res, S))",
			By(coverage, sheaf, object, cover, cech_complex.CechZeroSections.At(R, C, J, F, res, U, S)))
		onto := b.Have(
			"the image of the section class map is the carrier of the degree-zero cohomology",
			"image(cech_section_class(R, C, F, res, S), F(U).carrier) = "+
				"cohomology_module(«lerayCechF», 0).carrier",
			By(iso, module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(U), M, f)))
		inImage := b.Have(
			"the given zero class is in that image",
			"c ∈ image(cech_section_class(R, C, F, res, S), F(U).carrier)",
			By(class, onto, cochain_complex.CohomologyClassCarrier.At(Q, b.Ctx().Nat(0))))
		b.Show(
			"choose a section whose class is c",
			By(inImage, set_basic.InImage.At(f, carrier, c)))
	}),
})}

// lerayCycleSectionPreimage — under the overlap hypothesis every positive Čech
// class lifts through the connecting tower to a section of the cycle sheaf.
var lerayCycleSectionPreimage = lerayCycleSectionPreimageThm{family.Add(registry.ProofEntry{
	Name: "lerayCycleSectionPreimage",
	Key:  "prop_44359d8acaba79fb",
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
			"∀n:num. " +
			"∀c:set(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
			"c ∈ cohomology(«lerayCechF», n + 1)",
		},
		Conclusion: "∃s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    s ∈ «godementCycleSheaf»(n + 1, U).carrier ∧ c = «cechLift»(n, s)",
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
		n *Expr[Nat],
		c *Expr[Set[cechCochain[D]]],
		decomposable, points, sheaf, object, cover, acyclic, class Fact,
	) {
		f := b.TermAs[Fun[treeClass, Set[cechCochain[D]]]]("«cechLift»(n)")
		cycles := b.TermAs[Set[treeClass]]("«godementCycleSheaf»(n + 1, U).carrier")
		Q := b.TermAs[chain_complex.ComplexOps[B, cechCochain[D]]]("«lerayCechF»")
		onto := b.Have(
			"the tower on sections is onto the carrier of the Čech cohomology",
			"image(«cechLift»(n), «godementCycleSheaf»(n + 1, U).carrier) = "+
				"cohomology_module(«lerayCechF», n + 1).carrier",
			By(
				decomposable,
				points,
				sheaf,
				object,
				cover,
				acyclic,
				lerayCechTowerOnSections.At(R, C, J, X, P, a, F, res, U, S, n)))
		inImage := b.Have(
			"the given class lies in the image of the tower on sections",
			"c ∈ image(«cechLift»(n), «godementCycleSheaf»(n + 1, U).carrier)",
			By(class, onto, cochain_complex.CohomologyClassCarrier.At(Q, b.TermAs[Nat]("n + 1"))))
		b.Show(
			"choose a section of the cycle sheaf over c",
			By(inImage, set_basic.InImage.At(f, cycles, c)))
	}),
})}

// leraySectionEvaluation — in degree zero the comparison takes the Čech class of a
// section to its Godement class.
var leraySectionEvaluation = leraySectionEvaluationThm{family.Add(registry.ProofEntry{
	Name: "leraySectionEvaluation",
	Key:  "prop_13779402e5df3ce6",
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
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ F(U).carrier",
		},
		Conclusion: "leray_comparison(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    F, " +
			"    res, " +
			"    U, " +
			"    S, " +
			"    0, " +
			"    cech_section_class(R, C, F, res, S, s)) = " +
			"godement_section_class(R, C, X, P, a, F, res, U, s)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]], s *Expr[D],
		coverage, sheaf, object, cover, member Fact,
	) {
		sections := b.TermAs[Fun[D, Set[cechCochain[D]]]]("cech_section_class(R, C, F, res, S)")
		classes := b.TermAs[ModuleOps[B, Set[cechCochain[D]]]]("cohomology_module(«lerayCechF», 0)")
		carrier := b.TermAs[Set[D]]("F(U).carrier")
		iso := b.Have(
			"sections correspond bijectively to the zero classes on the cover",
			"module_isomorphism(R, "+
				"    F(U), "+
				"    cohomology_module(«lerayCechF», 0), "+
				"    cech_section_class(R, C, F, res, S))",
			By(coverage, sheaf, object, cover, cech_complex.CechZeroSections.At(R, C, J, F, res, U, S)))
		injective := b.Have(
			"the class of a section determines the section",
			"injective_on(F(U).carrier, cech_section_class(R, C, F, res, S))",
			By(iso, module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(U), classes, sections)))
		preimage := b.Have(
			"choosing a preimage of the class returns the original section",
			"inverse_on(F(U).carrier, "+
				"    cech_section_class(R, C, F, res, S), "+
				"    cech_section_class(R, C, F, res, S, s)) = "+
				"s",
			By(injective, member, functions.InverseOnLeft.At(carrier, sections, s)))
		comparison := b.Have(
			"in degree zero the comparison goes through sections over U",
			"leray_comparison(R, C, X, P, a, F, res, U, S, 0) = "+
				"godement_section_class(R, C, X, P, a, F, res, U) ∘ "+
				"inverse_on(F(U).carrier, cech_section_class(R, C, F, res, S))",
			By(LerayComparisonDef.At(R, C, X, P, a, F, res, U, S, b.Ctx().Nat(0))))
		b.Show(
			"the comparison takes the Čech class of s to the Godement class of s",
			Simp(Fwd(comparison), Fwd(functions.ComposeApply), Fwd(preimage)),
			Basic())
	}),
})}

// lerayTowerEvaluation — a section of the cycle sheaf gives corresponding Čech and
// Godement classes in positive degree, since the two towers have the same kernel.
var lerayTowerEvaluation = lerayTowerEvaluationThm{family.Add(registry.ProofEntry{
	Name: "lerayTowerEvaluation",
	Key:  "prop_dbd7b387548af361",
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
			"∀n:num. " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"«acyclicOverlaps»(S)",
			"s ∈ «godementCycleSheaf»(n + 1, U).carrier",
		},
		Conclusion: "leray_comparison(R, C, X, P, a, F, res, U, S, n + 1, «cechLift»(n, s)) = " +
			"«godementLift»(n, s)",
	}, func(
		b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		U *Expr[A], S *Expr[Set[M]], n *Expr[Nat], s *Expr[treeClass],
		decomposable, points, sheaf, object, cover, acyclic, cycle Fact,
	) {
		coverage := cech_complex.DecomposableCoverageCoverage.Read(decomposable)
		cech := b.Conjuncts(
			GroupPremises(
				decomposable, points, sheaf, object, cover, acyclic,
				lerayCechTowerOnSections.At(R, C, J, X, P, a, F, res, U, S, n)),
			"the Čech map of sections is linear",
			"it is onto the Čech classes",
			"its kernel is the image of the preceding differential")
		godement := b.Conjuncts(
			GroupPremises(
				coverage, points, sheaf, object,
				lerayGodementTowerOnSections.At(R, C, J, X, P, a, F, res, U, n)),
			"the Godement map of sections is linear",
			"it is onto the Godement classes",
			"its kernel is that same image")
		kernels := b.Have(
			"the tower maps on sections have the same kernel",
			"group_kernel(cohomology_module(«lerayCechF», n + 1).zero, "+
				"    «godementCycleSheaf»(n + 1, U).carrier, "+
				"    «cechLift»(n)) = "+
				"group_kernel(cohomology_module(«lerayGodementF», n + 1).zero, "+
				"    «godementCycleSheaf»(n + 1, U).carrier, "+
				"    «godementLift»(n))",
			By(cech[2], godement[2]))
		cechValue := b.TermAs[Fun[treeClass, Set[cechCochain[D]]]]("«cechLift»(n)")
		godementValue := b.TermAs[Fun[treeClass, Set[leraySheafCochain[D]]]]("«godementLift»(n)")
		quotient := b.Conjuncts(
			GroupPremises(
				cech[0], godement[0], cech[1], godement[1], kernels,
				module_homomorphism.CommonKernelPreimageIsomorphism.At(
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«godementCycleSheaf»(n + 1, U)"),
					b.TermAs[ModuleOps[B, Set[cechCochain[D]]]]("cohomology_module(«lerayCechF», n + 1)"),
					b.TermAs[ModuleOps[B, Set[leraySheafCochain[D]]]]("cohomology_module(«lerayGodementF», n + 1)"),
					cechValue, godementValue)),
			"the common quotient identifies the Čech and Godement classes",
			"every section over a Čech class gives the same Godement class")
		shift := b.Have(
			"the degree n + 1 is positive and its predecessor is n",
			"n + 1 - 1 = n ∧ n + 1 ≠ 0",
			ByArith())
		comparison := b.Have(
			"the comparison chooses a section over the Čech class, then applies the Godement tower",
			"leray_comparison(R, C, X, P, a, F, res, U, S, n + 1) = "+
				"«godementLift»(n) ∘ inverse_on(«godementCycleSheaf»(n + 1, U).carrier, «cechLift»(n))",
			By(shift, LerayComparisonDef.At(R, C, X, P, a, F, res, U, S, b.TermAs[Nat]("n + 1"))))
		b.Show(
			"the section s already supplies the desired preimage of its Čech class",
			By(
				comparison,
				cycle,
				quotient[1].At(s),
				functions.ComposeApply.At(
					godementValue,
					b.TermAs[Fun[Set[cechCochain[D]], treeClass]](
						"inverse_on(«godementCycleSheaf»(n + 1, U).carrier, «cechLift»(n))"))))
	}),
})}
