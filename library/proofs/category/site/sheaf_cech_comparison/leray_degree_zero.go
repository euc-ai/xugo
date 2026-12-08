package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

type lerayCechCochain = Fun[Prod[Nat, Fun[Nat, Prod[M, M]]], D]

// lerayDegreeZero — for a sheaf on a site with conservative points, the
// degree-zero Čech cohomology on a cover of U and the degree-zero sheaf
// cohomology over U are isomorphic: both are the sections over U.
var lerayDegreeZero = lerayDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "lerayDegreeZero",
	Key:  "prop_fa5afdcd6c0298f8",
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
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
		},
		Conclusion: "module_isomorphic(R, «cech H», sheaf_cohomology(R, C, X, P, a, F, res, U, 0))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "T", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cech H", Text: "cohomology_module(«Q», 0)"},
			{Name: "sheaf H", Text: "cohomology_module(«T», 0)"},
			{Name: "cech comparison", Text: "coset_map(«Q».add, coboundaries(«Q», 0)) ∘ " +
				"site_cech_augmentation(C, F, res, S)"},
			{Name: "godement comparison", Text: "coset_map(«T».add, coboundaries(«T», 0)) ∘ " +
				"λs:D. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, F, res, U, s), " +
				"        godement_module(R, C, X, P, a, F, res, m, U).zero)"},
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
		S *Expr[Set[M]],
		given Fact,
	) {
		cech := b.Have(
			"the Čech augmentation gives the section comparison",
			"module_isomorphism(R,F(U),«cech H»,«cech comparison»)",
			By(given, At(lerayCechZeroSections, R, C, J, F, res, U, S)))
		godement := b.Have(
			"the Godement augmentation gives the section comparison",
			"module_isomorphism(R,F(U),«sheaf H»,«godement comparison»)",
			By(given, At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, a, F, res, U)))
		cechIso := b.Have(
			"the section module is isomorphic to Čech degree zero",
			"module_isomorphic(R,F(U),«cech H»)",
			By(cech, module_homomorphism.IsomorphicOfIsomorphism))
		sheafIso := b.Have(
			"the section module is isomorphic to sheaf degree zero",
			"module_isomorphic(R,F(U),«sheaf H»)",
			By(godement, module_homomorphism.IsomorphicOfIsomorphism))
		cechH := b.TermAs[ModuleOps[B, Set[lerayCechCochain]]]("«cech H»")
		sheafH := b.TermAs[ModuleOps[B, Set[cochainTreeFamily]]]("«sheaf H»")
		b.Show(
			"both degree-zero modules identify with sections over U",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(
				cechIso,
				sheafIso,
				At(module_homomorphism.IsomorphicSym, R, F.Apply(U), cechH),
				At(module_homomorphism.IsomorphicTrans, R, cechH, F.Apply(U), sheafH)))
	}),
})}
