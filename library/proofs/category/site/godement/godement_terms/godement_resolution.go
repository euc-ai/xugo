// The terms of the Godement resolution of a presheaf of modules: they are
// sheaves (GodementLevelsSheaves), and the terms of degree 0 and n + 1 are
// the sheaves of families of germs of F and of the term of degree n
// (GodementDegreeZeroGerms, GodementSuccessorGerms).

package godement_terms

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementLevelsSheaves — every term of the Godement resolution of a presheaf of modules is a sheaf of
// modules for the coverage, whatever family of points it is built on.
var GodementLevelsSheaves = godementLevelsSheavesThm{family.Add(registry.ProofEntry{
	Name: "GodementLevelsSheaves",
	Key:  "prop_d64bebc7ab74b204",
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
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "module_site_sheaf(R, " +
			"    C, " +
			"    J, " +
			"    godement_module(R, C, X, P, a, F, res, n), " +
			"    godement_restriction(R, C, X, P, a, F, res, n))",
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
		b.Show(
			"the induction over the degrees carries the sheaf condition",
			By(given, At(GodementLevels, R, C, J, X, P, a, F, res, n)))
	}),
})}

// GodementDegreeZeroGerms — the term of degree 0 of the Godement resolution is the sheaf of families of
// germs of F: reading a class at the chains of length one is an isomorphism onto the families of germs
// over each object, and it commutes with the restrictions.
var GodementDegreeZeroGerms = godementDegreeZeroGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementDegreeZeroGerms",
	Key:  "prop_1550c3993b2d1db2",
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
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "(∀U:A. " +
			"    U ∈ C.objects ⇒ " +
			"    module_isomorphism(R, " +
			"        «godementTerm»(0, U), " +
			"        godement_sheaf(C, X, P, a, F, res, U), " +
			"        «germsOfLeaves»(U))) ∧ " +
			"(∀f:M. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    f ∈ C.morphisms ∧ γ ∈ «godementTerm»(0, C.target(f)).carrier ⇒ " +
			"    «germsOfLeaves»(C.source(f), «godementRestriction»(0, f, γ)) = " +
			"    godement_sheaf_restriction(C, X, P, a, F, res, f, «germsOfLeaves»(C.target(f), γ)))",
		Abbrev: Abbrev{
			// A class of trees of degree 0 as a family of germs: at a lift, the germ its representatives choose there.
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
		coverage, points, presheaf Fact,
	) {
		b.Show(
			"the leaf germs identify degree zero with the families of germs",
			SplitConj(
				Case(
					"over each object reading the leaf germs is an isomorphism",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						c.Show(
							"at each lift take the leaf germ",
							By(
								coverage,
								points,
								presheaf,
								c.Assume(),
								site.CoverageCategory.At(C, J),
								At(GodementZeroIdentification, R, C, J, X, P, a, F, res, U)))
					})),
				Case(
					"the leaf germs commute with restriction",
					Derive(func(c *Argument) {
						f, gamma := c.FixAs[M]("f"), c.FixAs[treeClass]("γ")
						c.Show(
							"restriction pulls the first lift of the represented family",
							By(
								coverage,
								points,
								presheaf,
								c.Assume(),
								At(godementZeroNaturality, R, C, J, X, P, a, F, res, f, gamma)))
					})),
			))
	}),
})}

// GodementSuccessorGerms — the term of degree n + 1 of the Godement resolution is the sheaf of families of
// germs of the term of degree n: reading at each lift the germ of the class of the subtree below it is
// an isomorphism over each object, and it commutes with the restrictions.
var GodementSuccessorGerms = godementSuccessorGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementSuccessorGerms",
	Key:  "prop_d7b31c0cc0c29673",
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
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "(∀U:A. " +
			"    U ∈ C.objects ⇒ " +
			"    module_isomorphism(R, " +
			"        «godementTerm»(n + 1, U), " +
			"        godement_sheaf(C, X, P, a, «godementTerm»(n), «godementRestriction»(n), U), " +
			"        «germsOfSubtrees»(U))) ∧ " +
			"(∀f:M. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    f ∈ C.morphisms ∧ γ ∈ «godementTerm»(n + 1, C.target(f)).carrier ⇒ " +
			"    «germsOfSubtrees»(C.source(f), «godementRestriction»(n + 1, f, γ)) = " +
			"    godement_sheaf_restriction(C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        «godementTerm»(n), " +
			"        «godementRestriction»(n), " +
			"        f, " +
			"        «germsOfSubtrees»(C.target(f), γ)))",
		Abbrev: Abbrev{
			// A class of trees of degree n + 1 as a family of germs of classes of degree n: at a lift, the germ of the class of the subtree below it.
			{Name: "germsOfSubtrees", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        ⋃{ " +
				"            site_germ(C, P(fst(q)), a(fst(q)), λW:A. «godementTerm»(n, W).carrier, «godementRestriction»(n), fst(τ(«singlePath»(q))), fst(snd(τ(«singlePath»(q)))), godement_class(R, C, X, P, a, F, res, n, fst(τ(«singlePath»(q))), λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c)))):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ γ}, " +
				"        site_stalk(C, P(fst(q)), a(fst(q)), «godementTerm»(n), «godementRestriction»(n)).zero)"},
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
		coverage, points, presheaf Fact,
	) {
		successor := b.Simplified(
			GroupPremises(
				coverage, points, presheaf, At(GodementSuccessorSheafIdentification, R, C, J, X, P, a, F, res, n)),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd),
			Fwd(carrier.SingleEntry))
		parts := b.Conjuncts(
			successor,
			"the subtree germs give isomorphisms",
			"the subtree germs form a map of presheaves",
			"a represented class reads its subtree germs")
		natural := b.Conjuncts(
			b.Unfolded(parts[1], site.SiteSheafMapDef),
			"the subtree germ maps are linear",
			"the subtree germ maps commute with restriction")
		b.Show(
			"the subtree germs identify the successor term with the families of germs",
			SplitConj(
				Case(
					"over each object reading the subtree germs is an isomorphism",
					By(parts[0])),
				Case(
					"the subtree germs commute with restriction",
					By(natural[1])),
			))
	}),
})}
