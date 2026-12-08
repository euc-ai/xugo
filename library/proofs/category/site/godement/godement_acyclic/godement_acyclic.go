package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementAcyclic — the sheaf of families of germs of a presheaf of modules is
// a sheaf with no cohomology in positive degrees. The presheaf need not be a
// sheaf: evaluation at the representing lift splits the augmentation of its
// families of germs, and the induced contractions commute with the initial
// cofaces and split each final coface.
var GodementAcyclic = godementAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GodementAcyclic",
	Key:  "prop_aa87e6ae743726a3",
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
		Conclusion: "module_site_sheaf(R, " +
			"    C, " +
			"    J, " +
			"    godement_sheaf(C, X, P, a, F, res), " +
			"    godement_sheaf_restriction(C, X, P, a, F, res)) ∧ " +
			"sheaf_acyclic(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    godement_sheaf(C, X, P, a, F, res), " +
			"    godement_sheaf_restriction(C, X, P, a, F, res))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "λi:I. " +
				"    site_germ(C, P(i), a(i), λV:A. «germFamilies»(V).carrier, «germRestriction»)"},
			{Name: "representativeValues", Text: "λi:I. " +
				"λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    {r((i, z)):set(prod(A, prod(Z, D))) | " +
				"        V:A, " +
				"        z:Z, " +
				"        r:prod(I, Z) → set(prod(A, prod(Z, D))) | " +
				"        V ∈ C.objects ∧ " +
				"        z ∈ P(i, V) ∧ " +
				"        r ∈ «germFamilies»(V).carrier ∧ " +
				"        «pointGerm»(i, V, z, r) = β}"},
			{Name: "evaluate", Text: "λi:I. λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    big_union(«representativeValues»(i, β))"},
			{Name: "pointEvaluation", Text: "λq:prod(I, Z). «evaluate»(fst(q))"},
			{Name: "familyEvaluation", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «germFactors», «pointEvaluation»)"},
			{Name: "readFamilyLeaves", Text: "λU:A. " +
				"λθ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        ⋃{ " +
				"            site_germ(C, P(fst(q)), a(fst(q)), λW:A. «germFamilies»(W).carrier, «germRestriction»)(fst(w(«singlePath»(q))), fst(snd(w(«singlePath»(q)))), snd(snd(w(«singlePath»(q))))):set( " +
				"                prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))) | " +
				"            w:prod(num, num → prod(I, Z)) → " +
				"            prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D))))) | " +
				"            w ∈ θ}, " +
				"        site_stalk(C, P(fst(q)), a(fst(q)), «germFamilies», «germRestriction»).zero)"},
			{Name: "evaluateLeaves", Text: "λU:A. " +
				"λθ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    «familyEvaluation»(U, «readFamilyLeaves»(U, θ))"},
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
		coverage, points, modules Fact,
	) {
		G, r :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		germs := b.Have(
			"the families of germs are a presheaf of modules",
			"module_site_presheaf(R, C, «germFamilies», «germRestriction»)",
			By(
				coverage,
				site.CoverageDef.At(C, J),
				points,
				modules,
				At(godement_germ_families.GodementFamiliesPresheaf, R, C, J, X, P, a, F, res)))
		retraction := b.Simplified(
			GroupPremises(
				coverage, points, modules, At(godementAugmentationRetraction, R, C, J, X, P, a, F, res)))
		b.Show(
			"families of germs form a sheaf with exact sections in positive degrees",
			SplitConj(
				Case(
					"the families of germs are a sheaf",
					By(
						coverage,
						points,
						modules,
						At(godement_germ_families.GodementFamiliesSheaf, R, C, J, X, P, a, F, res))),
				Case(
					"the split augmentation contracts the cochain complex of its sections",
					By(
						coverage,
						points,
						germs,
						retraction,
						godementSplitAugmentationAcyclic.At(
							R, C, J, X, P, a, G, r, b.TermAs[Fun2[A, familyTreeClass, germFamily]]("«evaluateLeaves»")))),
			))
	}),
})}
