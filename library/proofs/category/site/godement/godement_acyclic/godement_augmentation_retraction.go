package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

type familyTree = Fun[liftPath, Prod[A, Prod[Z, germFamily]]]

type familyTreeClass = Set[familyTree]

// godementAugmentationRetraction — evaluating the leaves of the degree-zero
// families of germ families is a map of presheaves back to the germ families,
// and it retracts the augmentation.
var godementAugmentationRetraction = godementAugmentationRetractionThm{family.Add(registry.ProofEntry{
	Name: "godementAugmentationRetraction",
	Key:  "prop_c8aae57efbf526f4",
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
		Conclusion: "site_sheaf_map(R, " +
			"    C, " +
			"    «zeroOfFamily», " +
			"    «zeroOfFamilyRes», " +
			"    «germFamilies», " +
			"    «germRestriction», " +
			"    «evaluateLeaves») ∧ " +
			"(∀U:A. ∀x:(prod(I, Z) → set(prod(A, prod(Z, D)))). " +
			"    U ∈ C.objects ∧ x ∈ «germFamilies»(U).carrier ⇒ " +
			"    «evaluateLeaves»(U, «unitOfFamily»(U, x)) = x)",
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
			{Name: "doubleFamilies", Text: "godement_sheaf(C, X, P, a, «germFamilies», «germRestriction»)"},
			{Name: "doubleRestriction", Text: "godement_sheaf_restriction(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «germFamilies», " +
				"    «germRestriction»)"},
			{Name: "doubleFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «germFamilies», «germRestriction»)"},
			{Name: "pointEvaluation", Text: "λq:prod(I, Z). «evaluate»(fst(q))"},
			{Name: "familyEvaluation", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «germFactors», «pointEvaluation»)"},
			{Name: "doubleUnit", Text: "λU:A. λs:(prod(I, Z) → set(prod(A, prod(Z, D)))). λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        «pointGerm»(fst(q), U, snd(q), s), " +
				"        «doubleFactors»(q).zero)"},
			{Name: "zeroOfFamily", Text: "godement_module(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «germFamilies», " +
				"    «germRestriction», " +
				"    0)"},
			{Name: "zeroOfFamilyRes", Text: "godement_restriction(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «germFamilies», " +
				"    «germRestriction», " +
				"    0)"},
			{Name: "unitOfFamily", Text: "godement_unit(R, C, X, P, a, «germFamilies», «germRestriction»)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the coefficient module presheaf")
		G, r :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		category := b.Have(
			"the coverage gives a category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		presheaf := b.Have(
			"the families of original germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(
				h[0],
				h[1],
				h[2],
				site.CoverageDef.At(C, J),
				At(godement_germ_families.GodementFamiliesPresheaf, R, C, J, X, P, a, F, res)))
		counit := b.Have(
			"evaluation is natural and splits the section germ map",
			"site_sheaf_map( "+
				"    R,C,«doubleFamilies»,«doubleRestriction»,«germFamilies»,«germRestriction»,«familyEvaluation») ∧ "+
				"(∀U:A. ∀x:(prod(I,Z)→set(prod(A,prod(Z,D)))). "+
				"    U∈C.objects ∧ x∈«germFamilies»(U).carrier ⇒ «familyEvaluation»(U,«doubleUnit»(U,x))=x)",
			By(h[0], h[1], h[2], At(godement_germ_families.GodementFamilyCounit, R, C, J, X, P, a, F, res)))
		laws := b.Conjuncts(
			counit,
			"evaluation is a map of presheaves",
			"evaluation splits the section germ map")
		compare := b.Have(
			"the degree zero comparison for families is natural",
			"site_sheaf_map( "+
				"    R,C,«zeroOfFamily»,«zeroOfFamilyRes»,«doubleFamilies»,«doubleRestriction»,«readFamilyLeaves»)",
			By(h[0], h[1], presheaf, godement_terms.GodementZeroNaturalMaps.At(R, C, J, X, P, a, G, r)))
		b.Show(
			"take the degree zero comparison followed by evaluation",
			SplitConj(
				Case(
					"the retraction is a map of module presheaves",
					By(
						category,
						compare,
						laws[0],
						site.SiteSheafMapCompose.At(
							R,
							C,
							b.TermAs[Fun[A, ModuleOps[B, familyTreeClass]]]("«zeroOfFamily»"),
							b.TermAs[Fun2[M, familyTreeClass, familyTreeClass]]("«zeroOfFamilyRes»"),
							b.TermAs[Fun[A, ModuleOps[B, iteratedGermFamily]]]("«doubleFamilies»"),
							b.TermAs[Fun2[M, iteratedGermFamily, iteratedGermFamily]]("«doubleRestriction»"),
							G,
							r,
							b.TermAs[Fun2[A, familyTreeClass, iteratedGermFamily]]("«readFamilyLeaves»"),
							b.TermAs[Fun2[A, iteratedGermFamily, germFamily]]("«familyEvaluation»")))),
				Case(
					"the retraction splits the augmentation",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[germFamily]("x")
						in := c.Assume()
						read := c.Have(
							"reading the augmentation gives the family of section germs",
							"«readFamilyLeaves»(U,«unitOfFamily»(U,x))=«doubleUnit»(U,x)",
							By(h[0], h[1], presheaf, in, godement_terms.GodementUnitValues.At(R, C, J, X, P, a, G, r, U, x)))
						c.Show(
							"evaluate the family of section germs",
							Simp(Fwd(read)),
							By(in, laws[1].At(U, x)))
					})),
			))
	}),
})}
