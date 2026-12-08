package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCofaceComparisonLaws — the laws the contraction of the Godement
// resolution reads: every term is a presheaf of modules, each successor term
// is the presheaf of germ families of the term before it, the cofaces are maps
// of presheaves read through those comparisons, and the augmentation is read
// through the germs of sections.
var godementCofaceComparisonLaws = godementCofaceComparisonLawsThm{family.Add(registry.ProofEntry{
	Name: "godementCofaceComparisonLaws",
	Key:  "prop_f707b6b88d5517c7",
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
		Conclusion: "«termsArePresheaves» ∧ " +
			"«termComparisons» ∧ " +
			"«termCofaces» ∧ " +
			"«zeroCofaceReads» ∧ " +
			"«shiftCofacesRead» ∧ " +
			"«baseComparisons» ∧ " +
			"«baseUnitReads» ∧ " +
			"«baseShiftReads»",
		Abbrev: Abbrev{
			{Name: "termsArePresheaves", Text: "∀k:num. " +
				"    module_site_presheaf(R, C, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "termFamilies", Text: "λk:num. " +
				"    godement_sheaf(C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "termFamilyRestrictions", Text: "λk:num. " +
				"    godement_sheaf_restriction(C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "nextRead", Text: "λk:num. " +
				"λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(V), " +
				"        ⋃{ " +
				"            (λr:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. godement_module(R, C, X, P, a, F, res, k)(W).carrier, godement_restriction(R, C, X, P, a, F, res, k), fst(r(«singlePath»(q))), fst(snd(r(«singlePath»(q)))), snd(snd(r(«singlePath»(q))))))((λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λc:prod(num, num → prod(I, Z)). (fst(t(c)), fst(snd(t(c))), godement_class(R, C, X, P, a, F, res, k)(fst(t(c)), «subtree»(t, snd(c, 0)))))(t), q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        (λq:prod(I, Z). " +
				"            site_stalk(C, " +
				"                P(fst(q)), " +
				"                a(fst(q)), " +
				"                godement_module(R, C, X, P, a, F, res, k), " +
				"                godement_restriction(R, C, X, P, a, F, res, k)))(q).zero)"},
			{Name: "termComparisons", Text: "∀k:num. " +
				"    (∀U:A. " +
				"        U ∈ C.objects ⇒ " +
				"        module_isomorphism(R, " +
				"            «godementTerm»(k + 1, U), " +
				"            «termFamilies»(k, U), " +
				"            «nextRead»(k, U))) ∧ " +
				"    site_sheaf_map(R, " +
				"        C, " +
				"        «godementTerm»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «termFamilies»(k), " +
				"        «termFamilyRestrictions»(k), " +
				"        «nextRead»(k))"},
			{Name: "termCofaces", Text: "∀k j:num. " +
				"    j ≤ k + 1 ⇒ " +
				"    site_sheaf_map(R, " +
				"        C, " +
				"        «godementTerm»(k), " +
				"        «godementRestriction»(k), " +
				"        «godementTerm»(k + 1), " +
				"        «godementRestriction»(k + 1), " +
				"        «classCoface»(k, j))"},
			{Name: "termUnit", Text: "λk:num. " +
				"λV:A. " +
				"λlocalSection:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, " +
				"            P(fst(ξ)), " +
				"            a(fst(ξ)), " +
				"            λW:A. «godementTerm»(k)(W).carrier, " +
				"            «godementRestriction»(k))(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), «godementTerm»(k), «godementRestriction»(k)).zero)"},
			{Name: "zeroCofaceReads", Text: "∀k:num. " +
				"∀U:A. " +
				"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    U ∈ C.objects ∧ x ∈ «godementTerm»(k, U).carrier ⇒ " +
				"    «nextRead»(k, U, «classCoface»(k, 0, U, x)) = «termUnit»(k, U, x)"},
			{Name: "shiftCofaceFamily", Text: "λk:num. λj:num. λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk(C, " +
				"                P(fst(ξ)), " +
				"                a(fst(ξ)), " +
				"                «godementTerm»(k + 1), " +
				"                «godementRestriction»(k + 1)), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk_map(C, " +
				"                P(fst(ξ)), " +
				"                a(fst(ξ)), " +
				"                λW:A. «godementTerm»(k + 1)(W).carrier, " +
				"                «godementRestriction»(k + 1), " +
				"                «classCoface»(k, j)))"},
			{Name: "shiftCofacesRead", Text: "∀k j:num. " +
				"∀U:A. " +
				"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    j ≤ k + 1 ∧ U ∈ C.objects ∧ x ∈ «godementTerm»(k + 1, U).carrier ⇒ " +
				"    «nextRead»(k + 1, U, «classCoface»(k + 1, j + 1, U, x)) = " +
				"    «shiftCofaceFamily»(k, j, U, «nextRead»(k, U, x))"},
			{Name: "baseFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "baseFamilyRes", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "baseRead", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(U), " +
				"        ⋃{ " +
				"            (λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res, fst(τ(«singlePath»(q))), fst(snd(τ(«singlePath»(q)))), snd(snd(τ(«singlePath»(q))))))(τ, q):set( " +
				"                prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ γ}, " +
				"        (λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res))(q).zero)"},
			{Name: "baseUnit", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "baseShift", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk(C, P(fst(ξ)), a(fst(ξ)), «godementTerm»(0), «godementRestriction»(0)), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk_map(C, " +
				"                P(fst(ξ)), " +
				"                a(fst(ξ)), " +
				"                λW:A. «godementTerm»(0)(W).carrier, " +
				"                «godementRestriction»(0), " +
				"                «baseUnit»))"},
			{Name: "baseComparisons", Text: "(∀U:A. " +
				"    U ∈ C.objects ⇒ " +
				"    module_isomorphism(R, «godementTerm»(0, U), «baseFamilies»(U), «baseRead»(U))) ∧ " +
				"site_sheaf_map(R, " +
				"    C, " +
				"    «godementTerm»(0), " +
				"    «godementRestriction»(0), " +
				"    «baseFamilies», " +
				"    «baseFamilyRes», " +
				"    «baseRead») ∧ " +
				"site_sheaf_map(R, C, F, res, «godementTerm»(0), «godementRestriction»(0), «baseUnit»)"},
			{Name: "baseUnitGerms", Text: "λV:A. λlocalSection:D. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res).zero)"},
			{Name: "baseUnitReads", Text: "∀U:A. ∀x:D. " +
				"    U ∈ C.objects ∧ x ∈ F(U).carrier ⇒ «baseRead»(U, «baseUnit»(U, x)) = «baseUnitGerms»(U, x)"},
			{Name: "baseShiftReads", Text: "∀U:A. ∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    U ∈ C.objects ∧ x ∈ «godementTerm»(0, U).carrier ⇒ " +
				"    «nextRead»(0, U, «classCoface»(0, 1, U, x)) = «baseShift»(U, «baseRead»(U, x))"},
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
			"the coefficient presheaf")
		cofaces := At(godement_complex.GodementCofaces, R, C, J, X, P, a, F, res)
		terms := b.Have(
			"every term is a presheaf of modules",
			"«termsArePresheaves»",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"each term is a sheaf of modules",
					By(
						h[0],
						h[1],
						h[2],
						At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, k),
						site.ModuleSiteSheafDef.At(
							R,
							C,
							J,
							c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(k)"),
							c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(k)"))))
			}))
		maps := b.Have(
			"the cofaces in the given ranges are natural linear maps",
			"«termCofaces»",
			Derive(func(c *Argument) {
				k, j := c.FixAs[Nat]("k"), c.FixAs[Nat]("j")
				c.Show(
					"read the map assertion from the coface laws",
					By(h[0], h[1], h[2], c.Assume(), cofaces.At(k, j)))
			}))
		b.Show(
			"the comparisons express all cofaces through section germs and lower cofaces",
			SplitConjAll(
				Case(
					"the terms are module presheaves",
					By(terms)),
				Case(
					"successor terms identify naturally with germ families",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						actual := c.Simplified(GroupPremises(
							h[0],
							h[1],
							h[2],
							At(godement_terms.GodementSuccessorSheafIdentification, R, C, J, X, P, a, F, res, k)))
						parts := c.Conjuncts(
							actual,
							"the pointwise isomorphisms",
							"the natural comparison",
							"the representative formula")
						c.Show(
							"read the natural comparison and its component isomorphisms",
							By(parts[0], parts[1]))
					})),
				Case(
					"the cofaces are natural linear maps",
					By(maps)),
				Case(
					"the first coface reads the unit",
					Derive(func(c *Argument) {
						k, U, x := c.FixAs[Nat]("k"), c.FixAs[A]("U"), c.FixAs[treeClass]("x")
						in := c.Assume()
						law := c.Simplified(
							GroupPremises(
								h[0], h[1], h[2], At(godement_complex.GodementFirstCofaceMap, R, C, J, X, P, a, F, res, k)))
						parts := c.Conjuncts(
							law,
							"the natural map",
							"the tree formula",
							"the germ family comparison")
						c.Show(
							"read the germ family comparison at the given class",
							By(in, parts[2].At(U, x)))
					})),
				Case(
					"a positive-index coface reads the lower coface",
					Derive(func(c *Argument) {
						k, j, U, x := c.FixAs[Nat]("k"), c.FixAs[Nat]("j"), c.FixAs[A]("U"), c.FixAs[treeClass]("x")
						below := c.Conjuncts(
							c.Assume(),
							"the index is admissible",
							"the object",
							"the section")
						lower := c.Simplified(GroupPremises(h[0], h[1], h[2], below[0], cofaces.At(k, j)))
						c.Show(
							"the shifted comparison applies at this class",
							By(
								h[0],
								h[1],
								h[2],
								below[0],
								lower,
								below[1],
								below[2],
								At(godementShiftedCofaceComparison, R, C, J, X, P, a, F, res, k, j, U, x)))
					})),
				Case(
					"the degree zero component comparison is an isomorphism",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						c.Show(
							"apply the degree zero objectwise comparison",
							By(
								h[0],
								h[1],
								h[2],
								c.Assume(),
								site.CoverageDef.At(C, J),
								At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, F, res, U)))
					})),
				Case(
					"the degree zero comparison is natural",
					By(h[0], h[1], h[2], At(godement_terms.GodementZeroNaturalMaps, R, C, J, X, P, a, F, res))),
				Case(
					"the augmentation is natural",
					By(h[0], h[1], h[2], At(godement_terms.GodementZeroNaturalMaps, R, C, J, X, P, a, F, res))),
				Case(
					"the unit in degree zero reads the section germs",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[D]("x")
						c.Show(
							"apply the unit's leaf formula",
							By(
								h[0],
								h[1],
								h[2],
								c.Assume(),
								At(godement_terms.GodementUnitValues, R, C, J, X, P, a, F, res, U, x)))
					})),
				Case(
					"the last coface in degree zero reads the stalkwise unit",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[treeClass]("x")
						c.Show(
							"read the degree zero shifted comparison",
							By(
								h[0],
								h[1],
								h[2],
								c.Assume(),
								At(godementSecondCofaceComparison, R, C, J, X, P, a, F, res, U, x)))
					})),
			))
	}),
})}
