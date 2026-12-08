package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// godementShiftedCofaceComparison — a coface j + 1 out of degree n + 1, read
// through the germ comparison of the next degree, is the map of germ families
// induced by the coface j out of degree n.
var godementShiftedCofaceComparison = godementShiftedCofaceComparisonThm{family.Add(registry.ProofEntry{
	Name: "godementShiftedCofaceComparison",
	Key:  "prop_24a44dc569938c2d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n j:num. " +
			"∀U:A. " +
			"∀x:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"j ≤ n + 1",
			"site_sheaf_map(R, " +
				"    C, " +
				"    «godementTerm»(n), " +
				"    «godementRestriction»(n), " +
				"    «godementTerm»(n + 1), " +
				"    «godementRestriction»(n + 1), " +
				"    «classCoface»(n, j))",
			"«cofaceRepLaw»(n, j)",
			"U ∈ C.objects",
			"x ∈ «godementTerm»(n + 1, U).carrier",
		},
		Conclusion: "«readAfterShift»(U, «classCoface»(n + 1, j + 1, U, x)) = «throughFamilies»(U, x)",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R, C, X, P, a, F, res, n)"},
			{Name: "lowerRes", Text: "godement_restriction(R, C, X, P, a, F, res, n)"},
			{Name: "lowerStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «lowerModule», «lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num, num → prod(I, Z)) → " +
				"        prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. «lowerModule»(W).carrier, " +
				"        «lowerRes», " +
				"        fst(r(«singlePath»(q))), " +
				"        fst(snd(r(«singlePath»(q)))), " +
				"        snd(snd(r(«singlePath»(q)))))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C, X, P, a, «lowerModule», «lowerRes»)"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, V), " +
				"        ⋃{«classLeafGerm»(«flatten»(t), q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        «lowerStalk»(q).zero)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «lowerModule», " +
				"    «lowerRes»)"},
			{Name: "pointStalk", Text: "λk:num. λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "stalkCoface", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. «godementTerm»(n + 1, W).carrier, " +
				"        «godementRestriction»(n + 1), " +
				"        «classCoface»(n, j))"},
			{Name: "mapFamily", Text: "λV:A. " +
				"    indexed_module_map(godement_lifts(X, P, V), «pointStalk»(n + 1), «stalkCoface»)"},
			{Name: "rootGerm", Text: "λk:num. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. «godementTerm»(k, W).carrier, " +
				"        «godementRestriction»(k), " +
				"        fst(t(«singlePath»(q))), " +
				"        fst(snd(t(«singlePath»(q)))), " +
				"        «godementClass»(k, fst(t(«singlePath»(q))), «subtree»(t, q)))"},
			{Name: "rootFamily", Text: "λk:num. " +
				"λV:A. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, V), «rootGerm»(k, t, q), «pointStalk»(k, q).zero)"},
			{Name: "cofaceRepLaw", Text: "λk:num. " +
				"λi:num. " +
				"∀V:A. " +
				"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    V ∈ C.objects ∧ t ∈ «godementTrees»(k, V) ⇒ " +
				"    «classCoface»(k, i, V, «godementClass»(k, V, t)) = " +
				"    «godementClass»(k + 1, V, godement_coface(V, i, t))"},
			{Name: "nextFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «godementTerm»(n + 1), " +
				"    «godementRestriction»(n + 1))"},
			{Name: "nextFamilyRes", Text: "godement_sheaf_restriction(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «godementTerm»(n + 1), " +
				"    «godementRestriction»(n + 1))"},
			{Name: "readAfterShift", Text: "λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P)(V), " +
				"        ⋃{ " +
				"            (λr:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))). λq:prod(I, Z). site_germ(C, P(fst(q)), a(fst(q)), λW:A. godement_module(R, C, X, P, a, F, res, n + 1)(W).carrier, godement_restriction(R, C, X, P, a, F, res, n + 1), fst(r(«singlePath»(q))), fst(snd(r(«singlePath»(q)))), snd(snd(r(«singlePath»(q))))))((λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). λc:prod(num, num → prod(I, Z)). (fst(t(c)), fst(snd(t(c))), godement_class(R, C, X, P, a, F, res, n + 1)(fst(t(c)), «subtree»(t, snd(c, 0)))))(t), q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        (λq:prod(I, Z). " +
				"            site_stalk(C, " +
				"                P(fst(q)), " +
				"                a(fst(q)), " +
				"                godement_module(R, C, X, P, a, F, res, n + 1), " +
				"                godement_restriction(R, C, X, P, a, F, res, n + 1)))(q).zero)"},
			{Name: "throughFamilies", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    «mapFamily»(U, «readSubtrees»(U, γ))"},
			{Name: "flatRoot", Text: "λk:num. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λc:prod(num, num → prod(I, Z)). " +
				"    (fst(t(c)), " +
				"        fst(snd(t(c))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F, " +
				"            res, " +
				"            k, " +
				"            fst(t(c)), " +
				"            λd:prod(num, num → prod(I, Z)). t(«prependLift»(snd(c, 0), d))))"},
			{Name: "flatGerms", Text: "λk:num. " +
				"λU:A. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        site_germ(C, " +
				"            P(fst(q)), " +
				"            a(fst(q)), " +
				"            λW:A. godement_module(R, C, X, P, a, F, res, k, W).carrier, " +
				"            godement_restriction(R, C, X, P, a, F, res, k), " +
				"            fst(«flatRoot»(k, t, «singlePath»(q))), " +
				"            fst(snd(«flatRoot»(k, t, «singlePath»(q)))), " +
				"            snd(snd(«flatRoot»(k, t, «singlePath»(q))))), " +
				"        site_stalk(C, " +
				"            P(fst(q)), " +
				"            a(fst(q)), " +
				"            godement_module(R, C, X, P, a, F, res, k), " +
				"            godement_restriction(R, C, X, P, a, F, res, k)).zero)"},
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
		n, j *Expr[Nat],
		U *Expr[A],
		x *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the given module presheaf",
			"the range of the lower coface",
			"the lower coface is a presheaf map",
			"the lower representative formula",
			"the object",
			"the class")
		cat := b.Have(
			"the site has its underlying category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		S, T :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, t :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		L, L1 :=
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«subtreeGermModule»"),
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«nextFamilies»")
		r, r1 :=
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«subtreeRestriction»"),
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«nextFamilyRes»")
		read := b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«readSubtrees»")
		mapFamily := b.TermAs[Fun2[A, subtreeFamily, subtreeFamily]]("«mapFamily»")
		lowerFace := b.TermAs[Fun2[A, treeClass, treeClass]]("«classCoface»(n,j)")
		next, shift := b.TermAs[Nat]("n+1"), b.TermAs[Nat]("j+1")
		presheaves := b.Have(
			"the two lower degrees are presheaves of modules",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				h[0],
				h[1],
				h[2],
				godement_terms.GodementLevels.At(R, C, J, X, P, a, F, res, n),
				godement_terms.GodementLevels.At(R, C, J, X, P, a, F, res, next),
				site.ModuleSiteSheafDef.At(R, C, J, S, s),
				site.ModuleSiteSheafDef.At(R, C, J, T, t)))
		comp := godement_terms.GodementSuccessorSheafIdentification.At(R, C, J, X, P, a, F, res, n)
		readMap := b.Have(
			"taking subtree germs is a map of presheaves",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«subtreeGermModule»,«subtreeRestriction»,«readSubtrees»)",
			By(h[0], h[1], h[2], comp))
		familyMap := b.Have(
			"the lower coface induces a map between germ family presheaves",
			"site_sheaf_map( "+
				"    R,C,«subtreeGermModule»,«subtreeRestriction»,«nextFamilies»,«nextFamilyRes»,«mapFamily»)",
			By(
				h[0],
				h[1],
				presheaves,
				h[4],
				godement_germ_families.GodementFamiliesMap.At(R, C, J, X, P, a, S, s, T, t, lowerFace)))
		combined := b.Have(
			"read the subtree germs and apply the lower coface to them",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«nextFamilies»,«nextFamilyRes»,«throughFamilies»)",
			By(cat, readMap, familyMap, site.SiteSheafMapCompose.At(R, C, T, t, L, r, L1, r1, read, mapFamily)))
		comparison := b.Conjuncts(
			b.Simplified(
				GroupPremises(h[0], h[1], h[2], comp),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(carrier.SingleEntry)),
			"the successor comparison is an isomorphism",
			"the comparison is natural",
			"the comparison reads representatives")
		value := b.Have(
			"on representatives the shifted insertion is the image of the lower coface on each stalk",
			Statement{
				Binders: "∀W:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"τ ∈ «godementTrees»(n + 1, W)",
				},
				Conclusion: "«rootFamily»(n + 1, W, godement_coface(W, j + 1, τ)) = " +
					"«throughFamilies»(W, «godementClass»(n + 1, W, τ))",
			},
			Derive(func(c *Argument) {
				W, tau := c.FixAs[A]("W"), c.FixAs[germTree]("τ")
				in := c.Assume()
				reading := c.Simplified(GroupPremises(in, comparison[2].At(W, tau)))
				reads := c.Conjuncts(
					reading,
					"the represented class is a section",
					"its family is the one read from the tree")[1]
				c.Show(
					"replace the input class by its germ family and shift the coface insertion",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					By(
						in,
						h[1],
						presheaves,
						h[4],
						h[5],
						reads,
						godement_complex.GodementShiftCofaceGerms.At(R, C, J, X, P, a, F, res, n, j, W, tau)))
			}))
		bound := b.Have(
			"the shifted coface index is in range",
			"j+1≤n+1+1",
			ByArith(h[3]))
		goal := godement_complex.GodementCofaceViaGerms.At(
			R,
			C,
			J,
			X,
			P,
			a,
			F,
			res,
			next,
			shift,
			b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«throughFamilies»"))
		flat := b.Have(
			"the same formula expressed through the flattened tree",
			Statement{
				Binders: "∀W:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"τ ∈ «godementTrees»(n + 1, W)",
				},
				Conclusion: "«flatGerms»(n + 1, W, godement_coface(W, j + 1, τ)) = " +
					"«throughFamilies»(W, «godementClass»(n + 1, W, τ))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				tau := c.FixAs[germTree]("τ")
				in := c.Assume()
				form := c.Have(
					"the flattened first lift reads the neighbourhood, lift and subtree",
					"«flatGerms»(n+1,W,godement_coface(W,j+1,τ))=«rootFamily»(n+1,W,godement_coface(W,j+1,τ))",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					Basic())
				c.Show(
					"read the shifted insertion through the germ family map",
					Simp(Fwd(form)),
					By(in, value.At(W, tau)))
			}))
		laws := b.Conjuncts(
			b.Simplified(GroupPremises(h[0], h[1], h[2], bound, combined, flat, goal)),
			"the shifted coface is a presheaf map",
			"the class is given by the chosen coface tree",
			"the map through the germ families")
		induced := b.Have(
			"the shifted coface is induced by the lower map on germ families at every class",
			Statement{
				Binders: "∀V:A. ∀y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"y ∈ «godementTerm»(n + 1, V).carrier",
				},
				Conclusion: "«readAfterShift»(V, «classCoface»(n + 1, j + 1, V, y)) = «throughFamilies»(V, y)",
			},
			By(laws[2]))
		b.Show(
			"read the comparison at the given class",
			By(h[6], h[7], induced.At(U, x)))
	}),
})}
