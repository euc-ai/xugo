// godement_level_sheaves.go — every term of the resolution is a sheaf of
// modules, the term of degree 0 among them, and the term of degree n + 1 is
// identified, naturally, with the sheaf of families of germs of the term of
// degree n (GodementLevelGermIsomorphisms).

package godement_terms

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementLevels — every term of the resolution is a sheaf of modules whose
// restriction pulls back trees and whose combination law reads combinations of
// trees.
var GodementLevels = godementLevelsThm{family.Add(registry.ProofEntry{
	Name: "GodementLevels",
	Key:  "prop_952b2a54911ccf5b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "«levelLaw»(n)",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»)"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "levelAt", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "restrictAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "classAt", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "treesAt", Text: "godement_trees(C,X,P,F)"},
			{Name: "lawRestrict", Text: "λk:num. ∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈«treesAt»(k,C.target(f)) ⇒ " +
				"    «restrictAt»(k,f,«classAt»(k,C.target(f),t))=«classAt»(k,C.source(f),godement_tree_pull( " +
				"            a,f,t))"},
			{Name: "lawCombine", Text: "λk:num. " +
				"∀V:A. " +
				"∀u v:B. " +
				"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u∈R.carrier ∧ " +
				"    v∈R.carrier ∧ " +
				"    σ∈«treesAt»(k,V) ∧ " +
				"    τ∈«treesAt»(k,V) ∧ " +
				"    ρ∈«treesAt»(k,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,k,V,u,σ,v,τ,ρ) ⇔ " +
				"        «classAt»(k,V,ρ)=«levelAt»(k,V).add(«levelAt»(k,V).smul(u,«classAt»(k,V,σ)),«levelAt»( " +
				"                k,V).smul(v,«classAt»(k,V,τ))))"},
			{Name: "levelLaw", Text: "λk:num. " +
				"    module_site_sheaf(R,C,J,«levelAt»(k),«restrictAt»(k)) ∧ «lawRestrict»(k) ∧ «lawCombine»(k)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C,X,P,a,«lowerModule»,«lowerRes»)"},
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
			"the original module presheaf")
		zeroSheaf := GodementZeroSheaf.At(R, C, J, X, P, a, F, res)
		zeroData := godementZeroLowerData.At(R, C, J, X, P, a, F, res)
		n := b.FixAs[Nat]("n")
		b.Induct(n)
		b.Base(
			"degree zero is the sheaf of families of leaf germs",
			By(h[0], h[1], h[2], zeroSheaf, zeroData))
		b.Step(
			"the next degree identifies with families of germs of the preceding degree",
			func(c *Argument, ih Fact) {
				n := c.TermAs[Nat]("n")
				low := c.Conjuncts(
					ih,
					"the lower sheaf",
					"the lower restriction formula",
					"the lower combination law")
				lower := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«levelAt»(n)")
				lowerRes := c.TermAs[Fun2[M, treeClass, treeClass]]("«restrictAt»(n)")
				presheaf := c.Have(
					"the lower degree is a module presheaf",
					"module_site_presheaf(R,C,«levelAt»(n),«restrictAt»(n))",
					By(low[0], site.ModuleSiteSheafDef.At(R, C, J, lower, lowerRes)))
				familySheaf := c.Have(
					"the families of germs of the lower degree are a sheaf",
					"module_site_sheaf(R,C,J,«subtreeGermModule»,«subtreeRestriction»)",
					By(
						h[0],
						h[1],
						presheaf,
						godement_germ_families.GodementFamiliesSheaf.At(R, C, J, X, P, a, lower, lowerRes)))
				identification := At(GodementSuccessorIdentification, R, C, J, X, P, a, F, res, n)
				iso := c.Have(
					"the successor term has a component isomorphism at every object",
					Statement{
						Binders: "∀V:A.",
						Hypotheses: []string{
							"V ∈ C.objects",
						},
						Conclusion: "module_isomorphism(R, «levelAt»(n + 1, V), «subtreeGermModule»(V), «readSubtrees»(V))",
					},
					Derive(func(d *Argument) {
						V := d.FixAs[A]("V")
						d.Show(
							"identify the classes by taking their subtree germs",
							By(h[0], h[1], presheaf, low[1], low[2], d.Assume(), identification.At(V)))
					}))
				naturality := At(godementSuccessorNaturality, R, C, J, X, P, a, F, res, n)
				compatible := c.Have(
					"the successor component isomorphisms commute with restrictions",
					Statement{
						Binders: "∀f:M. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"f ∈ C.morphisms",
							"γ ∈ «levelAt»(n + 1, C.target(f)).carrier",
						},
						Conclusion: "«restrictAt»(n + 1, f, γ) ∈ «levelAt»(n + 1, C.source(f)).carrier ∧ " +
							"«readSubtrees»(C.source(f), «restrictAt»(n + 1, f, γ)) = " +
							"«subtreeRestriction»(f, «readSubtrees»(C.target(f), γ))",
					},
					Derive(func(d *Argument) {
						f, gamma := d.FixAs[M]("f"), d.FixAs[treeClass]("γ")
						in := d.Assume()
						maps := d.Have(
							"the morphism pulls valid successor classes and their germs",
							Statement{
								Binders: "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"δ ∈ «levelAt»(n + 1, C.target(f)).carrier",
								},
								Conclusion: "«restrictAt»(n + 1, f, δ) ∈ «levelAt»(n + 1, C.source(f)).carrier ∧ " +
									"«readSubtrees»(C.source(f), «restrictAt»(n + 1, f, δ)) = " +
									"«subtreeRestriction»(f, «readSubtrees»(C.target(f), δ))",
							},
							By(h[0], h[1], presheaf, low[1], low[2], in, naturality.At(f)))
						d.Show(
							"taking subtree germs is natural on the given class",
							By(in, maps.At(gamma)))
					}))
				transport := site.ModuleSheafAlongIsomorphism.At(
					R,
					C,
					J,
					c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«levelAt»(n+1)"),
					c.TermAs[Fun2[M, treeClass, treeClass]]("«restrictAt»(n+1)"),
					c.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«subtreeGermModule»"),
					c.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«subtreeRestriction»"),
					c.TermAs[Fun2[A, treeClass, subtreeFamily]]("«readSubtrees»"))
				sheaf := c.Have(
					"the successor term is a module sheaf",
					"module_site_sheaf(R,C,J,«levelAt»(n+1),«restrictAt»(n+1))",
					By(h[0], familySheaf, iso, compatible, transport))
				restrict := c.Have(
					"the successor restriction still pulls the representative",
					"«lawRestrict»(n+1)",
					Derive(func(d *Argument) {
						f, t := d.FixAs[M]("f"), d.FixAs[germTree]("t")
						in := d.Assume()
						formula := d.Have(
							"the morphism restricts every represented class by pulling a tree",
							Statement{
								Binders: "∀s:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"s ∈ «treesAt»(n + 1, C.target(f))",
								},
								Conclusion: "«restrictAt»(n + 1, f, «classAt»(n + 1, C.target(f), s)) = " +
									"«classAt»(n + 1, C.source(f), godement_tree_pull(a, f, s))",
							},
							By(h[0], h[1], presheaf, low[1], low[2], in, naturality.At(f)))
						d.Show(
							"apply the representative formula to this tree",
							By(in, formula.At(t)))
					}))
				combine := c.Have(
					"the successor linear operations are still computed by representative combinations",
					"«lawCombine»(n+1)",
					Derive(func(d *Argument) {
						V := d.FixAs[A]("V")
						u, v := d.FixAs[B]("u"), d.FixAs[B]("v")
						sigma, tau, rho := d.FixAs[germTree]("σ"), d.FixAs[germTree]("τ"), d.FixAs[germTree]("ρ")
						in := d.Assume()
						formula := d.Have(
							"linear combinations of classes come from tree combinations over the object",
							Statement{
								Binders: "∀u v:B. ∀σ τ ρ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"u ∈ R.carrier",
									"v ∈ R.carrier",
									"σ ∈ «treesAt»(n + 1, V)",
									"τ ∈ «treesAt»(n + 1, V)",
									"ρ ∈ «treesAt»(n + 1, V)",
								},
								Conclusion: "godement_combination(C, X, P, a, F, res, n + 1, V, u, σ, v, τ, ρ) ⇔ " +
									"«classAt»(n + 1, V, ρ) = " +
									"«levelAt»(n + 1, V).add(«levelAt»(n + 1, V).smul(u, «classAt»(n + 1, V, σ)), " +
									"    «levelAt»(n + 1, V).smul(v, «classAt»(n + 1, V, τ)))",
							},
							By(h[0], h[1], presheaf, low[1], low[2], in, identification.At(V)))
						d.Show(
							"apply the combination law to the three trees",
							By(in, formula.At(u, v, sigma, tau, rho)))
					}))
				c.Show(
					"the successor degree satisfies all three laws",
					Simp(Fwd(nat_arith.Add1)),
					By(sheaf, restrict, combine))
			})
	}),
})}

// GodementZeroSheaf — the term of degree 0 of the resolution is a sheaf of
// modules.
var GodementZeroSheaf = godementZeroSheafThm{family.Add(registry.ProofEntry{
	Name: "GodementZeroSheaf",
	Key:  "prop_9c313d53f47ef445",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "module_site_sheaf(R,C,J,«zeroLevel»,«zeroRestriction»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "zeroLevel", Text: "godement_module(R,C,X,P,a,F,res,0)"},
			{Name: "zeroRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,0)"},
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
			"the original presheaf of modules")
		germs := b.Have(
			"families of germs are a sheaf",
			"module_site_sheaf(R,C,J,«germFamilies»,«germRestriction»)",
			By(h[0], h[1], h[2], godement_germ_families.GodementFamiliesSheaf.At(R, C, J, X, P, a, F, res)))
		cat := b.Have(
			"the coverage has an underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ident := At(GodementZeroIdentification, R, C, J, X, P, a, F, res)
		iso := b.Have(
			"taking germs of leaves identifies sections over every object",
			"∀U:A. U∈C.objects ⇒ module_isomorphism(R,«zeroLevel»(U),«germFamilies»(U),«readLeaves»(U))",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"apply the degree-zero identification",
					By(cat, h[1], h[2], c.Assume(), ident.At(U)))
			}))
		pull := At(godementZeroNaturality, R, C, J, X, P, a, F, res)
		pullback := b.Have(
			"degree-zero restriction preserves the carrier and commutes with the identification",
			Statement{
				Binders: "∀f:M. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"γ ∈ «zeroLevel»(C.target(f)).carrier",
				},
				Conclusion: "«zeroRestriction»(f, γ) ∈ «zeroLevel»(C.source(f)).carrier ∧ " +
					"«readLeaves»(C.source(f), «zeroRestriction»(f, γ)) = " +
					"«germRestriction»(f, «readLeaves»(C.target(f), γ))",
			},
			Derive(func(c *Argument) {
				f, gamma := c.FixAs[M]("f"), c.FixAs[treeClass]("γ")
				c.Show(
					"read sections and germs under pullback",
					By(h[0], h[1], h[2], c.Assume(), pull.At(f, gamma)))
			}))
		transport := site.ModuleSheafAlongIsomorphism.At(
			R,
			C,
			J,
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«zeroLevel»"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«zeroRestriction»"),
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»"),
			b.TermAs[Fun2[A, treeClass, germFamily]]("«readLeaves»"))
		b.Show(
			"the natural pointwise isomorphisms carry the sheaf property",
			By(h[0], germs, iso, pullback, transport))
	}),
})}

// GodementSuccessorSheafIdentification — the term of degree n + 1 is
// identified, naturally, with the sheaf of families of germs of the term of
// degree n, the class of a tree reading the germs of its subtrees.
var GodementSuccessorSheafIdentification = godementSuccessorSheafIdentificationThm{family.Add(registry.ProofEntry{
	Name: "GodementSuccessorSheafIdentification",
	Key:  "prop_2947105c4ffe107e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "(∀U:A. " +
			"    U∈C.objects ⇒ " +
			"    module_isomorphism(R,«levelAt»(n+1,U),«subtreeGermModule»(U),«readSubtrees»(U))) ∧ " +
			"site_sheaf_map( " +
			"    R,C,«levelAt»(n+1),«restrictAt»(n+1),«subtreeGermModule»,«subtreeRestriction»,«readSubtrees») ∧ " +
			"(∀U:A. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ t∈«treesAt»(n+1,U) ⇒ " +
			"    «classAt»(n+1,U,t)∈«levelAt»(n+1,U).carrier ∧ " +
			"    «readSubtrees»(U,«classAt»(n+1,U,t))=«subtreeGerms»(U,t))",
		Abbrev: Abbrev{
			{Name: "lowerModule", Text: "godement_module(R,C,X,P,a,F,res,n)"},
			{Name: "lowerRes", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«lowerModule»,«lowerRes»)"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «lowerModule»(W).carrier,«lowerRes»,fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf(C,X,P,a,«lowerModule»,«lowerRes»)"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "levelAt", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "restrictAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "classAt", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "treesAt", Text: "godement_trees(C,X,P,F)"},
			{Name: "lawRestrict", Text: "λk:num. ∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈«treesAt»(k,C.target(f)) ⇒ " +
				"    «restrictAt»(k,f,«classAt»(k,C.target(f),t))=«classAt»(k,C.source(f),godement_tree_pull( " +
				"            a,f,t))"},
			{Name: "lawCombine", Text: "λk:num. " +
				"∀V:A. " +
				"∀u v:B. " +
				"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u∈R.carrier ∧ " +
				"    v∈R.carrier ∧ " +
				"    σ∈«treesAt»(k,V) ∧ " +
				"    τ∈«treesAt»(k,V) ∧ " +
				"    ρ∈«treesAt»(k,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,k,V,u,σ,v,τ,ρ) ⇔ " +
				"        «classAt»(k,V,ρ)=«levelAt»(k,V).add(«levelAt»(k,V).smul(u,«classAt»(k,V,σ)),«levelAt»( " +
				"                k,V).smul(v,«classAt»(k,V,τ))))"},
			{Name: "levelLaw", Text: "λk:num. " +
				"    module_site_sheaf(R,C,J,«levelAt»(k),«restrictAt»(k)) ∧ «lawRestrict»(k) ∧ «lawCombine»(k)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction(C,X,P,a,«lowerModule»,«lowerRes»)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf")
		law := b.Have(
			"the lower degree has its sheaf and representative laws",
			"«levelLaw»(n)",
			By(h[0], h[1], h[2], GodementLevels.At(R, C, J, X, P, a, F, res, n)))
		lower := b.Conjuncts(
			law,
			"the lower sheaf",
			"its restriction law",
			"its combination law")
		presheaf := b.Have(
			"the lower degree is a module presheaf",
			"module_site_presheaf(R,C,«levelAt»(n),«restrictAt»(n))",
			By(
				lower[0],
				site.ModuleSiteSheafDef.At(R, C, J, b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«levelAt»(n)"),
					b.TermAs[Fun2[M, treeClass, treeClass]]("«restrictAt»(n)"))))
		exact := At(GodementSuccessorIdentification, R, C, J, X, P, a, F, res, n)
		iso := b.Have(
			"at each object the comparison is an isomorphism",
			Statement{
				Binders: "∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "module_isomorphism(R, «levelAt»(n + 1, U), «subtreeGermModule»(U), «readSubtrees»(U))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"apply the successor identification over this object",
					By(h[0], h[1], presheaf, lower[1], lower[2], c.Assume(), exact.At(U)))
			}))
		reads := b.Have(
			"the comparison sends a represented class to its family's subtree germs",
			Statement{
				Binders: "∀U:A. ∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"t ∈ «treesAt»(n + 1, U)",
				},
				Conclusion: "«classAt»(n + 1, U, t) ∈ «levelAt»(n + 1, U).carrier ∧ " +
					"«readSubtrees»(U, «classAt»(n + 1, U, t)) = «subtreeGerms»(U, t)",
			},
			Derive(func(c *Argument) {
				U, t := c.FixAs[A]("U"), c.FixAs[germTree]("t")
				in := c.Assume()
				all := c.Have(
					"each represented class over this object is read at its subtree germs",
					Statement{
						Binders: "∀w:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"w ∈ «treesAt»(n + 1, U)",
						},
						Conclusion: "«classAt»(n + 1, U, w) ∈ «levelAt»(n + 1, U).carrier ∧ " +
							"«readSubtrees»(U, «classAt»(n + 1, U, w)) = «subtreeGerms»(U, w)",
					},
					By(h[0], h[1], presheaf, lower[1], lower[2], in, exact.At(U)))
				c.Show(
					"read the chosen representative",
					By(in, all.At(t)))
			}))
		compatibility := At(godementSuccessorNaturality, R, C, J, X, P, a, F, res, n)
		b.Show(
			"the objectwise comparison and all its representative readings",
			SplitConjAll(
				Case(
					"the comparison is an isomorphism over each object",
					By(iso)),
				Case(
					"the comparison is a map of presheaves",
					Simp(Fwd(site.SiteSheafMapDef)),
					SplitConj(
						Case(
							"each component is linear",
							Derive(func(c *Argument) {
								U := c.FixAs[A]("U")
								c.Show(
									"linearity follows from the component isomorphism",
									By(
										c.Assume(),
										iso.At(U),
										module_homomorphism.ModuleIsomorphismDef.At(
											R,
											c.TermAs[ModuleOps[B, treeClass]]("«levelAt»(n+1,U)"),
											c.TermAs[ModuleOps[B, subtreeFamily]]("«subtreeGermModule»(U)"),
											c.TermAs[Fun[treeClass, subtreeFamily]]("«readSubtrees»(U)"))))
							})),
						Case(
							"the components commute with restrictions",
							Derive(func(c *Argument) {
								f, gamma := c.FixAs[M]("f"), c.FixAs[treeClass]("γ")
								in := c.Assume()
								all := c.Have(
									"subtree germs commute with this restriction",
									Statement{
										Binders: "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
										Hypotheses: []string{
											"δ ∈ «levelAt»(n + 1, C.target(f)).carrier",
										},
										Conclusion: "«readSubtrees»(C.source(f), «restrictAt»(n + 1, f, δ)) = " +
											"«subtreeRestriction»(f, «readSubtrees»(C.target(f), δ))",
									},
									By(h[0], h[1], presheaf, lower[1], lower[2], in, compatibility.At(f)))
								c.Show(
									"apply restriction compatibility to the given class",
									By(in, all.At(gamma)))
							})),
					)),
				Case(
					"each tree class is read at the family of its subtree germs",
					By(reads)),
			))
	}),
})}

// GodementLevelGermIsomorphisms — the term of degree 0 of the Godement
// resolution is isomorphic, by a map of sheaves of modules, to the sheaf of
// families of germs of the presheaf, and the term of degree n + 1 to the sheaf
// of families of germs of the term of degree n.
var GodementLevelGermIsomorphisms = godementLevelGermIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "GodementLevelGermIsomorphisms", Key: "prop_94d56f165c089b86",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "(∃φ:(A→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))→( " +
			"            prod(I,Z)→set(prod(A,prod(Z,D))))). " +
			"    site_sheaf_map(R,C,«sourceLevel»(0),«sourceLevelRes»(0),«sourceFamilies»,«familiesRes»,φ) ∧ " +
			"    (∀U:A. U∈C.objects ⇒ module_isomorphism(R,«sourceLevel»(0,U),«sourceFamilies»(U),φ(U)))) ∧ " +
			"(∃φ:(A→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))→( " +
			"            prod(I,Z)→set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))))). " +
			"    site_sheaf_map( " +
			"        R,C,«sourceLevel»(n+1),«sourceLevelRes»(n+1),«sourcePreviousFamilies»,«lowerFamiliesRes»,φ) ∧ " +
			"    (∀U:A. " +
			"        U∈C.objects ⇒ " +
			"        module_isomorphism(R,«sourceLevel»(n+1,U),«sourcePreviousFamilies»(U),φ(U))))",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "sourceRestrictions", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "sourceGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "sourceFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "sourceLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "sourceLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceLeafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceGermFactors»( " +
				"            q).zero)"},
			{Name: "sourceRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "sourceRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "sourceTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "sourceSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,F,res,n,«sourceRootObject»(τ,q),«sourceTreeBelow»(τ,q))"},
			{Name: "sourceRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«sourceTerms»,«sourceRestrictions»)"},
			{Name: "sourceSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «sourceTerms»(W).carrier,«sourceRestrictions»,«sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«sourceSubtreeClass»(τ,q))"},
			{Name: "sourceSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceSubtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "sourcePreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«sourceTerms»,«sourceRestrictions»)"},
			{Name: "sourceLevel", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "sourceLevelRes", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "familiesRes", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "lowerFamiliesRes", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«sourceLevel»(n),«sourceLevelRes»(n))"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf")
		zero := b.Conjuncts(
			GroupPremises(h[0], h[1], h[2], GodementDegreeZeroGerms.At(R, C, J, X, P, a, F, res)),
			"degree-zero isomorphism",
			"degree-zero restriction")
		successor := b.Conjuncts(
			GroupPremises(h[0], h[1], h[2], GodementSuccessorGerms.At(R, C, J, X, P, a, F, res, n)),
			"successor isomorphism",
			"successor restriction")
		b.Show(
			"both identifications are natural and sectionwise isomorphisms",
			SplitConj(
				Case(
					"degree zero is the sheaf of leaf germs",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[Fun2[A, treeClass, germFamily]]("«sourceLeafCoordinates»"))
						isos := c.Have(
							"the leaf read maps are pointwise isomorphisms",
							Statement{
								Binders: "∀U:A.",
								Hypotheses: []string{
									"U ∈ C.objects",
								},
								Conclusion: "module_isomorphism(R, " +
									"    «sourceLevel»(0, U), " +
									"    «sourceFamilies»(U), " +
									"    «sourceLeafCoordinates»(U))",
							},
							By(zero[0]))
						c.Show(
							"the leaf read maps are natural",
							Simp(Fwd(site.SiteSheafMapDef)),
							By(isos, zero[1], module_homomorphism.ModuleIsomorphismDef))
					})),
				Case(
					"the successor term is the sheaf of subtree germs",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[Fun2[A, treeClass, sourceSubtreeFamily]]("«sourceSubtreeCoordinates»"))
						isos := c.Have(
							"the subtree read maps are pointwise isomorphisms",
							Statement{
								Binders: "∀U:A.",
								Hypotheses: []string{
									"U ∈ C.objects",
								},
								Conclusion: "module_isomorphism(R, " +
									"    «sourceLevel»(n + 1, U), " +
									"    «sourcePreviousFamilies»(U), " +
									"    «sourceSubtreeCoordinates»(U))",
							},
							By(successor[0]))
						c.Show(
							"the subtree read maps are natural",
							Simp(Fwd(site.SiteSheafMapDef)),
							By(isos, successor[1], module_homomorphism.ModuleIsomorphismDef))
					})),
			))
	}),
})}
