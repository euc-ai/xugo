package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// godementIsomorphicGermFamiliesCechAcyclic — a presheaf of modules G isomorphic, by a map of
// presheaves φ, to the germ families of a presheaf F is Čech-acyclic: the
// germ families are (GodementCechAcyclic), and Čech exactness on a cover is
// carried back along the isomorphism (cech_complex.CechExactTransport).
var godementIsomorphicGermFamiliesCechAcyclic = godementIsomorphicGermFamiliesCechAcyclicThm{family.Add(registry.ProofEntry{
	Name: "godementIsomorphicGermFamiliesCechAcyclic", Key: "prop_b0335976389b48e3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀φ:(A → E → prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, rest)",
			"site_sheaf_map(R, C, G, rest, «fam», «famRes», φ)",
			"∀W:A. W ∈ C.objects ⇒ module_isomorphism(R, G(W), «fam»(W), φ(W))",
		},
		Conclusion: "cech_acyclic(R, C, J, G, rest)",
		Abbrev: Abbrev{
			{Name: "fam", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "famRes", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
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
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		φ *Arrow2[A, E, germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"each index is a point",
			"the original presheaf",
			"G is a presheaf",
			"the comparison is natural",
			"the comparison is an isomorphism")
		cover := b.Have(
			"the site has coverage",
			"coverage(C, J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		coverage := b.Conjuncts(
			b.Unfolded(cover, site.CoverageDef),
			"the category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		Fam := b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«fam»")
		famRes := b.TermAs[Fun2[M, germFamily, germFamily]]("«famRes»")
		famPre := b.Have(
			"the germ families are a module presheaf",
			"module_site_presheaf(R, C, «fam», «famRes»)",
			By(
				cover,
				h[1],
				h[2],
				At(GodementAcyclic, R, C, J, X, P, a, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, Fam, famRes)))
		iso := b.Have(
			"the comparison is a natural isomorphism onto the germ families",
			"site_sheaf_isomorphism(R, C, G, rest, «fam», «famRes», φ)",
			By(h[4], h[5], site.SiteSheafIsomorphismDef.At(R, C, G, rest, Fam, famRes, φ)))
		cechAcyclic := b.Unfolded(
			b.Have(
				"germ families are Čech acyclic",
				"cech_acyclic(R, C, J, «fam», «famRes»)",
				By(h[0], h[1], h[2], At(godement_germ_families.GodementCechAcyclic, R, C, J, X, P, a, F, res))),
			godement_germ_families.CechAcyclicDef)
		b.Show(
			"Čech exactness transports from the germ families",
			Simp(Fwd(godement_germ_families.CechAcyclicDef)),
			Derive(func(d *Argument) {
				U, S, n := d.FixAs[A]("U"), d.FixAs[Set[M]]("S"), d.FixAs[Nat]("n")
				given := d.Conjuncts(
					d.Assume(),
					"the covered object",
					"the cover",
					"a positive degree")
				arrows := d.Have(
					"the cover consists of morphisms",
					"S ⊆ C.morphisms",
					BySets(given[0], given[1], coverage[1]))
				exact := d.Have(
					"the Čech complex of the germ families on S is exact in degree n",
					"cocycles(site_cech_complex(R, C, «fam», «famRes», S), n) = "+
						"coboundaries(site_cech_complex(R, C, «fam», «famRes», S), n)",
					By(given[0], given[1], given[2], cechAcyclic.At(U, S, n)))
				d.Show(
					"carry the exactness back along the isomorphism",
					By(
						h[3],
						famPre,
						iso,
						arrows,
						exact,
						At(cech_complex.CechExactTransport, R, C, G, rest, Fam, famRes, φ, S, n)))
			}))
	}),
})}

// GodementTermsCechAcyclic — every term of the Godement resolution of a
// presheaf of modules is Čech-acyclic: degree zero is isomorphic to the leaf
// germ families of the presheaf, and degree q + 1 to the subtree germ
// families of the term of degree q (GodementLevelGermIsomorphisms), and a
// presheaf isomorphic to germ families is Čech-acyclic
// (godementIsomorphicGermFamiliesCechAcyclic). GodementTermsAcyclic is its sheaf-acyclic twin.
var GodementTermsCechAcyclic = godementTermsCechAcyclicThm{family.Add(registry.ProofEntry{
	Name: "GodementTermsCechAcyclic", Key: "prop_fb1cd1f8685e6264",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀k:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "cech_acyclic(R, C, J, «godementTerm»(k), «godementRestriction»(k))",
		Abbrev: Abbrev{
			{Name: "leaves", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "leafRes", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "subtrees", Text: "λk:num. " +
				"    godement_sheaf(C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
			{Name: "subtreeRes", Text: "λk:num. " +
				"    godement_sheaf_restriction(C, X, P, a, «godementTerm»(k), «godementRestriction»(k))"},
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
		k *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"each index is a point",
			"the original module presheaf")
		cover := b.Have(
			"the site has coverage",
			"coverage(C, J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		presheaves := b.Have(
			"every Godement term is a module presheaf",
			"∀j:num. module_site_presheaf(R, C, «godementTerm»(j), «godementRestriction»(j))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				level := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(j)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(j)")
				c.Show(
					"the term of this degree is a sheaf of modules",
					By(
						cover,
						h[1],
						h[2],
						At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, j),
						site.ModuleSiteSheafDef.At(R, C, J, level, r)))
			}))
		b.Cases(b.Term("k = 0"))
		b.When(
			"degree zero is naturally a sheaf of leaf germs",
			func(c *Argument, zero Fact) {
				degree := c.TermAs[Nat]("0")
				f := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
				φ, iso := c.ObtainAs[Fun2[A, treeClass, germFamily]](
					"choose the leaf-germ isomorphism",
					"∃φ:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        prod(I, Z) → "+
						"        set(prod(A, prod(Z, D)))). "+
						"    site_sheaf_map(R, C, «godementTerm»(0), «godementRestriction»(0), «leaves», «leafRes», φ) ∧ "+
						"    (∀V:A. V ∈ C.objects ⇒ module_isomorphism(R, «godementTerm»(0, V), «leaves»(V), φ(V)))",
					By(
						cover,
						h[1],
						h[2],
						At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, a, F, res, degree)))
				c.Show(
					"the term is Čech-acyclic through the leaf-germ isomorphism",
					Simp(Fwd(zero)),
					By(
						h[0],
						h[1],
						h[2],
						presheaves.At(degree),
						iso,
						At(godementIsomorphicGermFamiliesCechAcyclic, R, C, J, X, P, a, F, res, f, r, φ)))
			})
		b.Otherwise(
			"a higher term is naturally a sheaf of subtree germs",
			func(c *Argument, notZero Fact) {
				q, equal := c.ObtainAs[Nat](
					"write the degree as a successor",
					"∃q:num. k = q + 1",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Nat]("k - 1"))
						d.Show(
							"subtracting one gives the predecessor",
							ByArith(notZero))
					}))
				next := c.TermAs[Nat]("q + 1")
				prev := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(q)")
				prevRes := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(q)")
				f := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(q + 1)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(q + 1)")
				φ, iso := c.ObtainAs[Fun2[A, treeClass, sourceSubtreeFamily]](
					"choose the subtree-germ isomorphism",
					"∃φ:(A → "+
						"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → "+
						"        prod(I, Z) → "+
						"        set(prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))))). "+
						"    site_sheaf_map(R, "+
						"        C, "+
						"        «godementTerm»(q + 1), "+
						"        «godementRestriction»(q + 1), "+
						"        «subtrees»(q), "+
						"        «subtreeRes»(q), "+
						"        φ) ∧ "+
						"    (∀V:A. "+
						"        V ∈ C.objects ⇒ module_isomorphism(R, «godementTerm»(q + 1, V), «subtrees»(q, V), φ(V)))",
					By(
						cover,
						h[1],
						h[2],
						At(godement_terms.GodementLevelGermIsomorphisms, R, C, J, X, P, a, F, res, q)))
				c.Show(
					"the term is Čech-acyclic through the subtree-germ isomorphism",
					Simp(Fwd(equal)),
					By(
						h[0],
						h[1],
						presheaves.At(q),
						presheaves.At(next),
						iso,
						At(godementIsomorphicGermFamiliesCechAcyclic, R, C, J, X, P, a, prev, prevRes, f, r, φ)))
			})
	}),
})}
