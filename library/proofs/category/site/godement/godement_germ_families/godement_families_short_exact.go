// godement_families_short_exact.go — a short exact sequence of presheaves
// of modules gives an objectwise short exact sequence of their families of
// germs, the products of the stalks.

package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesShortExact gives an objectwise short exact sequence from the products of stalks.
var GodementFamiliesShortExact = godementFamiliesShortExactThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesShortExact",
	Key:  "prop_79d52fb265ac400b",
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
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
		},
		Conclusion: "short_exact_modules(R, " +
			"    «firstFamilies», " +
			"    «middleFamilies», " +
			"    «lastFamilies», " +
			"    «familyInclusion», " +
			"    «familyProjection»)",
		Abbrev: Abbrev{
			{Name: "firstStalks", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F', res')"},
			{Name: "middleStalks", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "lastStalks", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F'', res'')"},
			{Name: "stalkInclusion", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res, i)"},
			{Name: "stalkProjection", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λW:A. F''(W).carrier, res'', p)"},
			{Name: "firstFamilies", Text: "godement_sheaf(C, X, P, a, F', res', U)"},
			{Name: "middleFamilies", Text: "godement_sheaf(C, X, P, a, F, res, U)"},
			{Name: "lastFamilies", Text: "godement_sheaf(C, X, P, a, F'', res'', U)"},
			{Name: "familyInclusion", Text: "indexed_module_map(godement_lifts(X, P, U), " +
				"    «middleStalks», " +
				"    «stalkInclusion»)"},
			{Name: "familyProjection", Text: "indexed_module_map(godement_lifts(X, P, U), " +
				"    «lastStalks», " +
				"    «stalkProjection»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		L *Arrow[A, ModuleOps[B, D]],
		lr *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		N *Arrow[A, ModuleOps[B, H]],
		nr *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the short exact sheaf sequence")
		structure := b.Unfolded(hs[2], site.SiteShortExactDef)
		sheaves := b.Conjuncts(
			structure,
			"left sheaf",
			"middle sheaf",
			"right sheaf",
			"inclusion of sheaves",
			"projection of sheaves",
			"left exact sections",
			"local surjectivity")
		pre := b.Have(
			"the three sheaves are presheaves of modules",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				sheaves[0],
				sheaves[1],
				sheaves[2],
				site.ModuleSiteSheafDef.At(R, C, J, L, lr),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, N, nr)))
		ring := b.Have(
			"the coefficient ring is commutative",
			"comm_ring_on(R)",
			By(pre, site.ModuleSitePresheafDef.At(R, C, L, lr)))
		stalks := b.Have(
			"the sheaf row is short exact on the stalks at each of the points",
			Statement{
				Binders:    "∀x:I.",
				Hypotheses: []string{"x ∈ X"},
				Conclusion: "short_exact_modules(R, " +
					"    site_stalk(C, P(x), a(x), F', res'), " +
					"    site_stalk(C, P(x), a(x), F, res), " +
					"    site_stalk(C, P(x), a(x), F'', res''), " +
					"    site_stalk_map(C, P(x), a(x), λW:A. F(W).carrier, res, i), " +
					"    site_stalk_map(C, P(x), a(x), λW:A. F''(W).carrier, res'', p))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[I]("x")
				in := c.Assume()
				c.Show(
					"the point of the index sees the sheaf row as short exact",
					By(
						hs[0],
						in,
						hs[1].At(x),
						hs[2],
						At(site_points.ShortExactOnStalks, R, C, J, c.TermAs[Fun2[A, Z, Bool]]("P(x)"),
							c.TermAs[Fun2[M, Z, Z]]("a(x)"), L, lr, F, res, N, nr, i, p)))
			}))
		components := b.Have(
			"each lift indexes a short exact sequence of stalk modules",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X,P,U)",
				},
				Conclusion: "short_exact_modules(R, " +
					"    «firstStalks»(q), " +
					"    «middleStalks»(q), " +
					"    «lastStalks»(q), " +
					"    «stalkInclusion»(q), " +
					"    «stalkProjection»(q))",
			},
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				active := c.Assume()
				index := c.Have(
					"the point index belongs to the family",
					"fst(q)∈X",
					BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
				c.Show(
					"the stalk row at the point of the lift is short exact",
					By(index, stalks.At(c.TermAs[I]("fst(q)"))))
			}))
		product := b.Have(
			"take the product over the lifts",
			"short_exact_modules(R,indexed_product_module(godement_lifts(X,P,U),«firstStalks»), "+
				"    indexed_product_module(godement_lifts(X,P,U),«middleStalks»),indexed_product_module(godement_lifts(X,P,U),«lastStalks»),«familyInclusion»,«familyProjection»)",
			By(
				ring,
				components,
				At(
					function_module.IndexedProductShortExact,
					R,
					b.Term("godement_lifts(X,P,U)"),
					b.Term("«firstStalks»"),
					b.Term("«middleStalks»"),
					b.Term("«lastStalks»"),
					b.Term("«stalkInclusion»"),
					b.Term("«stalkProjection»"))))
		b.Show(
			"the Godement families are these stalk products",
			Simp(Fwd(GodementSheafDef)),
			By(product))
	}),
})}
