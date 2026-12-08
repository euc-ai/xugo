package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesSquare — a commuting square of maps of presheaves of modules
// induces a commuting square of the maps of their germ families.
var GodementFamiliesSquare = godementFamiliesSquareThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesSquare",
	Key:  "prop_e3cec77680205f9b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀L:(A → module_ops(B, E)). " +
			"∀l:(M → E → E). " +
			"∀N:(A → module_ops(B, H)). " +
			"∀r:(M → H → H). " +
			"∀T:(A → module_ops(B, G)). " +
			"∀t:(M → G → G). " +
			"∀f:(A → D → E). " +
			"∀g:(A → E → G). " +
			"∀p:(A → D → H). " +
			"∀v:(A → H → G). " +
			"∀U:A. " +
			"∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, L, l)",
			"module_site_presheaf(R, C, N, r)",
			"module_site_presheaf(R, C, T, t)",
			"site_sheaf_map(R, C, F, res, L, l, f)",
			"site_sheaf_map(R, C, L, l, T, t, g)",
			"site_sheaf_map(R, C, F, res, N, r, p)",
			"site_sheaf_map(R, C, N, r, T, t, v)",
			"∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ g(W, f(W, x)) = v(W, p(W, x))",
			"s ∈ «germFamilies»(U).carrier",
		},
		Conclusion: "«G»(U, «F»(U, s)) = «V»(U, «P»(U, s))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "F", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), L, l), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. L(W).carrier, l, f))"},
			{Name: "G", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), T, t), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. T(W).carrier, t, g))"},
			{Name: "P", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), N, r), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. N(W).carrier, r, p))"},
			{Name: "V", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), T, t), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. T(W).carrier, t, v))"},
			{Name: "germAt", Text: "site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res)"},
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
		L *Arrow[A, ModuleOps[B, E]],
		l *Arrow2[M, E, E],
		N *Arrow[A, ModuleOps[B, H]],
		r *Arrow2[M, H, H],
		T *Arrow[A, ModuleOps[B, G]],
		t *Arrow2[M, G, G],
		f *Arrow2[A, D, E],
		g *Arrow2[A, E, G],
		p *Arrow2[A, D, H],
		v *Arrow2[A, H, G],
		U *Expr[A],
		s *Expr[germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each index is a point",
			"source presheaf",
			"first intermediate presheaf",
			"second intermediate presheaf",
			"target presheaf",
			"first map",
			"second map",
			"third map",
			"fourth map",
			"the commuting square",
			"the germ family")
		coordinate := b.Have(
			"active coordinates belong to their stalks",
			"∀q:prod(I,Z). q∈godement_lifts(X, P, U) ⇒ s(q)∈«germFactors»(q).carrier",
			By(h[10], At(GodementFamilyMembership, C, X, P, a, F, res, U, s)))
		b.Do(Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X, P, U)"))
		b.When(
			"an active coordinate is represented by a local section",
			func(c *Argument, active Fact) {
				index := c.Have(
					"the point belongs to the family",
					"fst(q)∈X",
					BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
				W, z, x, rep := c.Obtain3As[A, Z, D](
					"choose a section representing this germ",
					"∃W:A. ∃z:Z. ∃x:D. s(q)=«germAt»(W,z,x) ∧ W∈C.objects ∧ z∈P(fst(q),W) ∧ x∈F(W).carrier",
					By(
						active,
						coordinate.At(q),
						site_points.InSiteStalk.At(
							C,
							c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
							F,
							res,
							c.TermAs[pointGerm]("s(q)"))))
				parts := c.Conjuncts(
					rep,
					"the germ representative",
					"its object",
					"its lift",
					"its section")
				filtering := site_points.SitePointFiltering.Read(c.Have(
					"the index of the lift is a point of the site",
					"site_point(C, J, P(fst(q)), a(fst(q)))",
					By(h[0], index)))
				Pq, aq := c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"), c.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
				lData := c.Conjuncts(
					c.Have(
						"the first stalk map takes the germ to the germ of the image of its representative",
						"f(W, x) ∈ L(W).carrier ∧ "+
							"site_stalk_map(C, "+
							"    P(fst(q)), "+
							"    a(fst(q)), "+
							"    λV:A. L(V).carrier, "+
							"    l, "+
							"    f, "+
							"    site_germ(C, P(fst(q)), a(fst(q)), λV:A. F(V).carrier, res, W, z, x)) = "+
							"site_germ(C, P(fst(q)), a(fst(q)), λV:A. L(V).carrier, l, W, z, f(W, x))",
						By(
							filtering,
							h[1],
							h[2],
							h[5],
							parts[1],
							parts[2],
							parts[3],
							site_points.SiteStalkMapGermImage.At(
								R, C, Pq, aq, F, res, L, l, f, W, z, x))),
					"the first image is a section",
					"the germ of the first image")
				rData := c.Conjuncts(
					c.Have(
						"the second stalk map takes the germ to the germ of the image of its representative",
						"p(W, x) ∈ N(W).carrier ∧ "+
							"site_stalk_map(C, "+
							"    P(fst(q)), "+
							"    a(fst(q)), "+
							"    λV:A. N(V).carrier, "+
							"    r, "+
							"    p, "+
							"    site_germ(C, P(fst(q)), a(fst(q)), λV:A. F(V).carrier, res, W, z, x)) = "+
							"site_germ(C, P(fst(q)), a(fst(q)), λV:A. N(V).carrier, r, W, z, p(W, x))",
						By(
							filtering,
							h[1],
							h[3],
							h[7],
							parts[1],
							parts[2],
							parts[3],
							site_points.SiteStalkMapGermImage.At(
								R, C, Pq, aq, F, res, N, r, p, W, z, x))),
					"the second image is a section",
					"the germ of the second image")
				lg := c.Have(
					"the stalk map of g takes the germ of f(W, x) to the germ of the composite",
					"site_stalk_map(C, "+
						"    P(fst(q)), "+
						"    a(fst(q)), "+
						"    λV:A. T(V).carrier, "+
						"    t, "+
						"    g, "+
						"    site_germ(C, P(fst(q)), a(fst(q)), λV:A. L(V).carrier, l, W, z, f(W, x))) = "+
						"site_germ(C, P(fst(q)), a(fst(q)), λV:A. T(V).carrier, t, W, z, g(W, f(W, x)))",
					By(
						filtering,
						h[2],
						h[4],
						h[6],
						parts[1],
						parts[2],
						lData[0],
						site_points.SiteStalkMapGermImage.At(
							R, C, Pq, aq, L, l, T, t, g, W, z, c.TermAs[E]("f(W, x)"))))
				rg := c.Have(
					"the stalk map of v takes the germ of p(W, x) to the germ of the composite",
					"site_stalk_map(C, "+
						"    P(fst(q)), "+
						"    a(fst(q)), "+
						"    λV:A. T(V).carrier, "+
						"    t, "+
						"    v, "+
						"    site_germ(C, P(fst(q)), a(fst(q)), λV:A. N(V).carrier, r, W, z, p(W, x))) = "+
						"site_germ(C, P(fst(q)), a(fst(q)), λV:A. T(V).carrier, t, W, z, v(W, p(W, x)))",
					By(
						filtering,
						h[3],
						h[4],
						h[8],
						parts[1],
						parts[2],
						rData[0],
						site_points.SiteStalkMapGermImage.At(
							R, C, Pq, aq, N, r, T, t, v, W, z, c.TermAs[H]("p(W, x)"))))
				equal := c.Have(
					"the local square commutes on the representative",
					"g(W,f(W,x))=v(W,p(W,x))",
					By(parts[1], parts[3], h[9].At(W, x)))
				c.Show(
					"both paths give the same germ at the same lift",
					Simp(
						Fwd(function_module.IndexedModuleMapDef),
						Fwd(active),
						Fwd(parts[0]),
						Fwd(lData[1]),
						Fwd(rData[1]),
						Fwd(lg),
						Fwd(rg),
						Fwd(equal)),
					Basic())
			})
		b.Otherwise(
			"at an inactive coordinate both paths return zero",
			func(c *Argument, off Fact) {
				c.Show(
					"both composites are normalized in the target family",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(off)),
					Basic())
			})
	}),
})}
