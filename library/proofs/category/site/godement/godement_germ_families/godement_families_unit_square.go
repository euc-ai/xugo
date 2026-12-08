package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesUnitSquare — the map of germ families induced by a map of
// presheaves φ carries the family of germs of a section s to the family of
// germs of φ(U, s).
var GodementFamiliesUnitSquare = godementFamiliesUnitSquareThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesUnitSquare",
	Key:  "prop_b0eaba3a125ac0bd",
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
			"∀r:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"U ∈ C.objects",
			"s ∈ F(U).carrier",
		},
		Conclusion: "«familyMap»(U, «unit source»(U, s)) = «unit target»(U, φ(U, s))",
		Abbrev: Abbrev{
			{Name: "targetFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), G, r)"},
			{Name: "stalkMap", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λW:A. G(W).carrier, r, φ)"},
			{Name: "familyMap", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «targetFactors», «stalkMap»)"},
			{Name: "unit source", Text: "λV:A. λlocalSection:D. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res).zero)"},
			{Name: "unit target", Text: "λV:A. λlocalSection:E. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. G(W).carrier, r)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), G, r).zero)"},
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
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		s *Expr[D],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the map",
			"the object",
			"the section")
		b.Do(Funext())
		b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X, P, U)"))
		b.When(
			"at an active lift the map of germs gives the image section",
			func(c *Argument, in Fact) {
				point := c.Have(
					"the point and its lift occur in the family",
					"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
					BySets(in, godement_trees.GodementLiftsDef.At(X, P, U)))
				filtering := site_points.SitePointFiltering.Read(c.Have(
					"the index of the lift is a point of the site",
					"site_point(C, J, P(fst(q)), a(fst(q)))",
					By(h[0], point)))
				value := c.Have(
					"the coordinate stalk map takes the germ of the section to its image germ",
					"«stalkMap»(q, site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res)(U, snd(q), s)) = "+
						"site_germ(C, P(fst(q)), a(fst(q)), λW:A. G(W).carrier, r)(U, snd(q), φ(U, s))",
					By(
						filtering,
						h[1],
						h[2],
						h[3],
						h[4],
						point,
						h[5],
						At(
							site_points.SiteStalkMapGermImage,
							R,
							C,
							c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
							F,
							res,
							G,
							r,
							φ,
							U,
							c.TermAs[Z]("snd(q)"),
							s)))
				c.Show(
					"normalize to the coordinate formula",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(in), Fwd(value), Fwd(pairs.Fst)),
					Basic())
			})
		b.Otherwise(
			"at an inactive lift each value is the target zero",
			func(c *Argument, off Fact) {
				c.Show(
					"both sides have the same normalization",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(off)),
					Basic())
			})
	}),
})}
