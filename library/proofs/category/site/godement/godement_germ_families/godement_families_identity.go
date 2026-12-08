package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesIdentity — the identity of a presheaf of modules induces the
// identity on its germ families.
var GodementFamiliesIdentity = godementFamiliesIdentityThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesIdentity",
	Key:  "prop_b6d1e056b369b63a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"s ∈ «germFamilies»(U).carrier",
		},
		Conclusion: "«familyIdentity»(U, s) = s",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "familyIdentity", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res), " +
				"        λξ:prod(I, Z). " +
				"            site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res, λU:A. λx:D. x))"},
			{Name: "germAt", Text: "site_germ(C, P(fst(q)), a(fst(q)), λW:A. F(W).carrier, res)"},
			{Name: "stalkIdentity", Text: "site_stalk_map(C, " +
				"    P(fst(q)), " +
				"    a(fst(q)), " +
				"    λW:A. F(W).carrier, " +
				"    res, " +
				"    λU:A. λx:D. x)"},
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
		U *Expr[A],
		s *Expr[germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each index is a point",
			"the module presheaf",
			"the germ family")
		identity := b.Have(
			"the identity is a map of module presheaves",
			"site_sheaf_map(R,C,F,res,F,res,λU:A. λx:D. x)",
			By(h[1], At(site.SiteSheafMapIdentity, R, C, F, res)))
		coords := b.Have(
			"the section is a normalized family of stalk elements",
			"(∀q:prod(I,Z). q∈godement_lifts(X, P, U) ⇒ s(q)∈«germFactors»(q).carrier) ∧ "+
				"(∀q:prod(I,Z). q∉godement_lifts(X, P, U) ⇒ s(q)=«germFactors»(q).zero)",
			By(h[2], At(GodementFamilyMembership, C, X, P, a, F, res, U, s)))
		parts := b.Conjuncts(
			coords,
			"active coordinate membership",
			"inactive normalization")
		b.Do(Funext())
		q := b.FixAs[pointLift]("q")
		b.Cases(b.Term("q∈godement_lifts(X, P, U)"))
		b.When(
			"at a lift, the identity leaves the representing section fixed",
			func(c *Argument, active Fact) {
				index := c.Have(
					"the point belongs to the family",
					"fst(q)∈X",
					BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
				W, z, x, rep := c.Obtain3As[A, Z, D](
					"represent the stalk element by a section",
					"∃W:A. ∃z:Z. ∃x:D. s(q)=«germAt»(W,z,x) ∧ W∈C.objects ∧ z∈P(fst(q),W) ∧ x∈F(W).carrier",
					By(
						active,
						parts[0].At(q),
						site_points.InSiteStalk.At(
							C,
							c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
							F,
							res,
							c.TermAs[pointGerm]("s(q)"))))
				data := c.Conjuncts(
					rep,
					"the germ representative",
					"its object",
					"the lift",
					"the section")
				filtering := site_points.SitePointFiltering.Read(c.Have(
					"the index of the lift is a point of the site",
					"site_point(C, J, P(fst(q)), a(fst(q)))",
					By(h[0], index)))
				value := c.Have(
					"the induced stalk identity fixes the germ",
					"«stalkIdentity»(«germAt»(W, z, x)) = «germAt»(W, z, x)",
					By(
						filtering,
						h[1],
						identity,
						data[1],
						data[2],
						data[3],
						site_points.SiteStalkMapGermImage.At(
							R,
							C,
							c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
							F,
							res,
							F,
							res,
							c.TermAs[Fun2[A, D, D]]("λU:A. λx:D. x"),
							W,
							z,
							x)))
				c.Show(
					"read the induced map at the active coordinate",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(active), Fwd(data[0]), Fwd(value)),
					Basic())
			})
		b.Otherwise(
			"an inactive coordinate is already zero",
			func(c *Argument, off Fact) {
				c.Show(
					"the identity family map preserves the normalized coordinate",
					Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(off)),
					By(off, parts[1].At(q)))
			})
	}),
})}
