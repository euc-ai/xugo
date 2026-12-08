// godement_acyclic_from_germ_families.go — a sheaf isomorphic to a sheaf of
// families of germs has no cohomology in positive degrees
// (GodementAcyclicFromGermFamilies).

package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementAcyclicFromGermFamilies transfers acyclicity of a germ-family sheaf through a natural isomorphism.
var GodementAcyclicFromGermFamilies = godementAcyclicFromGermFamiliesThm{family.Add(registry.ProofEntry{
	Name: "GodementAcyclicFromGermFamilies", Key: "prop_f9bd73b1bdd7d99",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀rest:(M→E→E). " +
			"∀φ:(A→E→(prod(I,Z)→set(prod(A,prod(Z,D))))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,rest)",
			"site_sheaf_map(R,C,G,rest,«families»,«familyRes»,φ)",
			"∀U:A. U∈C.objects ⇒ module_isomorphism(R,G(U),«families»(U),φ(U))",
		},
		Conclusion: "sheaf_acyclic(R,C,X,P,a,G,rest)",
		Abbrev: Abbrev{
			{Name: "families", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "familyRes", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "back", Text: "λU:A. inverse_on(G(U).carrier,φ(U))"},
			{Name: "familyComplex", Text: "godement_complex(R,C,X,P,a,«families»,«familyRes»)"},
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
			"the coverage",
			"each index is a point",
			"the original presheaf",
			"the presheaf to be compared",
			"the comparison is natural",
			"the comparison maps are isomorphisms")
		Fam := b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«families»")
		rFam := b.TermAs[Fun2[M, germFamily, germFamily]]("«familyRes»")
		inverse := b.TermAs[Fun2[A, germFamily, E]]("«back»")
		cat := b.Have(
			"the coverage gives the category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		acyclic := At(GodementAcyclic, R, C, J, X, P, a, F, res)
		presheaf := b.Have(
			"families of germs form a module presheaf",
			"module_site_presheaf(R,C,«families»,«familyRes»)",
			By(h[0], h[1], h[2], acyclic, site.ModuleSiteSheafDef.At(R, C, J, Fam, rFam)))
		backward := b.Have(
			"the inverse isomorphism is a presheaf map with isomorphic components",
			"site_sheaf_map(R,C,«families»,«familyRes»,G,rest,«back») ∧ "+
				"(∀U:A. U∈C.objects ⇒ module_isomorphism(R,«families»(U),G(U),«back»(U)))",
			By(
				cat,
				h[3],
				presheaf,
				h[4],
				h[5],
				site.SiteSheafIsomorphismDef.At(R, C, G, rest, Fam, rFam, φ),
				site.SiteSheafIsomorphismDef.At(
					R, C, Fam, rFam, G, rest, b.TermAs[Fun2[A, germFamily, E]]("«back»")),
				At(site.SiteSheafIsomorphismInverse, R, C, G, rest, Fam, rFam, φ)))
		exact := b.Have(
			"families of germs have exact section complexes in every positive degree",
			Statement{
				Binders: "∀U:A. ∀n:num.",
				Hypotheses: []string{
					"U ∈ C.objects",
					"0 < n",
				},
				Conclusion: "cocycles(«familyComplex»(U), n) = coboundaries(«familyComplex»(U), n)",
			},
			By(h[0], h[1], h[2], acyclic, sheaf_cohomology.SheafAcyclicDef.At(R, C, X, P, a, Fam, rFam)))
		b.Show(
			"transport positive exactness to the isomorphic presheaf",
			Simp(Fwd(sheaf_cohomology.SheafAcyclicDef)),
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				n := c.FixAs[Nat]("n")
				c.Show(
					"the cohomology comparison carries exactness back",
					By(
						h[0],
						h[1],
						presheaf,
						h[3],
						backward,
						c.Assume(),
						exact.At(U, n),
						At(
							godement_coefficients.GodementCohomologyExactnessTransport,
							R,
							C,
							X,
							P,
							a,
							Fam,
							rFam,
							G,
							rest,
							inverse,
							J,
							U,
							n)))
			}))
	}),
})}
