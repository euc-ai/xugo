package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementRestrictionCochainMap assembles the restrictions of the Godement terms
// into a cochain map, since each coface is a map of presheaves.
var GodementRestrictionCochainMap = godementRestrictionCochainMapThm{family.Add(registry.ProofEntry{
	Name: "GodementRestrictionCochainMap",
	Key:  "prop_2e7cd0e804eadfbc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀g:M.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"g ∈ C.morphisms",
		},
		Conclusion: "cochain_map(R, " +
			"    «sections»(C.target(g)), " +
			"    «sections»(C.source(g)), " +
			"    λn:num. «restrictCochains»)",
		Abbrev: Abbrev{
			{Name: "sections", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "restrictCochains", Text: "λγ:(num → " +
				"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"λm:num. " +
				"    «godementRestriction»(m, g, γ(m))"},
			{Name: "packedSections", Text: "λW:A. " +
				"    supported_complex(λm:num. «godementTerm»(m, W), λn:num. «godementDifferential»(n, W))"},
			{Name: "cofaceMap", Text: "λn j:num. " +
				"    site_sheaf_map( " +
				"        R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
				"            n,j))"},
			{Name: "cofaceSum", Text: "λn:num. " +
				"λW:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    module_sum(«godementTerm»(n+1,W).add, " +
				"        «godementTerm»(n+1,W).zero, " +
				"        0 .. n+1, " +
				"        λi:num. " +
				"            «godementTerm»(n+1,W).smul(alternating_sign(R.one,R.neg,i),«classCoface»(n,i,W,γ)))"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], g *Expr[M],
			cover, points, presheaf, arrow Fact,
		) {
			ends := b.Have(
				"the ends of g are objects",
				"C.source(g) ∈ C.objects ∧ C.target(g) ∈ C.objects",
				By(arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
			U := b.TermAs[A]("C.target(g)")
			V := b.TermAs[A]("C.source(g)")
			packed := b.Have(
				"sections of the Godement complex are supported cochains",
				"∀W:A. «sections»(W) = «packedSections»(W)",
				Simp(Fwd(GodementComplexDef)),
				Basic())
			restrictions := b.Have(
				"restriction in every Godement degree is linear",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        «godementTerm»(n, C.target(g)), "+
					"        «godementTerm»(n, C.source(g)), "+
					"        «godementRestriction»(n, g))",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					term := c.Have(
						"the Godement term is a sheaf of modules",
						"module_site_sheaf(R, C, J, «godementTerm»(n), «godementRestriction»(n))",
						By(cover, points, presheaf, At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, n)))
					c.Show(
						"the sheaf restriction is linear",
						By(arrow, site.ModulePresheafLinear.Read(site.ModuleSheafPresheaf.Read(term)).AsFact().At(g)))
				}))
			cofaces := b.Have(
				"each admissible coface is a map of presheaves",
				"∀n j:num. j ≤ n + 1 ⇒ «cofaceMap»(n, j)",
				Derive(func(c *Argument) {
					n, j := c.FixAs[Nat]("n"), c.FixAs[Nat]("j")
					bound := c.Assume()
					c.Show(
						"read the coface map",
						By(cover, points, presheaf, bound, GodementCofaces.At(R, C, J, X, P, a, F, res, n, j)))
				}))
			linear := func(W *Expr[A]) Action {
				return Derive(func(c *Argument) {
					n, j := c.FixAs[Nat]("n"), c.FixAs[Nat]("j")
					bound := c.Assume()
					coface := c.Have(
						"the coface in degree n",
						"«cofaceMap»(n, j)",
						By(bound, cofaces.At(n, j)))
					c.Show(
						"the coface is linear at this end of g",
						By(ends, site.SheafMapLinear.Read(coface).AsFact().At(W)))
				})
			}
			differential := func(W *Expr[A]) Action {
				return Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.FixAs[treeClass]("γ")
					member := c.Assume()
					c.Show(
						"read the differential at this end of g",
						By(
							cover,
							points,
							presheaf,
							ends,
							member,
							GodementDifferentialValues.At(R, C, J, X, P, a, F, res, n, W)))
				})
			}
			cofacesAtU := b.Have(
				"the cofaces are linear over the target",
				Statement{
					Binders: "∀n j:num.", Hypotheses: []string{"j ≤ n + 1"},
					Conclusion: "module_homomorphism(R, " +
						"    «godementTerm»(n, C.target(g)), " +
						"    «godementTerm»(n + 1, C.target(g)), " +
						"    «classCoface»(n, j, C.target(g)))",
				},
				linear(U))
			cofacesAtV := b.Have(
				"the cofaces are linear over the source",
				Statement{
					Binders: "∀n j:num.", Hypotheses: []string{"j ≤ n + 1"},
					Conclusion: "module_homomorphism(R, " +
						"    «godementTerm»(n, C.source(g)), " +
						"    «godementTerm»(n + 1, C.source(g)), " +
						"    «classCoface»(n, j, C.source(g)))",
				},
				linear(V))
			naturality := b.Have(
				"restriction commutes with every coface",
				Statement{
					Binders:    "∀n j:num. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{"γ ∈ «godementTerm»(n, C.target(g)).carrier", "j ≤ n + 1"},
					Conclusion: "«godementRestriction»(n + 1, g, «classCoface»(n, j, C.target(g), γ)) = " +
						"«classCoface»(n, j, C.source(g), «godementRestriction»(n, g, γ))",
				},
				Derive(func(c *Argument) {
					n, j := c.FixAs[Nat]("n"), c.FixAs[Nat]("j")
					γ := c.FixAs[treeClass]("γ")
					given := c.Assume()
					coface := c.Have(
						"the coface in degree n",
						"«cofaceMap»(n, j)",
						By(given, cofaces.At(n, j)))
					c.Show(
						"apply the coface's restriction square",
						By(arrow, given, site.SheafMapNatural.Read(coface).AsFact().At(g, γ)))
				}))
			differentialAtU := b.Have(
				"the differential is the alternating sum over the target",
				Statement{
					Binders:    "∀n:num. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{"γ ∈ «godementTerm»(n, C.target(g)).carrier"},
					Conclusion: "«godementDifferential»(n, C.target(g), γ) = «cofaceSum»(n, C.target(g), γ)",
				},
				differential(U))
			differentialAtV := b.Have(
				"the differential is the alternating sum over the source",
				Statement{
					Binders:    "∀n:num. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{"γ ∈ «godementTerm»(n, C.source(g)).carrier"},
					Conclusion: "«godementDifferential»(n, C.source(g), γ) = «cofaceSum»(n, C.source(g), γ)",
				},
				differential(V))
			b.Show(
				"the coordinatewise restriction is a map of supported cochain complexes",
				By(
					packed.At(U),
					packed.At(V),
					cofacesAtU,
					cofacesAtV,
					restrictions,
					naturality,
					differentialAtU,
					differentialAtV,
					At(cochain_complex.SupportedCofaceCochainMap, R,
						b.TermAs[Fun[Nat, ModuleOps[B, treeClass]]]("λn:num. «godementTerm»(n, C.target(g))"),
						b.TermAs[Fun[Nat, ModuleOps[B, treeClass]]]("λn:num. «godementTerm»(n, C.source(g))"),
						b.TermAs[Fun3[Nat, Nat, treeClass, treeClass]]("λn j:num. «classCoface»(n, j, C.target(g))"),
						b.TermAs[Fun3[Nat, Nat, treeClass, treeClass]]("λn j:num. «classCoface»(n, j, C.source(g))"),
						b.TermAs[Fun2[Nat, treeClass, treeClass]]("λn:num. «godementDifferential»(n, C.target(g))"),
						b.TermAs[Fun2[Nat, treeClass, treeClass]]("λn:num. «godementDifferential»(n, C.source(g))"),
						b.TermAs[Fun2[Nat, treeClass, treeClass]]("λn:num. «godementRestriction»(n, g)"),
						b.TermAs[Fun2[cochainTreeFamily, Nat, treeClass]]("«restrictCochains»"),
						b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«sections»(C.target(g))"),
						b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«sections»(C.source(g))"))))
		}),
})}
