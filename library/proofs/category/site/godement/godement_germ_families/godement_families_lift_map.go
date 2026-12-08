package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementFamiliesLiftMap — a map of presheaves of modules φ lifts along two
// isomorphisms onto germ families: there is a map of presheaves ν between the
// sources whose image is the map of germ families induced by φ read through
// the first isomorphism.
var GodementFamiliesLiftMap = godementFamiliesLiftMapThm{family.Add(registry.ProofEntry{
	Name: "GodementFamiliesLiftMap",
	Key:  "prop_18221e28da027d97",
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
			"∀K:(A → module_ops(B, H)). " +
			"∀k:(M → H → H). " +
			"∀L:(A → module_ops(B, N)). " +
			"∀l:(M → N → N). " +
			"∀α:(A → H → prod(I, Z) → set(prod(A, prod(Z, D)))). " +
			"∀β:(A → N → prod(I, Z) → set(prod(A, prod(Z, E)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"module_site_presheaf(R, C, K, k)",
			"module_site_presheaf(R, C, L, l)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"site_sheaf_map(R, C, K, k, «germFamilies», «germRestriction», α)",
			"site_sheaf_map(R, C, L, l, «targetFamilies», «targetRestriction», β)",
			"∀U:A. U ∈ C.objects ⇒ module_isomorphism(R, L(U), «targetFamilies»(U), β(U))",
		},
		Conclusion: "∃ν:(A → H → N). " +
			"    site_sheaf_map(R, C, K, k, L, l, ν) ∧ " +
			"    (∀U:A. ∀γ:H. U ∈ C.objects ∧ γ ∈ K(U).carrier ⇒ β(U, ν(U, γ)) = «mapAfterRead»(U, γ))",
		Abbrev: Abbrev{
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "targetFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), G, r)"},
			{Name: "stalkMap", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λW:A. G(W).carrier, r, φ)"},
			{Name: "targetFamilies", Text: "godement_sheaf(C, X, P, a, G, r)"},
			{Name: "targetRestriction", Text: "godement_sheaf_restriction(C, X, P, a, G, r)"},
			{Name: "familyMap", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «targetFactors», «stalkMap»)"},
			{Name: "mapAfterRead", Text: "λU:A. λγ:H. «familyMap»(U, α(U, γ))"},
			{Name: "inverseRead", Text: "λU:A. inverse_on(L(U).carrier, β(U))"},
			{Name: "lift", Text: "λU:A. λγ:H. «inverseRead»(U, «mapAfterRead»(U, γ))"},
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
		K *Arrow[A, ModuleOps[B, H]],
		k *Arrow2[M, H, H],
		L *Arrow[A, ModuleOps[B, N]],
		l *Arrow2[M, N, N],
		α *Arrow2[A, H, germFamily],
		β *Arrow2[A, N, Fun[pointLift, targetPointGerm]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"source coefficients",
			"target coefficients",
			"upper source presheaf",
			"upper target presheaf",
			"the lower map",
			"the source comparison",
			"the target comparison",
			"the target comparison is an isomorphism on objects")
		type targetFamily = Fun[pointLift, targetPointGerm]
		category := b.Have(
			"the site has its underlying category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		Tf, fr :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		Tg, gr :=
			b.TermAs[Fun[A, ModuleOps[B, targetFamily]]]("«targetFamilies»"),
			b.TermAs[Fun2[M, targetFamily, targetFamily]]("«targetRestriction»")
		fm := b.TermAs[Fun2[A, germFamily, targetFamily]]("«familyMap»")
		maps := b.Have(
			"the lower map induces a map of germ families",
			"site_sheaf_map( "+
				"    R,C,«germFamilies»,«germRestriction»,«targetFamilies»,«targetRestriction»,«familyMap»)",
			By(h[0], h[1], h[2], h[3], h[6], At(GodementFamiliesMap, R, C, J, X, P, a, F, res, G, r, φ)))
		composite := b.Have(
			"reading the source and applying the lower map gives a natural map",
			"site_sheaf_map(R,C,K,k,«targetFamilies»,«targetRestriction»,«mapAfterRead»)",
			By(category, h[7], maps, site.SiteSheafMapCompose.At(R, C, K, k, Tf, fr, Tg, gr, α, fm)))
		iso := b.Have(
			"β is an isomorphism of presheaves",
			"site_sheaf_isomorphism(R,C,L,l,«targetFamilies»,«targetRestriction»,β)",
			By(h[8], h[9], site.SiteSheafIsomorphismDef.At(R, C, L, l, Tg, gr, β)))
		inverseMap := b.Have(
			"its inverse components are a map of presheaves back",
			"site_sheaf_map(R,C,«targetFamilies»,«targetRestriction»,L,l,«inverseRead»)",
			By(
				site.SheafIsomorphismMap.Read(b.Have(
					"they are an isomorphism of presheaves back",
					"site_sheaf_isomorphism(R,C,«targetFamilies»,«targetRestriction»,L,l,«inverseRead»)",
					By(h[5], iso, At(site.SiteSheafIsomorphismInverse, R, C, L, l, Tg, gr, β))))))
		rightInverse := b.Have(
			"β undoes its inverse on every section",
			Statement{
				Binders:    "∀U:A. ∀s:(prod(I,Z)→set(prod(A,prod(Z,E)))).",
				Hypotheses: []string{"U∈C.objects", "s∈«targetFamilies»(U).carrier"},
				Conclusion: "β(U,«inverseRead»(U,s))=s",
			},
			Derive(func(c *Argument) {
				U, s := c.FixAs[A]("U"), c.FixAs[targetFamily]("s")
				in := c.Conjuncts(
					c.Assume(),
					"U is an object",
					"s is a family of target germs over U")
				onto := c.Conjuncts(
					c.Unfolded(GroupPremises(in[0], h[9].At(U)), module_homomorphism.ModuleIsomorphismDef),
					"β(U) is linear",
					"β(U) is one-to-one",
					"β(U) is onto")
				c.Show(
					"s is in the image of β(U), so the chosen preimage maps to it",
					By(
						in[1],
						onto[2],
						functions.InverseOnRight.At(
							c.TermAs[Set[N]]("L(U).carrier"), c.TermAs[Fun[N, targetFamily]]("β(U)"), s)))
			}))
		b.Take(b.TermAs[Fun2[A, H, N]]("«lift»"))
		b.Show(
			"the conjugate is a natural map and agrees after reading target germs",
			SplitConj(
				Case(
					"the composite is natural and linear",
					By(
						category,
						composite,
						inverseMap,
						site.SiteSheafMapCompose.At(
							R,
							C,
							K,
							k,
							Tg,
							gr,
							L,
							l,
							b.TermAs[Fun2[A, H, targetFamily]]("«mapAfterRead»"),
							b.TermAs[Fun2[A, targetFamily, N]]("«inverseRead»")))),
				Case(
					"apply the right inverse on the image of the composite",
					Derive(func(c *Argument) {
						U, gamma := c.FixAs[A]("U"), c.FixAs[H]("γ")
						in := c.Assume()
						components := c.Conjuncts(
							c.Unfolded(composite, site.SiteSheafMapDef),
							"the linear components",
							"naturality")[0]
						linear := c.Have(
							"the composite has a linear component",
							"module_homomorphism(R,K(U),«targetFamilies»(U),«mapAfterRead»(U))",
							By(in, components.At(U)))
						image := c.Have(
							"the composite lies in the family carrier",
							"«mapAfterRead»(U,γ)∈«targetFamilies»(U).carrier",
							By(in, module_homomorphism.HomIn.Read(linear).AsFact().At(gamma)))
						c.Show(
							"reading the lifted class recovers the image family",
							By(in, image, rightInverse.At(U, c.TermAs[targetFamily]("«mapAfterRead»(U,γ)"))))
					})),
			))
	}),
})}
