// Coefficient maps commute with other coefficient maps and with
// restriction on supported Godement cochains.

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCoefficientSquare carries a commuting square of coefficient presheaves
// to a commuting square on supported cochains over an object.
var GodementCoefficientSquare = godementCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientSquare",
	Key:  "prop_492bbec2f4f436c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀L:(A → module_ops(B, H)). " +
			"∀r:(M → H → H). " +
			"∀K:(A → module_ops(B, N)). " +
			"∀t:(M → N → N). " +
			"∀φ:(A → D → E). " +
			"∀ψ:(A → D → H). " +
			"∀f:(A → E → N). " +
			"∀h:(A → H → N). " +
			"∀J:(A → set(set(M))). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"module_site_presheaf(R, C, L, r)",
			"module_site_presheaf(R, C, K, t)",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"site_sheaf_map(R, C, F, res, L, r, ψ)",
			"site_sheaf_map(R, C, G, res', K, t, f)",
			"site_sheaf_map(R, C, L, r, K, t, h)",
			"∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ «viaG»(W, x) = «viaL»(W, x)",
			"U ∈ C.objects",
			"γ ∈ godement_complex(R, C, X, P, a, F, res, U).terms(n)",
		},
		Conclusion: "«downRight»(«across»(γ)) = «acrossBottom»(«down»(γ))",
		Abbrev: Abbrev{
			{Name: "across", Text: "godement_complex_map(R,C,X,P,a,G,res',U,φ)"},
			{Name: "down", Text: "godement_complex_map(R,C,X,P,a,L,r,U,ψ)"},
			{Name: "downRight", Text: "godement_complex_map(R,C,X,P,a,K,t,U,f)"},
			{Name: "acrossBottom", Text: "godement_complex_map(R,C,X,P,a,K,t,U,h)"},
			{Name: "intoCorner", Text: "godement_complex_map(R, C, X, P, a, K, t, U)"},
			{Name: "viaG", Text: "λW:A. λx:D. f(W,φ(W,x))"},
			{Name: "viaL", Text: "λW:A. λx:D. h(W,ψ(W,x))"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
			G *Arrow[A, ModuleOps[B, E]], resPrime *Arrow2[M, E, E],
			L *Arrow[A, ModuleOps[B, H]], r *Arrow2[M, H, H],
			K, t Term,
			φ *Arrow2[A, D, E], ψ *Arrow2[A, D, H], f, h Term,
			J *Arrow2[A, Set[M], Bool], U *Expr[A], n *Expr[Nat], γ *Expr[cochainTreeFamily],
			cover, points, source, topRight, bottomLeft, target, across, down, right, bottom, square, object, supported Fact,
		) {
			cat := site.CoverageCategory.Read(cover)
			throughG := b.Have(
				"the composite through G is a map of presheaves",
				"site_sheaf_map(R, C, F, res, K, t, «viaG»)",
				By(cat, across, right, At(site.SiteSheafMapCompose, R, C, F, res, G, resPrime, K, t, φ, f)))
			throughL := b.Have(
				"the composite through L is a map of presheaves",
				"site_sheaf_map(R, C, F, res, K, t, «viaL»)",
				By(cat, down, bottom, At(site.SiteSheafMapCompose, R, C, F, res, L, r, K, t, ψ, h)))
			topRightPath := b.Have(
				"the top and right cochain maps compose through G",
				"«intoCorner»(«viaG», γ) = «downRight»(«across»(γ))",
				By(
					cover,
					points,
					source,
					topRight,
					target,
					across,
					right,
					object,
					supported,
					At(GodementCoefficientComposition, R, C, X, P, a, F, res, G, resPrime, φ, J, K, t, f, U, n, γ)))
			bottomLeftPath := b.Have(
				"the left and bottom cochain maps compose through L",
				"«intoCorner»(«viaL», γ) = «acrossBottom»(«down»(γ))",
				By(
					cover,
					points,
					source,
					bottomLeft,
					target,
					down,
					bottom,
					object,
					supported,
					At(GodementCoefficientComposition, R, C, X, P, a, F, res, L, r, ψ, J, K, t, h, U, n, γ)))
			sameDiagonal := b.Have(
				"the two diagonal maps agree on every section and therefore give the same cochain",
				"«intoCorner»(«viaG», γ) = «intoCorner»(«viaL», γ)",
				By(
					cover,
					points,
					source,
					target,
					throughG,
					throughL,
					square,
					object,
					supported,
					At(GodementMapCongruence, R, C, J, X, P, a, F, res, K, t,
						b.Term("«viaG»"), b.Term("«viaL»"), U, n, γ)))
			b.Show(
				"both paths agree with the common diagonal",
				By(topRightPath, sameDiagonal, bottomLeftPath))
		}),
})}

// GodementCoefficientRestriction commutes a change of coefficients with
// restriction along a site morphism on supported Godement cochains.
var GodementCoefficientRestriction = godementCoefficientRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientRestriction",
	Key:  "prop_f6245e460709002f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀J:(A → set(set(M))). " +
			"∀g:M. " +
			"∀k:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"g ∈ C.morphisms",
			"γ ∈ «sourceComplex»(C.target(g)).terms(k)",
		},
		Conclusion: "«lastRestriction»(«coefficientsAt»(C.target(g), φ, γ)) = " +
			"«coefficientsAt»(C.source(g), φ, «firstRestriction»(γ))",
		Abbrev: Abbrev{
			{Name: "firstRestriction", Text: "λu:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,D)))). " +
				"λm:num. " +
				"    «godementRestriction»(m,g,u(m))"},
			{Name: "lastRestriction", Text: "λu:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,E)))). " +
				"λm:num. " +
				"    godement_restriction(R,C,X,P,a,G,res',m,g,u(m))"},
			{Name: "targetRestrictionAt", Text: "godement_restriction(R,C,X,P,a,G,res')"},
			{Name: "coefficientsAt", Text: "godement_complex_map(R,C,X,P,a,G,res')"},
			{Name: "sourceComplex", Text: "godement_complex(R,C,X,P,a,F,res)"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			G *Arrow[A, ModuleOps[B, E]],
			resPrime *Arrow2[M, E, E],
			φ *Arrow2[A, D, E],
			J *Arrow2[A, Set[M], Bool],
			g *Expr[M],
			k *Expr[Nat],
			γ *Expr[cochainTreeFamily],
			cover, points, source, target, coefficients, arrow, supported Fact,
		) {
			U, V := b.TermAs[A]("C.target(g)"), b.TermAs[A]("C.source(g)")
			ends := b.Have(
				"the ends of the site morphism are objects",
				"C.source(g) ∈ C.objects ∧ C.target(g) ∈ C.objects",
				By(arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
			coordinates := godement_complex.GodementCochainCoordinates.At(R, C, X, P, a, F, res, U, k, γ)
			active := b.Have(
				"the active entry belongs to the term module",
				"γ(k) ∈ «godementTerm»(k, C.target(g)).carrier",
				By(supported, coordinates))
			off := b.Have(
				"the entries outside the support are zero",
				"∀m:num. m ≠ k ⇒ γ(m) = «godementTerm»(m, C.target(g)).zero",
				By(supported, coordinates))
			pointwise := b.Have(
				"the two cochains have equal entries in every degree",
				"∀m:num. "+
					"    «lastRestriction»(«coefficientsAt»(C.target(g), φ, γ), m) = "+
					"    «coefficientsAt»(C.source(g), φ, «firstRestriction»(γ), m)",
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					level := d.Have(
						"the degree-m source forms a sheaf",
						"module_site_sheaf(R, C, J, «godementTerm»(m), «godementRestriction»(m))",
						By(cover, points, source, godement_terms.GodementLevels.At(R, C, J, X, P, a, F, res, m)))
					atU := d.Have(
						"the source term over the target is a module",
						"module_on(R, «godementTerm»(m, C.target(g)))",
						By(ends, site.ModulePresheafModule.Read(site.ModuleSheafPresheaf.Read(level)).AsFact().At(U)))
					zeroIn := d.Have(
						"the zero entry is also in the source term",
						"«godementTerm»(m, C.target(g)).zero ∈ «godementTerm»(m, C.target(g)).carrier",
						By(
							group.OneIn.Read(module.AddGroupOn.Read(atU)),
							module_record.ModuleAdditiveGroupDef.At(
								d.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(m, C.target(g))")),
							group.GroupOneDef,
							group.GroupCarrierDef))
					entry := d.Have(
						"the entry at m is in the source term in either case",
						"γ(m) ∈ «godementTerm»(m, C.target(g)).carrier",
						By(active, off.At(m), zeroIn))
					termMap := d.Have(
						"the change of coefficients is a map of degree-m presheaves",
						"site_sheaf_map(R, "+
							"    C, "+
							"    «godementTerm»(m), "+
							"    «godementRestriction»(m), "+
							"    «targetTerm»(m), "+
							"    «targetRestrictionAt»(m), "+
							"    «classMap»(m))",
						By(
							cover,
							points,
							source,
							target,
							coefficients,
							GodementCoefficientTermMap.At(R, C, X, P, a, F, res, G, resPrime, φ, J, m)))
					square := d.Have(
						"the square of class maps commutes on the source entry",
						"«targetRestrictionAt»(m, g, «classMap»(m, C.target(g), γ(m))) = "+
							"«classMap»(m, C.source(g), «godementRestriction»(m, g, γ(m)))",
						By(arrow, entry, site.SheafMapNatural.Read(termMap).AsFact().At(g, d.TermAs[treeClass]("γ(m)"))))
					atTarget := d.Have(
						"the coefficient change of γ reads the coefficient change of its entry",
						"«coefficientsAt»(C.target(g), φ, γ, m) = «classMap»(m, C.target(g), γ(m))",
						By(GodementCoefficientRead.At(R, C, X, P, a, F, res, G, resPrime, φ, U, γ, m)))
					atSource := d.Have(
						"the coefficient change of the restricted cochain reads its restricted entry",
						"«coefficientsAt»(C.source(g), φ, «firstRestriction»(γ), m) = "+
							"«classMap»(m, C.source(g), «godementRestriction»(m, g, γ(m)))",
						By(GodementCoefficientRead.At(R, C, X, P, a, F, res, G, resPrime, φ, V,
							d.TermAs[cochainTreeFamily]("«firstRestriction»(γ)"), m)))
					d.Show(
						"the cochain entries agree by the naturality of the class map",
						By(square, atTarget, atSource))
				}))
			b.Show(
				"all cochain entries agree",
				By(pointwise))
		}),
})}
