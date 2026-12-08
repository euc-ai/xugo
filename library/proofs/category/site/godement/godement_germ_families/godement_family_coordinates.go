// godement_family_coordinates.go — families of germs read lift by lift: a
// family takes a germ of the stalk at each lift and the stalk zero off the
// lifts, its restriction reads the family at the pushed lift, and taking a
// section to its family of germs is linear over each object and a map of
// presheaves of modules.

package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

type treeClass = Set[germTree]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

// godementFamilyCoordinates — the restriction of a family of germs reads, at a
// lift over the source, the family at the pushed lift, and the stalk zero at
// any other point.
var godementFamilyCoordinates = godementFamilyCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "godementFamilyCoordinates",
	Key:  "prop_a023a6a8b4d4d736",
	Reading: "A family of germs has values in the stalks at the active lifts and takes " +
		"the prescribed stalk zero elsewhere. Restriction reads the value at the pushed lift.",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Conclusion: "(∀U:A. " +
			"    godement_sheaf(C,X,P,a,F,res,U).carrier = " +
			"    indexed_functions(godement_lifts(X,P,U), " +
			"        λq:prod(I,Z). «germFactors»(q).zero, " +
			"        λq:prod(I,Z). «germFactors»(q).carrier)) ∧ " +
			"(∀f:M. ∀s:(prod(I,Z)→set(prod(A,prod(Z,D)))). ∀q:prod(I,Z). " +
			"    godement_sheaf_restriction(C,X,P,a,F,res,f,s,q) = " +
			"    COND(q∈godement_lifts(X,P,C.source(f)),s((fst(q),a(fst(q),f,snd(q)))),«germFactors»(q).zero))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
	) {
		b.Do(SplitConjAll(
			Case(
				"the carrier of the product is the normalized family of stalk elements",
				Simp(
					Fwd(GodementSheafDef),
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ModCarrierDef)),
				Basic()),
			Case(
				"restriction reads each coordinate at its pushed lift",
				Simp(Fwd(GodementSheafRestrictionDef), Fwd(pointed_presheaf.CopresheafPullbackDef)),
				Basic()),
		))
	}),
})}

// GodementFamilyMembership — a family of germs over an object takes a germ of
// the stalk at each lift and the stalk zero off the lifts.
var GodementFamilyMembership = godementFamilyMembershipThm{family.Add(registry.ProofEntry{
	Name: "GodementFamilyMembership",
	Key:  "prop_bd0b13a80594c57",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀s:(prod(I,Z)→set(prod(A,prod(Z,D)))).",
		Conclusion: "s∈godement_sheaf(C,X,P,a,F,res,U).carrier ⇔ " +
			"(∀q:prod(I,Z). q∈godement_lifts(X,P,U) ⇒ s(q)∈«germFactors»(q).carrier) ∧ " +
			"(∀q:prod(I,Z). q∉godement_lifts(X,P,U) ⇒ s(q)=«germFactors»(q).zero)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
		},
	}, func(b *Argument, C *Expr[CategoryOps[A, M]], X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], _ *Expr[A],
		s *Arrow[Prod[I, Z], Set[Prod[A, Prod[Z, D]]]],
	) {
		coordinateLaws := b.Have(
			"the coordinate laws of families of germs",
			"(∀W:A. "+
				"    godement_sheaf(C,X,P,a,F,res,W).carrier = "+
				"    indexed_functions(godement_lifts(X,P,W), "+
				"        λq:prod(I,Z). «germFactors»(q).zero, "+
				"        λq:prod(I,Z). «germFactors»(q).carrier))",
			By(godementFamilyCoordinates.At(C, X, P, a, F, res)))
		b.Show(
			"membership imposes the active and inactive coordinate conditions",
			Simp(Fwd(coordinateLaws), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
	}),
})}

type targetPointGerm = Set[Prod[A, Prod[Z, E]]]

// GodementSectionGermsNatural — taking a section to its family of germs is a
// map of presheaves of modules into the families of germs.
var GodementSectionGermsNatural = godementSectionGermsNaturalThm{family.Add(registry.ProofEntry{
	Name: "GodementSectionGermsNatural",
	Key:  "prop_cc1b1b8bfa347ac4",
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
		Conclusion: "site_sheaf_map(R,C,F,res,«germFamilies»,«germRestriction»,«unitFamily»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "unitFamily", Text: "λU:A. λs:D. λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,U,snd(q),s),«germFactors»( " +
				"            q).zero)"},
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
			"the source module presheaf")
		cat := b.Have(
			"the coverage has its underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		points := h[1]
		copresheaf := b.Have(
			"lifts form a copresheaf",
			"site_copresheaf(C,godement_lifts(X,P),«pushLift»)",
			By(cat, points, godement_trees.GodementLiftsCopresheaf.At(C, J, X, P, a)))
		carry := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the underlying category",
			"lift pushforward",
			"identity on lifts",
			"composition on lifts")[1]
		b.Show(
			"taking the family of germs is a natural linear map",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConj(
				Case(
					"every component is linear",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						c.Show(
							"the section maps linearly to its germ family",
							By(h[0], h[1], h[2], c.Assume(), GodementSectionGermsLinear.At(R, C, J, X, P, a, F, res, U)))
					})),
				Case(
					"taking germs commutes with section restriction",
					Derive(func(c *Argument) {
						f, s := c.FixAs[M]("f"), c.FixAs[D]("s")
						in := c.Conjuncts(
							c.Assume(),
							"the morphism",
							"the given section")
						c.Do(Funext())
						q := c.FixAs[pointLift]("q")
						c.Cases(c.Term("q∈godement_lifts(X,P,C.source(f))"))
						c.When(
							"at an active point, restriction preserves the germ",
							func(d *Argument, active Fact) {
								lift := d.Have(
									"q names a point and a lift to the source",
									"fst(q)∈X ∧ snd(q)∈P(fst(q),C.source(f))",
									BySets(active, godement_trees.GodementLiftsDef.At(X, P, d.TermAs[A]("C.source(f)"))))
								point := d.Have(
									"the lift belongs to the specified point",
									"site_point(C,J,P(fst(q)),a(fst(q)))",
									By(lift, points.At(d.TermAs[I]("fst(q)"))))
								pushed := d.Have(
									"the pushed lift is active at the target",
									"«pushLift»(f,q)∈godement_lifts(X,P,C.target(f))",
									By(in[0], active, carry.At(f, q)))
								germ := site_points.SiteGermRestrict.At(
									C,
									d.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
									d.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
									d.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier"),
									res,
									f,
									d.TermAs[Z]("snd(q)"),
									s)
								d.Show(
									"the two coordinates are the germ of the same local section",
									Simp(
										Fwd(GodementSheafRestrictionDef),
										Fwd(pointed_presheaf.CopresheafPullbackDef),
										Fwd(active),
										Fwd(pushed),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd)),
									By(
										site_points.SitePointFiltering.Read(point),
										site.ModulePresheafSets.Read(h[2]),
										lift,
										in[0],
										in[1],
										germ))
							})
						c.Otherwise(
							"at an inactive point, both families are prescribed zero",
							func(d *Argument, off Fact) {
								d.Show(
									"restriction and the unit both normalize the inactive coordinate",
									Simp(Fwd(GodementSheafRestrictionDef), Fwd(pointed_presheaf.CopresheafPullbackDef), Fwd(off)),
									Basic())
							})
					})),
			))
	}),
})}

// GodementSectionGermsLinear — over an object U, taking a section to its
// family of germs at the lifts to U is linear into the germ families: the
// germ map at each lift is linear into a stalk module, and a family of
// linear maps into the factors is a linear map into their product.
var GodementSectionGermsLinear = godementSectionGermsLinearThm{family.Add(registry.ProofEntry{
	Name: "GodementSectionGermsLinear",
	Key:  "prop_cb7dab791fabab0c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A.",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,F(U),«zeroFamily»,«sectionGerms»)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "zeroFamily", Text: "godement_sheaf(C,X,P,a,F,res,U)"},
			{Name: "germAt", Text: "λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,U,snd(q))"},
			{Name: "sectionGerms", Text: "λs:D. λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P,U),«germAt»(q,s),«germFactors»(q).zero)"},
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
		points, presheaf, object Fact,
	) {
		source := b.Have(
			"sections over U form a module",
			"module_on(R,F(U))",
			By(presheaf, object, site.ModuleSitePresheafDef.At(R, C, F, res)))
		factors := b.Have(
			"at every lift to U the stalk is a module and taking the germ is linear",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X,P,U)",
				},
				Conclusion: "module_on(R, «germFactors»(q)) ∧ " +
					"module_homomorphism(R, F(U), «germFactors»(q), «germAt»(q))",
			},
			Derive(func(c *Argument) {
				c.FixAs[pointLift]("q")
				shape := c.Have(
					"the lift names a point of the family and a lift of it to U",
					"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
					BySets(c.Assume(), godement_trees.GodementLiftsDef.At(X, P, U)))
				point := c.Have(
					"the named index is a site point",
					"site_point(C,J,P(fst(q)),a(fst(q)))",
					By(shape, points.At(c.TermAs[I]("fst(q)"))))
				c.Show(
					"the stalk of a module presheaf at a point is a module, and the germ map is linear",
					By(
						object,
						shape,
						site_points.SitePointFiltering.Read(point),
						presheaf,
						site_points.StalkModule.At[B, A, M, Z, D, D](R, C, c.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
							c.TermAs[Fun2[M, Z, Z]]("a(fst(q))"), F, res)))
			}))
		lifts := b.TermAs[Set[pointLift]]("godement_lifts(X,P,U)")
		b.Show(
			"a family of linear maps into the stalks is linear into their product",
			Unfold(GodementSheafDef),
			By(
				source,
				factors,
				set_order.SubsetRefl.At(lifts),
				function_module.IndexedFamilyHom.At(R, F.Apply(U), lifts, lifts,
					b.TermAs[Fun[pointLift, ModuleOps[B, pointGerm]]]("«germFactors»"),
					b.TermAs[Fun2[pointLift, D, pointGerm]]("«germAt»"))))
	}),
})}
