package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

type iteratedGermFamily = Fun[pointLift, familyGerm]

// GodementFamilyCounit — evaluation of the germs of germ families at the lifts
// is a map of presheaves from the double germ families back to the germ
// families, and it retracts their unit.
var GodementFamilyCounit = godementFamilyCounitThm{family.Add(registry.ProofEntry{
	Name: "GodementFamilyCounit",
	Key:  "prop_fcad5e10e433bb37",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "site_sheaf_map(R, " +
			"    C, " +
			"    «doubleFamilies», " +
			"    «doubleRestriction», " +
			"    «germFamilies», " +
			"    «germRestriction», " +
			"    «familyEvaluation») ∧ " +
			"(∀U:A. ∀s:(prod(I, Z) → set(prod(A, prod(Z, D)))). " +
			"    U ∈ C.objects ∧ s ∈ «germFamilies»(U).carrier ⇒ " +
			"    «familyEvaluation»(U, «doubleUnit»(U, s)) = s)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "λi:I. " +
				"    site_germ(C, P(i), a(i), λV:A. «germFamilies»(V).carrier, «germRestriction»)"},
			{Name: "representativeValues", Text: "λi:I. " +
				"λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    {r((i, z)):set(prod(A, prod(Z, D))) | " +
				"        V:A, " +
				"        z:Z, " +
				"        r:prod(I, Z) → set(prod(A, prod(Z, D))) | " +
				"        V ∈ C.objects ∧ " +
				"        z ∈ P(i, V) ∧ " +
				"        r ∈ «germFamilies»(V).carrier ∧ " +
				"        «pointGerm»(i, V, z, r) = β}"},
			{Name: "evaluate", Text: "λi:I. λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    big_union(«representativeValues»(i, β))"},
			{Name: "doubleFamilies", Text: "godement_sheaf(C, X, P, a, «germFamilies», «germRestriction»)"},
			{Name: "doubleRestriction", Text: "godement_sheaf_restriction(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «germFamilies», " +
				"    «germRestriction»)"},
			{Name: "doubleFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «germFamilies», «germRestriction»)"},
			{Name: "pointEvaluation", Text: "λq:prod(I, Z). «evaluate»(fst(q))"},
			{Name: "familyEvaluation", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X, P, U), «germFactors», «pointEvaluation»)"},
			{Name: "doubleUnit", Text: "λU:A. λs:(prod(I, Z) → set(prod(A, prod(Z, D)))). λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        «pointGerm»(fst(q), U, snd(q), s), " +
				"        «doubleFactors»(q).zero)"},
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
			"the module presheaf")
		category := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		points := h[1]
		ring := b.Have(
			"the coefficients form a commutative ring",
			"comm_ring_on(R)",
			By(h[2], site.ModuleSitePresheafDef.At(R, C, F, res)))
		lifts := b.Have(
			"the lifts form a copresheaf",
			"site_copresheaf(C,godement_lifts(X, P),«pushLift»)",
			By(category, points, At(godement_trees.GodementLiftsCopresheaf, C, J, X, P, a)))
		push := b.Conjuncts(
			b.Unfolded(lifts, site_points.SiteCopresheafDef),
			"the category",
			"pushforward preserves membership",
			"identities",
			"composition")[1]
		linear := b.Have(
			"the evaluation of families is pointwise linear",
			Statement{
				Binders: "∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, «doubleFamilies»(U), «germFamilies»(U), «familyEvaluation»(U))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Assume()
				components := c.Have(
					"each active coordinate uses a linear stalk evaluation",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "module_homomorphism(R, «doubleFactors»(q), «germFactors»(q), «pointEvaluation»(q))",
					},
					Derive(func(d *Argument) {
						d.FixAs[pointLift]("q")
						idx := d.TermAs[I]("fst(q)")
						in := d.Have(
							"the active lift names a point in the family",
							"fst(q)∈X",
							BySets(d.Assume(), godement_trees.GodementLiftsDef.At(X, P, U)))
						d.Show(
							"evaluation is linear at the retained point",
							By(h[0], h[1], h[2], in, At(godementStalkCounitLinear, R, C, J, X, P, a, F, res, idx)))
					}))
				sourceProduct := c.Have(
					"the iterated family module is the product of its stalks",
					"«doubleFamilies»(U)=indexed_product_module(godement_lifts(X, P, U),«doubleFactors»)",
					Simp(Fwd(GodementSheafDef)),
					Basic())
				targetProduct := c.Have(
					"the target family module is the product of its stalks",
					"«germFamilies»(U)=indexed_product_module(godement_lifts(X, P, U),«germFactors»)",
					Simp(Fwd(GodementSheafDef)),
					Basic())
				c.Show(
					"use the indexed product of the stalk evaluations",
					sourceProduct.Rw(),
					targetProduct.Rw(),
					By(
						ring,
						components,
						function_module.IndexedMapHom.At(R, c.TermAs[Set[pointLift]]("godement_lifts(X, P, U)"),
							c.TermAs[Fun[pointLift, ModuleOps[B, familyGerm]]]("«doubleFactors»"),
							c.TermAs[Fun[pointLift, ModuleOps[B, pointGerm]]]("«germFactors»"),
							c.TermAs[Fun2[pointLift, familyGerm, pointGerm]]("«pointEvaluation»"))))
			}))
		natural := b.Have(
			"evaluation commutes with restriction",
			Statement{
				Binders: "∀f:M. ∀s:(prod(I, Z) → set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D))))))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ «doubleFamilies»(C.target(f)).carrier",
				},
				Conclusion: "«familyEvaluation»(C.source(f), «doubleRestriction»(f, s)) = " +
					"«germRestriction»(f, «familyEvaluation»(C.target(f), s))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.FixAs[iteratedGermFamily]("s")
				arrow := c.Conjuncts(
					c.Assume(),
					"the morphism",
					"the section")[0]
				c.Do(Funext())
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X, P, C.source(f))"))
				c.When(
					"evaluation depends on the retained point index",
					func(d *Argument, in Fact) {
						carried := d.Have(
							"the pushed lift is active at the target",
							"«pushLift»(f,q)∈godement_lifts(X, P, C.target(f))",
							By(arrow, in, push.At(f, q)))
						d.Show(
							"the two evaluation formulas agree at this lift",
							Simp(
								Fwd(GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(function_module.IndexedModuleMapDef),
								Fwd(in),
								Fwd(carried),
								Fwd(pairs.Fst)),
							Basic())
					})
				c.Otherwise(
					"an inactive lift reads zero on both sides",
					func(d *Argument, off Fact) {
						d.Show(
							"both sides are normalized",
							Simp(
								Fwd(GodementSheafRestrictionDef),
								Fwd(pointed_presheaf.CopresheafPullbackDef),
								Fwd(function_module.IndexedModuleMapDef),
								Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"the map evaluates germs and splits the section unit",
			SplitConj(
				Case(
					"evaluation is a natural linear map",
					Simp(Fwd(site.SiteSheafMapDef)),
					By(linear, natural)),
				Case(
					"the unit evaluates to the original germ family",
					Derive(func(c *Argument) {
						U, s := c.FixAs[A]("U"), c.FixAs[germFamily]("s")
						in := c.Assume()
						inactive := c.Have(
							"the original family is normalized away from its lifts",
							"∀q:prod(I,Z). q∉godement_lifts(X, P, U) ⇒ s(q)=«germFactors»(q).zero",
							By(in, At(GodementFamilyMembership, C, X, P, a, F, res, U, s)))
						pointwise := c.Have(
							"evaluation of the section germ family fixes each coordinate",
							"∀q:prod(I,Z). «familyEvaluation»(U,«doubleUnit»(U,s),q)=s(q)",
							Derive(func(c *Argument) {
								q := c.FixAs[pointLift]("q")
								c.Cases(c.Term("q∈godement_lifts(X, P, U)"))
								c.When(
									"at a lift, evaluate the germ represented by the original family",
									func(d *Argument, active Fact) {
										data := d.Have(
											"the coordinate gives a point and its lift",
											"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
											BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
										eval := d.Have(
											"evaluation reads the section at the coordinate",
											"«evaluate»(fst(q),«pointGerm»(fst(q),U,snd(q),s))=s((fst(q),snd(q)))",
											By(
												h[0],
												h[1],
												h[2],
												in,
												data,
												At(
													godementCounitOnGerm,
													R,
													C,
													J,
													X,
													P,
													a,
													F,
													res,
													d.TermAs[I]("fst(q)"),
													U,
													d.TermAs[Z]("snd(q)"),
													s)))
										coordinate := d.Have(
											"the evaluation map reads the active germ",
											"«familyEvaluation»(U,«doubleUnit»(U,s),q)=«evaluate»(fst(q),«pointGerm»(fst(q),U,snd(q),s))",
											Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(active)),
											Basic())
										pair := d.Have(
											"the components recover the point and lift",
											"(fst(q),snd(q))=q",
											By(pairs.PairEta.At(q)))
										d.Show(
											"recover the original coordinate",
											coordinate.Rw(),
											eval.Rw(),
											pair.Rw(),
											Basic())
									})
								c.Otherwise(
									"off the lifts, the source family already has its prescribed zero",
									func(d *Argument, off Fact) {
										d.Show(
											"the normalized map uses the same zero",
											Simp(Fwd(function_module.IndexedModuleMapDef), Fwd(off)),
											By(off, inactive.At(q)))
									})
							}))
						c.Show(
							"the families have the same germ in every coordinate",
							Funext(),
							By(pointwise))
					})),
			))
	}),
})}
