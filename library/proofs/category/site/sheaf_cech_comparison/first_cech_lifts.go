// The two lifts of a section of the quotient of a short exact sequence
// 0 → F' → F → F” → 0 that the two connecting maps take: a lift u of its
// germs to the degree-zero Godement term of F, whose differential is the
// image of a cycle s of the degree-one term of F', and a Čech lift b of it to
// F on a covering family, whose Čech coboundary is the image of a Čech
// cocycle c of F'. The restrictions of u to the cover and the units of b
// differ by the image of a Čech 0-cochain v of the degree-zero Godement term
// of F'; the Godement differential of v is the restrictions of s, and its
// Čech coboundary is the negative of the units of c.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCechLiftsDiffer — the two lifts of a section x of the quotient,
// u to the degree-zero Godement term of F and b to Čech 0-cochains of F on a
// covering family, have the same projection on the cover, so the
// restrictions of u and the units of b differ by the image of a Čech
// 0-cochain v of the degree-zero Godement term of the kernel.
var godementCechLiftsDiffer = godementCechLiftsDifferThm{family.Add(registry.ProofEntry{
	Name: "godementCechLiftsDiffer",
	Key:  "prop_269073ceb7928e81",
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
			"∀U:A. " +
			"∀x:H. " +
			"∀S:set(M). " +
			"∀u:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀b:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"x ∈ F''(U).carrier",
			"S ∈ J(U)",
			"u ∈ «middleLevel»(0, U).carrier",
			"«projection»(0, U, u) = «rightUnits»(U, x)",
			"b ∈ site_cech_terms(C, F, res, S, 0)",
			"site_cech_map(C, F'', S, p, b) = site_cech_augmentation(C, F'', res'', S, x)",
		},
		Conclusion: "∃v:(prod(num, num → prod(M, M)) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    v ∈ site_cech_terms(C, «leftLevel»(0), «leftRestrictions»(0), S, 0) ∧ " +
			"    site_cech_map(C, «middleLevel»(0), S, «inclusion»(0), v) = " +
			"    «middleGerms».add(«globalLift», «middleGerms».neg(«localLift»))",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftRestrictions", Text: "godement_restriction(R, C, X, P, a, F', res')"},
			{Name: "middleLevel", Text: "λd:num. godement_module(R, C, X, P, a, F, res, d)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "rightRestrictions", Text: "godement_restriction(R, C, X, P, a, F'', res'')"},
			{Name: "inclusion", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        F, " +
				"        res, " +
				"        W, " +
				"        i, " +
				"        λk:num. COND(k = d, σ, «leftLevel»(k, W).zero), " +
				"        d)"},
			{Name: "projection", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        F'', " +
				"        res'', " +
				"        W, " +
				"        p, " +
				"        λk:num. COND(k = d, σ, «middleLevel»(k, W).zero), " +
				"        d)"},
			{Name: "middleUnits", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "rightUnits", Text: "godement_unit(R, C, X, P, a, F'', res'')"},
			{Name: "middleGerms", Text: "site_cech_complex(R, " +
				"    C, " +
				"    «middleLevel»(0), " +
				"    «godementRestriction»(0), " +
				"    S)"},
			{Name: "globalLift", Text: "site_cech_augmentation(C, " +
				"    «middleLevel»(0), " +
				"    «godementRestriction»(0), " +
				"    S, " +
				"    u)"},
			{Name: "localLift", Text: "site_cech_map(C, «middleLevel»(0), S, «middleUnits», b)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, D]],
		resp *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, H]],
		l *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		x *Expr[H],
		S *Expr[Set[M]],
		u *Expr[targetTreeClass],
		b *Arrow[augmentationCechTuple, E],
		coverage, points, exact, object, section, cover, lift, lifted, cechLift, cechLifted Fact,
	) {
		type middleGermCochain = Fun[augmentationCechTuple, targetTreeClass]
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"a member of a covering family is a morphism",
					By(object, cover, e.Assume(), site.CoverageArrows.Read(coverage).AsFact().At(U, S, f)))
			}))
		category := site.CoverageCategory.Read(coverage).AsFact()
		zero := arg.Ctx().Nat(0)
		rows := func(row Fact) []Fact {
			return arg.Conjuncts(
				arg.Unfolded(row, site.SiteShortExactDef),
				"the kernel sheaf",
				"the middle sheaf",
				"the quotient sheaf",
				"the inclusion",
				"the projection",
				"injectivity and exactness over each object",
				"local surjectivity")
		}
		row0 := arg.Conjuncts(
			GroupPremises(
				coverage,
				points,
				exact,
				At(sheaf_cohomology.GodementDegreeRows, R, C, J, X, P, a, Fp, resp, F, res, L, l, i, p, zero)),
			"the Godement terms of degree zero are short exact",
			"so are their sections")[0]
		ordinary, stage0 := rows(exact), rows(row0)
		F0, K0, L0 := arg.Term("«leftLevel»(0)"), arg.Term("«middleLevel»(0)"), arg.Term("«rightLevel»(0)")
		fr0, kr0, lr0 :=
			arg.Term("«leftRestrictions»(0)"),
			arg.Term("«godementRestriction»(0)"),
			arg.Term("«rightRestrictions»(0)")
		i0, p0 := arg.Term("«inclusion»(0)"), arg.Term("«projection»(0)")
		unitK, unitL := arg.Term("«middleUnits»"), arg.Term("«rightUnits»")
		preK := arg.Have(
			"the middle term is a presheaf of modules",
			"module_site_presheaf(R, C, F, res)",
			By(ordinary[1], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		preL := arg.Have(
			"so is the quotient",
			"module_site_presheaf(R, C, F'', res'')",
			By(ordinary[2], site.ModuleSiteSheafDef.At(R, C, J, L, l)))
		preK0 := arg.Have(
			"so is the degree-zero Godement term of the middle term",
			"module_site_presheaf(R, C, «middleLevel»(0), «godementRestriction»(0))",
			By(stage0[1], At(site.ModuleSiteSheafDef, R, C, J, K0, kr0)))
		preL0 := arg.Have(
			"and that of the quotient",
			"module_site_presheaf(R, C, «rightLevel»(0), «rightRestrictions»(0))",
			By(stage0[2], At(site.ModuleSiteSheafDef, R, C, J, L0, lr0)))
		unitsK := arg.Have(
			"the units of the middle term are a map of presheaves",
			"site_sheaf_map(R, C, F, res, «middleLevel»(0), «godementRestriction»(0), «middleUnits»)",
			By(coverage, points, preK, At(godement_terms.GodementUnitSheafMap, R, C, J, X, P, a, F, res)))
		unitsL := arg.Have(
			"so are those of the quotient",
			"site_sheaf_map(R, C, F'', res'', «rightLevel»(0), «rightRestrictions»(0), «rightUnits»)",
			By(coverage, points, preL, At(godement_terms.GodementUnitSheafMap, R, C, J, X, P, a, L, l)))
		projectionUnits := arg.Have(
			"the projection commutes with the units",
			Statement{
				Binders: "∀W:A. ∀y:E.",
				Hypotheses: []string{
					"W ∈ C.objects",
					"y ∈ F(W).carrier",
				},
				Conclusion: "«projection»(0, W, «middleUnits»(W, y)) = «rightUnits»(W, p(W, y))",
			},
			Derive(func(c *Argument) {
				W, y := c.FixAs[A]("W"), c.FixAs[E]("y")
				in := c.Conjuncts(
					c.Assume(),
					"the object",
					"the section")
				c.Show(
					"the cochains of the projection carry the padded unit to the padded unit, read in degree zero",
					By(
						At(sheaf_cohomology.GodementZeroAugmentationMap, R, C, J, X, P, a, F, res, L, l, p, W, y),
						coverage,
						points,
						preK,
						preL,
						ordinary[4],
						in[0],
						in[1]))
			}))
		globalCocycle := arg.Have(
			"the restrictions of the Godement lift are a 0-cocycle",
			"«globalLift» ∈ cocycles(«middleGerms», 0)",
			By(
				coverage,
				preK0,
				object,
				cover,
				lift,
				At(site.CoveringFamilyArrows, C, J, U, S),
				At(cech_complex.CechAugmentationCocycle, R, C, K0, kr0, U, S, u)))
		globalTerm := arg.Have(
			"so they are a 0-cochain",
			"«globalLift» ∈ «middleGerms».terms(0)",
			BySets(
				globalCocycle,
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, middleGermCochain]]("«middleGerms»"), zero)))
		unitsKCochains := arg.Have(
			"the units of the middle term act on Čech cochains",
			"cochain_map(R, "+
				"    site_cech_complex(R, C, F, res, S), "+
				"    «middleGerms», "+
				"    λn:num. site_cech_map(C, «middleLevel»(0), S, «middleUnits»))",
			By(preK, preK0, arrows, unitsK, At(cech_complex.CechCochainMap, R, C, F, res, K0, kr0, S, unitK)))
		unitsKLinear := arg.Have(
			"they are linear on 0-cochains",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), 0), "+
				"    complex_module(«middleGerms», 0), "+
				"    site_cech_map(C, «middleLevel»(0), S, «middleUnits»))",
			By(cochain_complex.CochainMapHom.Read(unitsKCochains).AsFact().At(zero)))
		localTerm := arg.Have(
			"the units of the Čech lift are a 0-cochain",
			"«localLift» ∈ «middleGerms».terms(0)",
			By(
				cechLift,
				module_homomorphism.HomIn.Read(unitsKLinear).AsFact().At(b),
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef))
		globalImage := arg.Have(
			"the Godement lift projects to the restrictions of the germs of the section",
			"site_cech_map(C, «rightLevel»(0), S, «projection»(0), «globalLift») = "+
				"site_cech_augmentation(C, «rightLevel»(0), «rightRestrictions»(0), S, «rightUnits»(U, x))",
			By(
				coverage,
				preK0,
				preL0,
				stage0[4],
				object,
				cover,
				lift,
				lifted,
				At(cech_complex.CechAugmentationNaturality, R, C, J, K0, kr0, L0, lr0, p0, U, S, u)))
		square := arg.Have(
			"projecting the units of the Čech lift gives the units of its projection",
			"site_cech_map(C, «rightLevel»(0), S, «projection»(0), «localLift») = "+
				"site_cech_map(C, «rightLevel»(0), S, «rightUnits», site_cech_map(C, F'', S, p, b))",
			By(
				category,
				arrows,
				unitsK,
				stage0[4],
				ordinary[4],
				unitsL,
				cechLift,
				projectionUnits,
				At(
					first_cech_sequence.CechCoefficientSquare,
					R,
					C,
					S,
					zero,
					F,
					res,
					K0,
					kr0,
					L,
					l,
					L0,
					lr0,
					unitK,
					p0,
					p,
					unitL,
					b)))
		localImage := arg.Have(
			"so the Čech lift also projects to the restrictions of the germs of the section",
			"site_cech_map(C, «rightLevel»(0), S, «projection»(0), «localLift») = "+
				"site_cech_augmentation(C, «rightLevel»(0), «rightRestrictions»(0), S, «rightUnits»(U, x))",
			By(
				cechLifted,
				square,
				coverage,
				preL,
				preL0,
				unitsL,
				object,
				cover,
				section,
				At(cech_complex.CechAugmentationNaturality, R, C, J, L, l, L0, lr0, unitL, U, S, x)))
		arg.Show(
			"the two lifts have one projection, so they differ by the image of a 0-cochain of the kernel",
			By(
				row0,
				arrows,
				arg.Simplified(
					globalTerm,
					Fwd(cech_complex.SiteCechComplexDef),
					Fwd(chain_complex.ComplexTermsDef)),
				arg.Simplified(localTerm, Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
				globalImage,
				localImage,
				At(
					first_cech_sequence.CechEqualProjectionsDifference,
					R,
					C,
					J,
					F0,
					fr0,
					K0,
					kr0,
					L0,
					lr0,
					i0,
					p0,
					S,
					zero,
					arg.Term("«globalLift»"),
					arg.Term("«localLift»"))))
	}),
})}

// godementCechLiftsPrimitive — the two lifts of a section of the quotient,
// one to the Godement resolution and one to Čech cochains on a covering
// family, differ on the cover by a 0-cochain v of the degree-zero Godement
// term of the kernel: the Godement differential of v is the restriction of
// the cycle the Godement lift pulls back to, and the negative Čech
// coboundary of v is the unit of the Čech cocycle the Čech lift pulls back
// to.
var godementCechLiftsPrimitive = godementCechLiftsPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "godementCechLiftsPrimitive",
	Key:  "prop_233b450f1dc938f1",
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
			"∀U:A. " +
			"∀x:H. " +
			"∀S:set(M). " +
			"∀u:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀b:(prod(num, num → prod(M, M)) → E). " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
			"x ∈ F''(U).carrier",
			"S ∈ J(U)",
			"u ∈ «middleLevel»(0, U).carrier",
			"«projection»(0, U, u) = «rightUnits»(U, x)",
			"s ∈ «leftLevel»(1, U).carrier",
			"«inclusion»(1, U, s) = «godementDifferential»(0, U, u)",
			"b ∈ site_cech_terms(C, F, res, S, 0)",
			"site_cech_map(C, F'', S, p, b) = site_cech_augmentation(C, F'', res'', S, x)",
			"c ∈ cocycles(site_cech_complex(R, C, F', res', S), 1)",
			"site_cech_map(C, F, S, i, c) = site_cech_complex(R, C, F, res, S).d(0, b)",
		},
		Conclusion: "∃v:(prod(num, num → prod(M, M)) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    v ∈ «leftGerms».terms(0) ∧ " +
			"    site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0), v) = " +
			"    site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s) ∧ " +
			"    site_cech_map(C, «leftLevel»(0), S, «leftUnits», c) = «leftGerms».neg(«leftGerms».d(0, v))",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftRestrictions", Text: "godement_restriction(R, C, X, P, a, F', res')"},
			{Name: "middleLevel", Text: "λd:num. godement_module(R, C, X, P, a, F, res, d)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "rightRestrictions", Text: "godement_restriction(R, C, X, P, a, F'', res'')"},
			{Name: "inclusion", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        F, " +
				"        res, " +
				"        W, " +
				"        i, " +
				"        λk:num. COND(k = d, σ, «leftLevel»(k, W).zero), " +
				"        d)"},
			{Name: "projection", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    godement_complex_map(R, " +
				"        C, " +
				"        X, " +
				"        P, " +
				"        a, " +
				"        F'', " +
				"        res'', " +
				"        W, " +
				"        p, " +
				"        λk:num. COND(k = d, σ, «middleLevel»(k, W).zero), " +
				"        d)"},
			{Name: "leftUnits", Text: "godement_unit(R, C, X, P, a, F', res')"},
			{Name: "middleUnits", Text: "godement_unit(R, C, X, P, a, F, res)"},
			{Name: "rightUnits", Text: "godement_unit(R, C, X, P, a, F'', res'')"},
			{Name: "leftDifferential", Text: "godement_differential(R, C, X, P, a, F', res')"},
			{Name: "leftGerms", Text: "site_cech_complex(R, C, «leftLevel»(0), «leftRestrictions»(0), S)"},
			{Name: "middleGerms", Text: "site_cech_complex(R, " +
				"    C, " +
				"    «middleLevel»(0), " +
				"    «godementRestriction»(0), " +
				"    S)"},
			{Name: "leftNextGerms", Text: "site_cech_complex(R, C, «leftLevel»(1), «leftRestrictions»(1), S)"},
			{Name: "middleNextGerms", Text: "site_cech_complex(R, " +
				"    C, " +
				"    «middleLevel»(1), " +
				"    «godementRestriction»(1), " +
				"    S)"},
			{Name: "globalLift", Text: "site_cech_augmentation(C, " +
				"    «middleLevel»(0), " +
				"    «godementRestriction»(0), " +
				"    S, " +
				"    u)"},
			{Name: "localLift", Text: "site_cech_map(C, «middleLevel»(0), S, «middleUnits», b)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, D]],
		resp *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, H]],
		l *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		x *Expr[H],
		S *Expr[Set[M]],
		u *Expr[targetTreeClass],
		s *Expr[treeClass],
		b *Arrow[augmentationCechTuple, E],
		c *Arrow[augmentationCechTuple, D],
		given Fact,
	) {
		type leftGermCochain = Fun[augmentationCechTuple, treeClass]
		type middleGermCochain = Fun[augmentationCechTuple, targetTreeClass]
		h := arg.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the short exact sequence",
			"the object",
			"the section of the quotient",
			"the covering family",
			"the Godement lift",
			"the Godement lift projects to the germs of the section",
			"the cycle of the kernel",
			"it pulls back the differential of the Godement lift",
			"the Čech lift",
			"the Čech lift projects to the restrictions of the section",
			"the Čech cocycle of the kernel",
			"it pulls back the coboundary of the Čech lift")
		points := arg.Simplified(site_points.ConservativePointsArePoints.Read(h[1]))
		arrows := arg.Have(
			"the covering family consists of morphisms",
			"S ⊆ C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"a member of a covering family is a morphism",
					By(h[3], h[5], e.Assume(), site.CoverageArrows.Read(h[0]).AsFact().At(U, S, f)))
			}))
		category := site.CoverageCategory.Read(h[0]).AsFact()
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		successor := arg.Have(
			"the successor of zero is one",
			"0 + 1 = 1",
			ByArith())
		rows := func(row Fact) []Fact {
			return arg.Conjuncts(
				arg.Unfolded(row, site.SiteShortExactDef),
				"the kernel sheaf",
				"the middle sheaf",
				"the quotient sheaf",
				"the inclusion",
				"the projection",
				"injectivity and exactness over each object",
				"local surjectivity")
		}
		row0 := arg.Conjuncts(
			GroupPremises(
				h[0],
				points,
				h[2],
				At(sheaf_cohomology.GodementDegreeRows, R, C, J, X, P, a, Fp, resp, F, res, L, l, i, p, zero)),
			"the Godement terms of degree zero are short exact",
			"so are their sections")[0]
		row1 := arg.Conjuncts(
			GroupPremises(
				h[0],
				points,
				h[2],
				At(sheaf_cohomology.GodementDegreeRows, R, C, J, X, P, a, Fp, resp, F, res, L, l, i, p, one)),
			"the Godement terms of degree one are short exact",
			"so are their sections")[0]
		ordinary, stage0, stage1 := rows(h[2]), rows(row0), rows(row1)
		F0, F1 := arg.Term("«leftLevel»(0)"), arg.Term("«leftLevel»(1)")
		K0, K1 := arg.Term("«middleLevel»(0)"), arg.Term("«middleLevel»(1)")
		fr0, fr1 := arg.Term("«leftRestrictions»(0)"), arg.Term("«leftRestrictions»(1)")
		kr0, kr1 := arg.Term("«godementRestriction»(0)"), arg.Term("«godementRestriction»(1)")
		i0, i1 := arg.Term("«inclusion»(0)"), arg.Term("«inclusion»(1)")
		dF, dK := arg.Term("«leftDifferential»(0)"), arg.Term("«godementDifferential»(0)")
		unitF, unitK := arg.Term("«leftUnits»"), arg.Term("«middleUnits»")
		preF := arg.Have(
			"the kernel is a presheaf of modules",
			"module_site_presheaf(R, C, F', res')",
			By(ordinary[0], site.ModuleSiteSheafDef.At(R, C, J, Fp, resp)))
		preK := arg.Have(
			"so is the middle term",
			"module_site_presheaf(R, C, F, res)",
			By(ordinary[1], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		preF0 := arg.Have(
			"the degree-zero Godement term of the kernel is a presheaf of modules",
			"module_site_presheaf(R, C, «leftLevel»(0), «leftRestrictions»(0))",
			By(stage0[0], At(site.ModuleSiteSheafDef, R, C, J, F0, fr0)))
		preK0 := arg.Have(
			"so is that of the middle term",
			"module_site_presheaf(R, C, «middleLevel»(0), «godementRestriction»(0))",
			By(stage0[1], At(site.ModuleSiteSheafDef, R, C, J, K0, kr0)))
		preF1 := arg.Have(
			"the degree-one Godement term of the kernel is a presheaf of modules",
			"module_site_presheaf(R, C, «leftLevel»(1), «leftRestrictions»(1))",
			By(stage1[0], At(site.ModuleSiteSheafDef, R, C, J, F1, fr1)))
		preK1 := arg.Have(
			"so is that of the middle term",
			"module_site_presheaf(R, C, «middleLevel»(1), «godementRestriction»(1))",
			By(stage1[1], At(site.ModuleSiteSheafDef, R, C, J, K1, kr1)))
		unitsF := arg.Have(
			"the units of the kernel are a map of presheaves",
			"site_sheaf_map(R, C, F', res', «leftLevel»(0), «leftRestrictions»(0), «leftUnits»)",
			By(h[0], points, preF, At(godement_terms.GodementUnitSheafMap, R, C, J, X, P, a, Fp, resp)))
		unitsK := arg.Have(
			"so are those of the middle term",
			"site_sheaf_map(R, C, F, res, «middleLevel»(0), «godementRestriction»(0), «middleUnits»)",
			By(h[0], points, preK, At(godement_terms.GodementUnitSheafMap, R, C, J, X, P, a, F, res)))
		dataF := arg.Conjuncts(
			GroupPremises(h[0], h[1], ordinary[0], At(firstCechAugmentationData, R, C, J, X, P, a, Fp, resp)),
			"the differentials of the kernel are maps of sheaves",
			"its units are a map of sheaves",
			"its units are one-to-one",
			"its units are onto the kernel of its first differential")
		dataK := arg.Conjuncts(
			GroupPremises(h[0], h[1], ordinary[1], At(firstCechAugmentationData, R, C, J, X, P, a, F, res)),
			"the differentials of the middle term are maps of sheaves",
			"its units are a map of sheaves",
			"its units are one-to-one",
			"its units are onto the kernel of its first differential")
		differentialF := arg.Simplified(dataF[0].At(zero), Fwd(successor))
		differentialK := arg.Simplified(dataK[0].At(zero), Fwd(successor))
		inclusionUnits := arg.Have(
			"the inclusion commutes with the units",
			Statement{
				Binders: "∀W:A. ∀y:D.",
				Hypotheses: []string{
					"W ∈ C.objects",
					"y ∈ F'(W).carrier",
				},
				Conclusion: "«inclusion»(0, W, «leftUnits»(W, y)) = «middleUnits»(W, i(W, y))",
			},
			Derive(func(c *Argument) {
				W, y := c.FixAs[A]("W"), c.FixAs[D]("y")
				in := c.Conjuncts(
					c.Assume(),
					"the object",
					"the section")
				c.Show(
					"the cochains of the inclusion carry the padded unit to the padded unit, read in degree zero",
					By(
						At(sheaf_cohomology.GodementZeroAugmentationMap, R, C, J, X, P, a, Fp, resp, F, res, i, W, y),
						h[0],
						points,
						preF,
						preK,
						ordinary[3],
						in[0],
						in[1]))
			}))

		globalCocycle := arg.Have(
			"the restrictions of the Godement lift are a 0-cocycle",
			"«globalLift» ∈ cocycles(«middleGerms», 0)",
			By(
				h[0],
				preK0,
				h[3],
				h[5],
				h[6],
				At(site.CoveringFamilyArrows, C, J, U, S),
				At(cech_complex.CechAugmentationCocycle, R, C, K0, kr0, U, S, u)))
		globalTerm := arg.Have(
			"so they are a 0-cochain",
			"«globalLift» ∈ «middleGerms».terms(0)",
			BySets(
				globalCocycle,
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, middleGermCochain]]("«middleGerms»"), zero)))
		unitsKCochains := arg.Have(
			"the units of the middle term act on Čech cochains",
			"cochain_map(R, "+
				"    site_cech_complex(R, C, F, res, S), "+
				"    «middleGerms», "+
				"    λn:num. site_cech_map(C, «middleLevel»(0), S, «middleUnits»))",
			By(preK, preK0, arrows, unitsK, At(cech_complex.CechCochainMap, R, C, F, res, K0, kr0, S, unitK)))
		unitsKLinear := arg.Have(
			"they are linear on 0-cochains",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F, res, S), 0), "+
				"    complex_module(«middleGerms», 0), "+
				"    site_cech_map(C, «middleLevel»(0), S, «middleUnits»))",
			By(cochain_complex.CochainMapHom.Read(unitsKCochains).AsFact().At(zero)))
		localTerm := arg.Have(
			"the units of the Čech lift are a 0-cochain",
			"«localLift» ∈ «middleGerms».terms(0)",
			By(
				h[10],
				module_homomorphism.HomIn.Read(unitsKLinear).AsFact().At(b),
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef))
		v, difference := arg.UnpackAs[leftGermCochain](
			GroupPremises(
				h[0],
				points,
				h[2],
				h[3],
				h[4],
				h[5],
				h[6],
				h[7],
				h[10],
				h[11],
				godementCechLiftsDiffer.At(R, C, J, X, P, a, Fp, resp, F, res, L, l, i, p, U, x, S, u, b)),
			"v")
		vTerm := arg.Have(
			"v is a 0-cochain of the kernel's germs",
			"v ∈ «leftGerms».terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(difference))

		// The Godement differential of v is the restrictions of s.
		dFCochains := arg.Have(
			"the differential of the kernel acts on Čech cochains",
			"cochain_map(R, "+
				"    «leftGerms», "+
				"    «leftNextGerms», "+
				"    λn:num. site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0)))",
			By(
				preF0,
				preF1,
				arrows,
				differentialF,
				At(cech_complex.CechCochainMap, R, C, F0, fr0, F1, fr1, S, dF)))
		dKCochains := arg.Have(
			"so does that of the middle term",
			"cochain_map(R, "+
				"    «middleGerms», "+
				"    «middleNextGerms», "+
				"    λn:num. site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0)))",
			By(
				preK0,
				preK1,
				arrows,
				differentialK,
				At(cech_complex.CechCochainMap, R, C, K0, kr0, K1, kr1, S, dK)))
		i1Cochains := arg.Have(
			"and the inclusion of degree one",
			"cochain_map(R, "+
				"    «leftNextGerms», "+
				"    «middleNextGerms», "+
				"    λn:num. site_cech_map(C, «middleLevel»(1), S, «inclusion»(1)))",
			By(preF1, preK1, arrows, stage1[3], At(cech_complex.CechCochainMap, R, C, F1, fr1, K1, kr1, S, i1)))
		linearF := arg.Have(
			"the differential of the kernel is linear on 0-cochains",
			"module_homomorphism(R, "+
				"    complex_module(«leftGerms», 0), "+
				"    complex_module(«leftNextGerms», 0), "+
				"    site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0)))",
			By(cochain_complex.CochainMapHom.Read(dFCochains).AsFact().At(zero)))
		linearK := arg.Have(
			"so is that of the middle term",
			"module_homomorphism(R, "+
				"    complex_module(«middleGerms», 0), "+
				"    complex_module(«middleNextGerms», 0), "+
				"    site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0)))",
			By(cochain_complex.CochainMapHom.Read(dKCochains).AsFact().At(zero)))
		linearI1 := arg.Have(
			"and the inclusion of degree one",
			"module_homomorphism(R, "+
				"    complex_module(«leftNextGerms», 0), "+
				"    complex_module(«middleNextGerms», 0), "+
				"    site_cech_map(C, «middleLevel»(1), S, «inclusion»(1)))",
			By(cochain_complex.CochainMapHom.Read(i1Cochains).AsFact().At(zero)))
		oneToOneInDegreeOne := arg.Have(
			"over the source of each tuple of degree zero the inclusion of degree one is one-to-one",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "injective_on(«leftLevel»(1, overlap_source(C, t)).carrier, " +
					"    «inclusion»(1, overlap_source(C, t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				c.Show(
					"the source of the tuple is an object",
					By(
						category,
						in,
						cech_complex.OverlapSourceObject.At(C, S, zero, t),
						stage1[5].At(c.TermAs[A]("overlap_source(C, t)"))))
			}))
		injectiveI1 := arg.Have(
			"the inclusion of degree one is one-to-one on 0-cochains",
			"injective_on(site_cech_terms(C, «leftLevel»(1), «leftRestrictions»(1), S, 0), "+
				"    site_cech_map(C, «middleLevel»(1), S, «inclusion»(1)))",
			By(oneToOneInDegreeOne, At(cech_complex.CechDegreeMapInjective, C, F1, fr1, K1, S, i1, zero)))
		viaD := arg.Have(
			"the differential of the restrictions of the Godement lift is the restrictions of its differential",
			"site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0), «globalLift») = "+
				"site_cech_augmentation(C, "+
				"    «middleLevel»(1), "+
				"    «godementRestriction»(1), "+
				"    S, "+
				"    «godementDifferential»(0, U, u))",
			By(
				h[0],
				preK0,
				preK1,
				differentialK,
				h[3],
				h[5],
				h[6],
				At(cech_complex.CechAugmentationNaturality, R, C, J, K0, kr0, K1, kr1, dK, U, S, u)))
		viaI := arg.Have(
			"the inclusion of the restrictions of s is the restrictions of its inclusion",
			"site_cech_map(C, "+
				"    «middleLevel»(1), "+
				"    S, "+
				"    «inclusion»(1), "+
				"    site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s)) = "+
				"site_cech_augmentation(C, «middleLevel»(1), «godementRestriction»(1), S, «inclusion»(1, U, s))",
			By(
				h[0],
				preF1,
				preK1,
				stage1[3],
				h[3],
				h[5],
				h[8],
				At(cech_complex.CechAugmentationNaturality, R, C, J, F1, fr1, K1, kr1, i1, U, S, s)))
		unitsKilled := arg.Have(
			"the differential kills the unit of each value of the Čech lift",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 0)",
				},
				Conclusion: "«godementDifferential»(0, overlap_source(C, t), «localLift»(t)) = " +
					"«middleLevel»(1, overlap_source(C, t)).zero",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				W := c.TermAs[A]("overlap_source(C, t)")
				object := c.Have(
					"the source of the tuple is an object",
					"overlap_source(C, t) ∈ C.objects",
					By(category, in, cech_complex.OverlapSourceObject.At(C, S, zero, t)))
				value := c.Have(
					"the value of the Čech lift there is a section",
					"b(t) ∈ F(overlap_source(C, t)).carrier",
					By(h[10], in, cech_complex.InSiteCechTerms.At(C, F, res, S, zero, b)))
				unitHom := c.Have(
					"the units there are linear",
					"module_homomorphism(R, "+
						"    F(overlap_source(C, t)), "+
						"    «middleLevel»(0, overlap_source(C, t)), "+
						"    «middleUnits»(overlap_source(C, t)))",
					By(object, site.SheafMapLinear.Read(unitsK).AsFact().At(W)))
				unitIn := c.Have(
					"its unit is a degree-zero class",
					"«middleUnits»(overlap_source(C, t), b(t)) ∈ «middleLevel»(0, overlap_source(C, t)).carrier",
					By(value, module_homomorphism.HomIn.Read(unitHom).AsFact().At(c.TermAs[E]("b(t)"))))
				degree := c.Have(
					"the tuple has degree zero",
					"fst(t) = 0",
					BySets(in, cech_complex.OverlapTuplesDef.At(C, S, zero)))
				fromSection := c.Have(
					"the unit comes from a section",
					"∃y:E. "+
						"    y ∈ F(overlap_source(C, t)).carrier ∧ "+
						"    «middleUnits»(overlap_source(C, t), y) = «middleUnits»(overlap_source(C, t), b(t))",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[E]("b(t)"))
						d.Show(
							"take the value of the Čech lift",
							By(value))
					}))
				c.Show(
					"a unit lies in the kernel of the first differential",
					Simp(Fwd(cech_complex.SiteCechMapDef), Fwd(degree), Fwd(in)),
					By(
						object,
						unitIn,
						fromSection,
						dataK[3].At(W, c.TermAs[targetTreeClass]("«middleUnits»(overlap_source(C, t), b(t))"))))
			}))
		localKilled := arg.Have(
			"so the differential kills the units of the Čech lift",
			"site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0), «localLift») = "+
				"«middleNextGerms».zero",
			By(
				preK0,
				preK1,
				differentialK,
				arrows,
				localTerm,
				unitsKilled,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef,
				At(cech_complex.CechMapZeroCochain, R, C, K0, kr0, K1, kr1, dK, S, zero, arg.Term("«localLift»"))))
		differentialSquare := arg.Have(
			"the inclusions commute with the differentials over every object",
			Statement{
				Binders: "∀W:A. ∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"σ ∈ «leftLevel»(0, W).carrier",
				},
				Conclusion: "«inclusion»(1, W, «leftDifferential»(0, W, σ)) = " +
					"«godementDifferential»(0, W, «inclusion»(0, W, σ))",
			},
			Derive(func(c *Argument) {
				W, sigma := c.FixAs[A]("W"), c.FixAs[treeClass]("σ")
				in := c.Conjuncts(
					c.Assume(),
					"the object",
					"the class")
				c.Show(
					"the cochains of the inclusion commute with the differentials",
					By(
						h[0],
						points,
						preF,
						preK,
						ordinary[3],
						in[0],
						in[1],
						successor,
						At(
							godement_coefficients.GodementClassCoefficientSquare,
							R,
							C,
							X,
							P,
							a,
							Fp,
							resp,
							F,
							res,
							i,
							J,
							zero,
							W,
							sigma)))
			}))
		commuteI := arg.Have(
			"the inclusions commute with the differentials on v",
			"site_cech_map(C, "+
				"    «middleLevel»(1), "+
				"    S, "+
				"    «inclusion»(1), "+
				"    site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0), v)) = "+
				"site_cech_map(C, "+
				"    «middleLevel»(1), "+
				"    S, "+
				"    «godementDifferential»(0), "+
				"    site_cech_map(C, «middleLevel»(0), S, «inclusion»(0), v))",
			By(
				category,
				arrows,
				differentialF,
				stage1[3],
				stage0[3],
				differentialK,
				difference,
				differentialSquare,
				At(
					first_cech_sequence.CechCoefficientSquare,
					R,
					C,
					S,
					zero,
					F0,
					fr0,
					F1,
					fr1,
					K0,
					kr0,
					K1,
					kr1,
					dF,
					i1,
					i0,
					dK,
					v)))
		restrictedCocycle := arg.Have(
			"the restrictions of s are a 0-cocycle of the kernel's degree-one term",
			"site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s) ∈ "+
				"cocycles(«leftNextGerms», 0)",
			By(
				h[0],
				preF1,
				h[3],
				h[5],
				h[8],
				At(site.CoveringFamilyArrows, C, J, U, S),
				At(cech_complex.CechAugmentationCocycle, R, C, F1, fr1, U, S, s)))
		restricted := arg.Have(
			"so they are a 0-cochain of it",
			"site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s) ∈ «leftNextGerms».terms(0)",
			BySets(
				restrictedCocycle,
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, leftGermCochain]]("«leftNextGerms»"), zero)))
		differentialOfVIn := arg.Have(
			"the Godement differential of v is a 0-cochain of the kernel's degree-one term",
			"site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0), v) ∈ "+
				"site_cech_terms(C, «leftLevel»(1), «leftRestrictions»(1), S, 0)",
			By(difference, module_homomorphism.HomIn.Read(linearF).AsFact().At(v)))
		liftedDifferential := arg.Have(
			"so the differential of the restrictions of the "+
				"Godement lift is the inclusion of the restrictions of s",
			"site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0), «globalLift») = "+
				"site_cech_map(C, "+
				"    «middleLevel»(1), "+
				"    S, "+
				"    «inclusion»(1), "+
				"    site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s))",
			viaI.Rw(),
			h[9].Rw(),
			By(viaD))
		differentialOfV := arg.Have(
			"the units of the Čech lift are killed by the differential, "+
				"so the Godement differential of v is the restrictions of s",
			"site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0), v) = "+
				"site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s)",
			By(
				linearK,
				linearI1,
				injectiveI1,
				differentialOfVIn,
				arg.Simplified(
					globalTerm,
					Fwd(cech_complex.SiteCechComplexDef),
					Fwd(chain_complex.ComplexTermsDef)),
				arg.Simplified(localTerm, Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
				arg.Simplified(
					restricted,
					Fwd(cech_complex.SiteCechComplexDef),
					Fwd(chain_complex.ComplexTermsDef)),
				difference,
				commuteI,
				liftedDifferential,
				localKilled,
				At(
					module_homomorphism.HomDifferenceThroughInjectiveRight,
					R,
					arg.Term("complex_module(«middleGerms», 0)"),
					arg.Term("complex_module(«leftNextGerms», 0)"),
					arg.Term("complex_module(«middleNextGerms», 0)"),
					arg.Term("site_cech_map(C, «middleLevel»(1), S, «godementDifferential»(0))"),
					arg.Term("site_cech_map(C, «middleLevel»(1), S, «inclusion»(1))"),
					arg.Term("site_cech_map(C, «leftLevel»(1), S, «leftDifferential»(0), v)"),
					arg.Term("«globalLift»"),
					arg.Term("«localLift»"),
					arg.Term("site_cech_augmentation(C, «leftLevel»(1), «leftRestrictions»(1), S, s)"))))
		// The negative Čech coboundary of v is the units of c.
		iCochains := arg.Have(
			"the inclusion of degree zero acts on Čech cochains",
			"cochain_map(R, "+
				"    «leftGerms», "+
				"    «middleGerms», "+
				"    λn:num. site_cech_map(C, «middleLevel»(0), S, «inclusion»(0)))",
			By(preF0, preK0, arrows, stage0[3], At(cech_complex.CechCochainMap, R, C, F0, fr0, K0, kr0, S, i0)))
		unitsFCochains := arg.Have(
			"so do the units of the kernel",
			"cochain_map(R, "+
				"    site_cech_complex(R, C, F', res', S), "+
				"    «leftGerms», "+
				"    λn:num. site_cech_map(C, «leftLevel»(0), S, «leftUnits»))",
			By(preF, preF0, arrows, unitsF, At(cech_complex.CechCochainMap, R, C, Fp, resp, F0, fr0, S, unitF)))
		leftComplex := arg.Have(
			"the Čech cochains of the kernel's germs form a complex",
			"cochain_complex(R, «leftGerms»)",
			By(preF0, arrows, At(cech_complex.SiteCechComplex, R, C, F0, fr0, S)))
		middleComplex := arg.Have(
			"so do those of the middle term's germs",
			"cochain_complex(R, «middleGerms»)",
			By(preK0, arrows, At(cech_complex.SiteCechComplex, R, C, K0, kr0, S)))
		coboundaryK := arg.Have(
			"the Čech coboundary of the middle term's germs is linear on 0-cochains",
			"module_homomorphism(R, "+
				"    complex_module(«middleGerms», 0), "+
				"    complex_module(«middleGerms», 1), "+
				"    «middleGerms».d(0))",
			By(successor, cochain_complex.CochainCoboundaryHom.Read(middleComplex).AsFact().At(zero)))
		linearI0 := arg.Have(
			"the inclusion of degree zero is linear on 1-cochains",
			"module_homomorphism(R, "+
				"    complex_module(«leftGerms», 1), "+
				"    complex_module(«middleGerms», 1), "+
				"    site_cech_map(C, «middleLevel»(0), S, «inclusion»(0)))",
			By(cochain_complex.CochainMapHom.Read(iCochains).AsFact().At(one)))
		oneToOneInDegreeZero := arg.Have(
			"over the source of each tuple of degree one the inclusion of degree zero is one-to-one",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 1)",
				},
				Conclusion: "injective_on(«leftLevel»(0, overlap_source(C, t)).carrier, " +
					"    «inclusion»(0, overlap_source(C, t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[augmentationCechTuple]("t")
				in := c.Assume()
				c.Show(
					"the source of the tuple is an object",
					By(
						category,
						in,
						cech_complex.OverlapSourceObject.At(C, S, one, t),
						stage0[5].At(c.TermAs[A]("overlap_source(C, t)"))))
			}))
		injectiveI0 := arg.Have(
			"and one-to-one on them",
			"injective_on(complex_module(«leftGerms», 1).carrier, "+
				"    site_cech_map(C, «middleLevel»(0), S, «inclusion»(0)))",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(cech_complex.SiteCechComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			By(oneToOneInDegreeZero, At(cech_complex.CechDegreeMapInjective, C, F0, fr0, K0, S, i0, one)))
		cocycleTerm := arg.Have(
			"the Čech cocycle is a 1-cochain",
			"c ∈ site_cech_complex(R, C, F', res', S).terms(1)",
			BySets(
				h[12],
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, Fun[augmentationCechTuple, D]]](
						"site_cech_complex(R, C, F', res', S)"),
					one)))
		unitsFLinear := arg.Have(
			"the units of the kernel are linear on 1-cochains",
			"module_homomorphism(R, "+
				"    complex_module(site_cech_complex(R, C, F', res', S), 1), "+
				"    complex_module(«leftGerms», 1), "+
				"    site_cech_map(C, «leftLevel»(0), S, «leftUnits»))",
			By(cochain_complex.CochainMapHom.Read(unitsFCochains).AsFact().At(one)))
		unitsOfC := arg.Have(
			"the units of the Čech cocycle are a 1-cochain of the kernel's germs",
			"site_cech_map(C, «leftLevel»(0), S, «leftUnits», c) ∈ complex_module(«leftGerms», 1).carrier",
			By(
				cocycleTerm,
				module_homomorphism.HomIn.Read(unitsFLinear).AsFact().At(c),
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef))
		globalKilled := arg.Have(
			"the coboundary of the restrictions of the Godement lift is zero",
			"«middleGerms».d(0, «globalLift») = «middleGerms».zero",
			BySets(
				globalCocycle,
				cochain_complex.CocyclesDef.At(
					arg.TermAs[chain_complex.ComplexOps[B, middleGermCochain]]("«middleGerms»"), zero)))
		unitsSquare := arg.Have(
			"including the units of the Čech cocycle gives the units of its inclusion",
			"site_cech_map(C, "+
				"    «middleLevel»(0), "+
				"    S, "+
				"    «inclusion»(0), "+
				"    site_cech_map(C, «leftLevel»(0), S, «leftUnits», c)) = "+
				"site_cech_map(C, «middleLevel»(0), S, «middleUnits», site_cech_map(C, F, S, i, c))",
			By(
				category,
				arrows,
				unitsF,
				stage0[3],
				ordinary[3],
				unitsK,
				arg.Simplified(
					cocycleTerm,
					Fwd(cech_complex.SiteCechComplexDef),
					Fwd(chain_complex.ComplexTermsDef)),
				inclusionUnits,
				At(
					first_cech_sequence.CechCoefficientSquare,
					R,
					C,
					S,
					one,
					Fp,
					resp,
					F0,
					fr0,
					F,
					res,
					K0,
					kr0,
					unitF,
					i0,
					i,
					unitK,
					c)))
		localCoboundary := arg.Have(
			"the coboundary of the units of the Čech lift is the inclusion of the units of c",
			"«middleGerms».d(0, «localLift») = "+
				"site_cech_map(C, "+
				"    «middleLevel»(0), "+
				"    S, "+
				"    «inclusion»(0), "+
				"    site_cech_map(C, «leftLevel»(0), S, «leftUnits», c))",
			By(
				h[10],
				h[13],
				unitsSquare,
				cech_complex.SiteCechComplexDef,
				chain_complex.ComplexTermsDef,
				cochain_complex.CochainMapSquare.Read(unitsKCochains).AsFact().At(zero, b)))
		vCoboundary := arg.Have(
			"the Čech coboundary of v is a 1-cochain of the kernel's germs",
			"«leftGerms».d(0, v) ∈ «leftGerms».terms(1)",
			By(vTerm, successor, At(cochain_complex.CochainCoboundaryIn.Read(leftComplex), zero, v)))
		commuteD := arg.Have(
			"the inclusion commutes with the Čech coboundary of v",
			"site_cech_map(C, «middleLevel»(0), S, «inclusion»(0), «leftGerms».d(0, v)) = "+
				"«middleGerms».d(0, site_cech_map(C, «middleLevel»(0), S, «inclusion»(0), v))",
			By(vTerm, cochain_complex.CochainMapSquare.Read(iCochains).AsFact().At(zero, v)))
		unitsOfV := arg.Have(
			"the restrictions of the Godement lift are a cocycle, "+
				"so the units of c are the negative Čech coboundary of v",
			"site_cech_map(C, «leftLevel»(0), S, «leftUnits», c) = «leftGerms».neg(«leftGerms».d(0, v))",
			By(
				coboundaryK,
				linearI0,
				injectiveI0,
				vTerm,
				globalTerm,
				localTerm,
				unitsOfC,
				difference,
				commuteD,
				globalKilled,
				localCoboundary,
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				module_record.ModAddDef,
				module_record.ModNegDef,
				module_record.ModZeroDef,
				vCoboundary,
				At(
					module_homomorphism.HomDifferenceThroughInjectiveLeft,
					R,
					arg.Term("complex_module(«middleGerms», 0)"),
					arg.Term("complex_module(«leftGerms», 1)"),
					arg.Term("complex_module(«middleGerms», 1)"),
					arg.Term("«middleGerms».d(0)"),
					arg.Term("site_cech_map(C, «middleLevel»(0), S, «inclusion»(0))"),
					arg.Term("«leftGerms».d(0, v)"),
					arg.Term("«globalLift»"),
					arg.Term("«localLift»"),
					arg.Term("site_cech_map(C, «leftLevel»(0), S, «leftUnits», c)"))))
		arg.Take(v)
		arg.Show(
			"v is the 0-cochain",
			By(vTerm, differentialOfV, unitsOfV))
	}),
})}
