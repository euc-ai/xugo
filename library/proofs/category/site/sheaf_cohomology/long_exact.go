// A short exact sequence of sheaves gives a short exact sequence of the
// complexes of sections of the Godement resolutions: the levels of the
// resolution are identified with families of germs, whose rows are short
// exact, and the rows of all degrees assemble (SheafCohomologyLongExact).

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementDegreeRows proves exactness of every degree by applying families of germs to the previous short exact sheaf row.
var GodementDegreeRows = godementDegreeRowsThm{family.Add(registry.ProofEntry{
	Name: "GodementDegreeRows",
	Key:  "prop_31878036026a421e",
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
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
		},
		Conclusion: "site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    «leftLevel»(n), " +
			"    «leftRestrictions»(n), " +
			"    «middleLevel»(n), " +
			"    «godementRestriction»(n), " +
			"    «rightLevel»(n), " +
			"    «rightRestrictions»(n), " +
			"    «inclDegree»(n), " +
			"    «projDegree»(n)) ∧ " +
			"(∀W:A. " +
			"    W ∈ C.objects ⇒ " +
			"    short_exact_modules(R, " +
			"        «leftLevel»(n, W), " +
			"        «middleLevel»(n, W), " +
			"        «rightLevel»(n, W), " +
			"        «inclDegree»(n, W), " +
			"        «projDegree»(n, W)))",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftRestrictions", Text: "godement_restriction(R, C, X, P, a, F', res')"},
			{Name: "leftComplex", Text: "godement_complex(R, C, X, P, a, F', res')"},
			{Name: "leftBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F', res')"},
			{Name: "leftStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «leftLevel»(n), «leftRestrictions»(n))"},
			{Name: "leftBaseFamilies", Text: "godement_sheaf(C, X, P, a, F', res')"},
			{Name: "leftStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «leftLevel»(n), " +
				"    «leftRestrictions»(n))"},
			{Name: "leftBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F'(V).carrier, " +
				"        res', " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "leftBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«leftBaseGerm»(τ, q):set(prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ σ}, " +
				"        «leftBaseFactors»(q).zero)"},
			{Name: "leftStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «leftLevel»(n, V).carrier, " +
				"        «leftRestrictions»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F', " +
				"            res', " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "leftStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«leftStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ σ}, " +
				"        «leftStageFactors»(q).zero)"},
			{Name: "leftPack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λk:num. " +
				"    COND(k = d, σ, «leftLevel»(k, W).zero)"},
			{Name: "middleLevel", Text: "λd:num. godement_module(R, C, X, P, a, F, res, d)"},
			{Name: "middleComplex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "middleBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "middleStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «middleLevel»(n), «godementRestriction»(n))"},
			{Name: "middleBaseFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "middleStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «middleLevel»(n), " +
				"    «godementRestriction»(n))"},
			{Name: "middleBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F(V).carrier, " +
				"        res, " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "middleBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«middleBaseGerm»(τ, q):set(prod(A, prod(Z, E))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"            τ ∈ σ}, " +
				"        «middleBaseFactors»(q).zero)"},
			{Name: "middleStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «middleLevel»(n, V).carrier, " +
				"        «godementRestriction»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F, " +
				"            res, " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "middleStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«middleStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"            τ ∈ σ}, " +
				"        «middleStageFactors»(q).zero)"},
			{Name: "middlePack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λk:num. " +
				"    COND(k = d, σ, «middleLevel»(k, W).zero)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "rightRestrictions", Text: "godement_restriction(R, C, X, P, a, F'', res'')"},
			{Name: "rightComplex", Text: "godement_complex(R, C, X, P, a, F'', res'')"},
			{Name: "rightBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F'', res'')"},
			{Name: "rightStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «rightLevel»(n), «rightRestrictions»(n))"},
			{Name: "rightBaseFamilies", Text: "godement_sheaf(C, X, P, a, F'', res'')"},
			{Name: "rightStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «rightLevel»(n), " +
				"    «rightRestrictions»(n))"},
			{Name: "rightBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F''(V).carrier, " +
				"        res'', " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "rightBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«rightBaseGerm»(τ, q):set(prod(A, prod(Z, H))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)) | " +
				"            τ ∈ σ}, " +
				"        «rightBaseFactors»(q).zero)"},
			{Name: "rightStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «rightLevel»(n, V).carrier, " +
				"        «rightRestrictions»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F'', " +
				"            res'', " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "rightStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«rightStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)) | " +
				"            τ ∈ σ}, " +
				"        «rightStageFactors»(q).zero)"},
			{Name: "rightPack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λk:num. " +
				"    COND(k = d, σ, «rightLevel»(k, W).zero)"},
			{Name: "inclDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, C, X, P, a, F, res, W, i, «leftPack»(d, W, σ), d)"},
			{Name: "inclCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F, res, W, i)"},
			{Name: "inclBaseStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λV:A. F(V).carrier, res, i)"},
			{Name: "inclStageStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «middleLevel»(n, V).carrier, " +
				"        «godementRestriction»(n), " +
				"        «inclDegree»(n))"},
			{Name: "inclBaseProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «middleBaseFactors», «inclBaseStalk»)"},
			{Name: "inclStageProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «middleStageFactors», «inclStageStalk»)"},
			{Name: "projDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    godement_complex_map(R, C, X, P, a, F'', res'', W, p, «middlePack»(d, W, σ), d)"},
			{Name: "projCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F'', res'', W, p)"},
			{Name: "projBaseStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λV:A. F''(V).carrier, res'', p)"},
			{Name: "projStageStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «rightLevel»(n, V).carrier, " +
				"        «rightRestrictions»(n), " +
				"        «projDegree»(n))"},
			{Name: "projBaseProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «rightBaseFactors», «projBaseStalk»)"},
			{Name: "projStageProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «rightStageFactors», «projStageStalk»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDouble *Arrow[A, ModuleOps[B, H]],
		resDouble *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		n *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"coverage",
			"each index is a point",
			"short exact sheaf row")
		original := b.Conjuncts(
			b.Unfolded(h[2], site.SiteShortExactDef),
			"left sheaf",
			"middle sheaf",
			"right sheaf",
			"inclusion of sheaves",
			"projection of sheaves",
			"left exact sections",
			"locally onto quotient")
		leftPre := b.Have(
			"the left sheaf is a presheaf",
			"module_site_presheaf(R,C,F',res')",
			By(original[0], site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime)))
		middlePre := b.Have(
			"the middle sheaf is a presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(original[1], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		rightPre := b.Have(
			"the right sheaf is a presheaf",
			"module_site_presheaf(R,C,F'',res'')",
			By(original[2], site.ModuleSiteSheafDef.At(R, C, J, FDouble, resDouble)))
		siteCategory := b.Have(
			"the coverage has its category",
			"category(C)",
			By(h[0], site.CoverageDef.At(C, J)))
		points := h[1]
		sheaves := b.Have(
			"in every degree the three terms are sheaves",
			"∀d:num. "+
				"    module_site_sheaf(R,C,J,«leftLevel»(d),«leftRestrictions»(d)) ∧ "+
				"    module_site_sheaf(R,C,J,«middleLevel»(d),«godementRestriction»(d)) ∧ "+
				"    module_site_sheaf(R,C,J,«rightLevel»(d),«rightRestrictions»(d))",
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				c.Show(
					"the resolutions of the three sheaves have sheaves as terms",
					By(
						h[0],
						h[1],
						leftPre,
						middlePre,
						rightPre,
						original[3],
						original[4],
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							FPrime,
							resPrime,
							F,
							res,
							i,
							J,
							d),
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							F,
							res,
							FDouble,
							resDouble,
							p,
							J,
							d)))
			}))
		maps := b.Have(
			"in every degree the two maps the coefficient maps induce are maps of sheaves",
			"∀d:num. "+
				"    site_sheaf_map( "+
				"        R,C,«leftLevel»(d),«leftRestrictions»(d),«middleLevel»(d),«godementRestriction»(d),«inclDegree»( "+
				"            d)) ∧ "+
				"    site_sheaf_map( "+
				"        R,C,«middleLevel»(d),«godementRestriction»(d),«rightLevel»(d),«rightRestrictions»(d),«projDegree»( "+
				"            d))",
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				c.Show(
					"the coefficient maps act on the resolutions as maps of sheaves",
					By(
						h[0],
						h[1],
						leftPre,
						middlePre,
						rightPre,
						original[3],
						original[4],
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							FPrime,
							resPrime,
							F,
							res,
							i,
							J,
							d),
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							F,
							res,
							FDouble,
							resDouble,
							p,
							J,
							d)))
			}))
		linear := b.Have(
			"in every degree the two maps are linear over each object",
			Statement{
				Binders: "∀d:num. ∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «leftLevel»(d, W), " +
					"    «middleLevel»(d, W), " +
					"    «inclDegree»(d, W)) ∧ " +
					"module_homomorphism(R, «middleLevel»(d, W), «rightLevel»(d, W), «projDegree»(d, W))",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				c.Show(
					"the coefficient maps are linear on the sections of the resolutions",
					By(
						h[0],
						h[1],
						leftPre,
						middlePre,
						rightPre,
						original[3],
						original[4],
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							FPrime,
							resPrime,
							F,
							res,
							i,
							J,
							d),
						At(
							godement_coefficients.GodementCoefficientResolution,
							R,
							C,
							X,
							P,
							a,
							F,
							res,
							FDouble,
							resDouble,
							p,
							J,
							d)))
			}))
		sectionwise := b.Have(
			"a degree short exact over every object is a short exact sequence of sheaves",
			Statement{
				Binders: "∀d:num.",
				Hypotheses: []string{
					"∀W:A. " +
						"    W∈C.objects ⇒ " +
						"    short_exact_modules( " +
						"        R,«leftLevel»(d,W),«middleLevel»(d,W),«rightLevel»(d,W),«inclDegree»(d,W),«projDegree»( " +
						"            d,W))",
				},
				Conclusion: "site_short_exact( " +
					"    R,C,J,«leftLevel»(d),«leftRestrictions»(d),«middleLevel»(d),«godementRestriction»(d),«rightLevel»(d),«rightRestrictions»(d),«inclDegree»(d),«projDegree»( " +
					"        d))",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[Nat]("d")
				objectwise := c.Assume()
				c.Show(
					"the rows over the objects are short exact and the maps are maps of sheaves",
					By(
						h[0],
						sheaves.At(d),
						maps.At(d),
						objectwise,
						At(site.SectionwiseShortExact, R, C, J, c.Term("«leftLevel»(d)"), c.Term("«leftRestrictions»(d)"),
							c.Term("«middleLevel»(d)"), c.Term("«godementRestriction»(d)"), c.Term("«rightLevel»(d)"),
							c.Term("«rightRestrictions»(d)"), c.Term("«inclDegree»(d)"), c.Term("«projDegree»(d)"))))
			}))

		b.Induct(n)
		b.Base(
			"degree zero is the objectwise product of the original stalk rows",
			func(c *Argument) {
				zero := c.TermAs[Nat]("0")
				objectwise := c.Have(
					"the degree-zero sequence is short exact over each object",
					Statement{
						Binders: "∀W:A.",
						Hypotheses: []string{
							"W ∈ C.objects",
						},
						Conclusion: "short_exact_modules(R, " +
							"    «leftLevel»(0, W), " +
							"    «middleLevel»(0, W), " +
							"    «rightLevel»(0, W), " +
							"    «inclDegree»(0, W), " +
							"    «projDegree»(0, W))",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						in := d.Assume()
						degreeZeroMaps := d.Conjuncts(
							GroupPremises(in, linear.At(zero, W)),
							"the inclusion is linear over W",
							"the projection is linear over W")
						bottom := d.Have(
							"products of the stalk rows form a short exact sequence",
							"short_exact_modules( "+
								"    R,«leftBaseFamilies»(W),«middleBaseFamilies»(W),«rightBaseFamilies»(W),«inclBaseProduct»(W),«projBaseProduct»( "+
								"        W))",
							By(
								h[0],
								h[1],
								h[2],
								At(
									godement_germ_families.GodementFamiliesShortExact,
									R,
									C,
									J,
									X,
									P,
									a,
									FPrime,
									resPrime,
									F,
									res,
									FDouble,
									resDouble,
									i,
									p,
									W)))
						leftIso := d.Have(
							"the left term identifies with its germs",
							"module_isomorphism(R,«leftLevel»(0,W),«leftBaseFamilies»(W),«leftBaseCoordinates»(W))",
							By(
								in,
								siteCategory,
								points,
								leftPre,
								At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, FPrime, resPrime, W)))
						middleIso := d.Have(
							"the middle term identifies with its germs",
							"module_isomorphism(R,«middleLevel»(0,W),«middleBaseFamilies»(W),«middleBaseCoordinates»(W))",
							By(
								in,
								siteCategory,
								points,
								middlePre,
								At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, F, res, W)))
						rightIso := d.Have(
							"the right term identifies with its germs",
							"module_isomorphism(R,«rightLevel»(0,W),«rightBaseFamilies»(W),«rightBaseCoordinates»(W))",
							By(
								in,
								siteCategory,
								points,
								rightPre,
								At(godement_terms.GodementZeroIdentification, R, C, J, X, P, a, FDouble, resDouble, W)))
						leftSquare := d.Have(
							"the inclusion is read by the stalk inclusion",
							Statement{
								Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"s ∈ «leftLevel»(0, W).carrier",
								},
								Conclusion: "«middleBaseCoordinates»(W, «inclDegree»(0, W, s)) = " +
									"«inclBaseProduct»(W, «leftBaseCoordinates»(W, s))",
							},
							Derive(func(e *Argument) {
								s := e.FixAs[treeClass]("s")
								sIn := e.Assume()
								inclusion := degreeZeroMaps[0]
								t, tIn := e.ObtainAs[germTree](
									"take a representative of s",
									"∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). t ∈ s",
									By(
										sIn,
										points,
										leftPre,
										middlePre,
										original[3],
										inclusion,
										At(
											godement_coefficients.GodementMappedRepresentatives,
											R,
											C,
											X,
											P,
											a,
											FPrime,
											resPrime,
											F,
											res,
											i,
											J,
											zero,
											W,
											s)))
								e.Show(
									"the inclusion takes s to the class of its included representative, read on leaf germs",
									By(
										sIn,
										tIn,
										in,
										siteCategory,
										points,
										leftPre,
										middlePre,
										original[3],
										module_homomorphism.HomIn.Read(inclusion).AsFact().At(s),
										module_homomorphism.HomTarget.Read(inclusion),
										At(
											godement_coefficients.GodementCoefficientLeafValues,
											R,
											C,
											X,
											P,
											a,
											FPrime,
											resPrime,
											F,
											res,
											i,
											J,
											W,
											s,
											t),
										At(
											godement_coefficients.GodementCoefficientClass,
											R,
											C,
											X,
											P,
											a,
											FPrime,
											resPrime,
											F,
											res,
											i,
											zero,
											W,
											s,
											t)))
							}))
						rightSquare := d.Have(
							"the projection is read by the stalk projection",
							Statement{
								Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
								Hypotheses: []string{
									"s ∈ «middleLevel»(0, W).carrier",
								},
								Conclusion: "«rightBaseCoordinates»(W, «projDegree»(0, W, s)) = " +
									"«projBaseProduct»(W, «middleBaseCoordinates»(W, s))",
							},
							Derive(func(e *Argument) {
								s := e.FixAs[targetTreeClass]("s")
								sIn := e.Assume()
								projection := degreeZeroMaps[1]
								t, tIn := e.ObtainAs[targetGermTree](
									"take a representative of s",
									"∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). t ∈ s",
									By(
										sIn,
										points,
										middlePre,
										rightPre,
										original[4],
										projection,
										At(
											godement_coefficients.GodementMappedRepresentatives,
											R,
											C,
											X,
											P,
											a,
											F,
											res,
											FDouble,
											resDouble,
											p,
											J,
											zero,
											W,
											s)))
								e.Show(
									"the projection takes s to the class of its projected representative, read on leaf germs",
									By(
										sIn,
										tIn,
										in,
										siteCategory,
										points,
										middlePre,
										rightPre,
										original[4],
										module_homomorphism.HomIn.Read(projection).AsFact().At(s),
										module_homomorphism.HomTarget.Read(projection),
										At(
											godement_coefficients.GodementCoefficientLeafValues,
											R,
											C,
											X,
											P,
											a,
											F,
											res,
											FDouble,
											resDouble,
											p,
											J,
											W,
											s,
											t),
										At(
											godement_coefficients.GodementCoefficientClass,
											R,
											C,
											X,
											P,
											a,
											F,
											res,
											FDouble,
											resDouble,
											p,
											zero,
											W,
											s,
											t)))
							}))
						d.Show(
							"carry exactness back through the degree-zero coordinates",
							By(
								in,
								linear.At(zero, W),
								bottom,
								leftIso,
								middleIso,
								rightIso,
								leftSquare,
								rightSquare,
								At(
									module_homomorphism.ShortExactIsomorphism,
									R,
									d.Term("«leftLevel»(0,W)"),
									d.Term("«middleLevel»(0,W)"),
									d.Term("«rightLevel»(0,W)"),
									d.Term("«leftBaseFamilies»(W)"),
									d.Term("«middleBaseFamilies»(W)"),
									d.Term("«rightBaseFamilies»(W)"),
									d.Term("«inclDegree»(0,W)"),
									d.Term("«projDegree»(0,W)"),
									d.Term("«inclBaseProduct»(W)"),
									d.Term("«projBaseProduct»(W)"),
									d.Term("«leftBaseCoordinates»(W)"),
									d.Term("«middleBaseCoordinates»(W)"),
									d.Term("«rightBaseCoordinates»(W)"))))
					}))
				c.Show(
					"so degree zero is short exact over every object and as a row of sheaves",
					By(sectionwise.At(zero), objectwise))
			})
		b.Step(
			"the successor degree is the product of the preceding degree stalks",
			func(c *Argument, previous Fact) {
				c.Do(Simp(Fwd(nat_arith.Add1)))
				prev := c.Have(
					"the preceding terms form a short exact sequence of sheaves",
					"site_short_exact( "+
						"    R,C,J,«leftLevel»(n),«leftRestrictions»(n),«middleLevel»(n),«godementRestriction»(n),«rightLevel»(n),«rightRestrictions»(n),«inclDegree»(n),«projDegree»( "+
						"        n))",
					By(previous))
				prevL, prevM, prevN :=
					c.Term("«leftLevel»(n)"), c.Term("«middleLevel»(n)"), c.Term("«rightLevel»(n)")
				prevLR, prevMR, prevNR :=
					c.Term("«leftRestrictions»(n)"),
					c.Term("«godementRestriction»(n)"),
					c.Term("«rightRestrictions»(n)")
				prevI, prevP := c.Term("«inclDegree»(n)"), c.Term("«projDegree»(n)")
				prevParts := c.Conjuncts(
					c.Unfolded(prev, site.SiteShortExactDef),
					"preceding left sheaf",
					"preceding middle sheaf",
					"preceding right sheaf",
					"preceding inclusion",
					"preceding projection",
					"preceding left exactness",
					"preceding local surjectivity")
				prevPre := c.Have(
					"the preceding terms are presheaves of modules",
					"module_site_presheaf(R,C,«leftLevel»(n),«leftRestrictions»(n)) ∧ "+
						"module_site_presheaf(R,C,«middleLevel»(n),«godementRestriction»(n)) ∧ "+
						"module_site_presheaf(R,C,«rightLevel»(n),«rightRestrictions»(n))",
					By(
						prevParts[0],
						prevParts[1],
						prevParts[2],
						At(site.ModuleSiteSheafDef, R, C, J, prevL, prevLR),
						At(site.ModuleSiteSheafDef, R, C, J, prevM, prevMR),
						At(site.ModuleSiteSheafDef, R, C, J, prevN, prevNR)))
				next := c.TermAs[Nat]("n+1")
				objectwise := c.Have(
					"the successor degree is short exact over every object",
					Statement{
						Binders: "∀W:A.",
						Hypotheses: []string{
							"W ∈ C.objects",
						},
						Conclusion: "short_exact_modules(R, " +
							"    «leftLevel»(n + 1, W), " +
							"    «middleLevel»(n + 1, W), " +
							"    «rightLevel»(n + 1, W), " +
							"    «inclDegree»(n + 1, W), " +
							"    «projDegree»(n + 1, W))",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						in := d.Assume()
						bottom := d.Have(
							"the product of the preceding stalk rows is short exact",
							"short_exact_modules( "+
								"    R,«leftStageFamilies»(W),«middleStageFamilies»(W),«rightStageFamilies»(W),«inclStageProduct»(W),«projStageProduct»( "+
								"        W))",
							By(
								h[0],
								h[1],
								prev,
								At(
									godement_germ_families.GodementFamiliesShortExact,
									R,
									C,
									J,
									X,
									P,
									a,
									prevL,
									prevLR,
									prevM,
									prevMR,
									prevN,
									prevNR,
									prevI,
									prevP,
									W)))
						rowMaps := d.Conjuncts(
							GroupPremises(in, linear.At(next, W)),
							"the inclusion of the successor degree is linear at W",
							"the projection of the successor degree is linear at W")
						leftIso := d.Have(
							"the left successor coordinate map is an isomorphism",
							"module_isomorphism(R,«leftLevel»(n+1,W),«leftStageFamilies»(W),«leftStageCoordinates»(W))",
							By(
								in,
								h[0],
								h[1],
								leftPre,
								At(godement_terms.GodementSuccessorGerms, R, C, J, X, P, a, FPrime, resPrime, d.TermAs[Nat]("n"))))
						middleIso := d.Have(
							"the middle successor coordinate map is an isomorphism",
							"module_isomorphism(R,«middleLevel»(n+1,W),«middleStageFamilies»(W),«middleStageCoordinates»(W))",
							By(
								in,
								h[0],
								h[1],
								middlePre,
								At(godement_terms.GodementSuccessorGerms, R, C, J, X, P, a, F, res, d.TermAs[Nat]("n"))))
						rightIso := d.Have(
							"the right successor coordinate map is an isomorphism",
							"module_isomorphism(R,«rightLevel»(n+1,W),«rightStageFamilies»(W),«rightStageCoordinates»(W))",
							By(
								in,
								h[0],
								h[1],
								rightPre,
								At(
									godement_terms.GodementSuccessorGerms, R, C, J, X, P, a, FDouble, resDouble, d.TermAs[Nat]("n"))))
						before := d.TermAs[Nat]("n")
						leftSquare := d.Have(
							"the successor inclusion is read stalkwise in the preceding degree",
							Statement{
								Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"s ∈ «leftLevel»(n + 1, W).carrier",
								},
								Conclusion: "«middleStageCoordinates»(W, «inclDegree»(n + 1, W, s)) = " +
									"«inclStageProduct»(W, «leftStageCoordinates»(W, s))",
							},
							Derive(func(e *Argument) {
								s := e.FixAs[treeClass]("s")
								sIn := e.Assume()
								sourceIn := e.Have(
									"the coordinates of s lie in the families of germs",
									"«leftStageCoordinates»(W,s)∈«leftStageFamilies»(W).carrier",
									By(
										sIn,
										leftIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(module_homomorphism.HomIn, R, e.Term("«leftLevel»(n+1,W)"), e.Term("«leftStageFamilies»(W)"),
											e.Term("«leftStageCoordinates»(W)"), s)))
								image := e.Have(
									"the image of s lies in the next term",
									"«inclDegree»(n+1,W,s)∈«middleLevel»(n+1,W).carrier",
									By(sIn, module_homomorphism.HomIn.Read(rowMaps[0]).AsFact().At(s)))
								targetIn := e.Have(
									"the coordinates of the image lie in the families of germs",
									"«middleStageCoordinates»(W,«inclDegree»(n+1,W,s))∈«middleStageFamilies»(W).carrier",
									By(
										image,
										middleIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(module_homomorphism.HomIn, R, e.Term("«middleLevel»(n+1,W)"), e.Term("«middleStageFamilies»(W)"),
											e.Term("«middleStageCoordinates»(W)"), e.Term("«inclDegree»(n+1,W,s)"))))
								e.Show(
									"read the inclusion on subtree germs",
									By(
										sIn,
										in,
										points,
										leftPre,
										middlePre,
										original[3],
										prevPre,
										prevParts[3],
										linear.At(next, W),
										sourceIn,
										targetIn,
										At(
											godement_coefficients.GodementCoefficientSubtrees,
											R,
											C,
											X,
											P,
											a,
											FPrime,
											resPrime,
											F,
											res,
											i,
											J,
											before,
											W,
											s)))
							}))
						rightSquare := d.Have(
							"the successor projection is read stalkwise in the preceding degree",
							Statement{
								Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
								Hypotheses: []string{
									"s ∈ «middleLevel»(n + 1, W).carrier",
								},
								Conclusion: "«rightStageCoordinates»(W, «projDegree»(n + 1, W, s)) = " +
									"«projStageProduct»(W, «middleStageCoordinates»(W, s))",
							},
							Derive(func(e *Argument) {
								s := e.FixAs[targetTreeClass]("s")
								sIn := e.Assume()
								sourceIn := e.Have(
									"the coordinates of s lie in the families of germs",
									"«middleStageCoordinates»(W,s)∈«middleStageFamilies»(W).carrier",
									By(
										sIn,
										middleIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(module_homomorphism.HomIn, R, e.Term("«middleLevel»(n+1,W)"), e.Term("«middleStageFamilies»(W)"),
											e.Term("«middleStageCoordinates»(W)"), s)))
								image := e.Have(
									"the image of s lies in the next term",
									"«projDegree»(n+1,W,s)∈«rightLevel»(n+1,W).carrier",
									By(sIn, module_homomorphism.HomIn.Read(rowMaps[1]).AsFact().At(s)))
								targetIn := e.Have(
									"the coordinates of the image lie in the families of germs",
									"«rightStageCoordinates»(W,«projDegree»(n+1,W,s))∈«rightStageFamilies»(W).carrier",
									By(
										image,
										rightIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(module_homomorphism.HomIn, R, e.Term("«rightLevel»(n+1,W)"), e.Term("«rightStageFamilies»(W)"),
											e.Term("«rightStageCoordinates»(W)"), e.Term("«projDegree»(n+1,W,s)"))))
								e.Show(
									"read the projection on subtree germs",
									By(
										sIn,
										in,
										points,
										middlePre,
										rightPre,
										original[4],
										prevPre,
										prevParts[4],
										linear.At(next, W),
										sourceIn,
										targetIn,
										At(
											godement_coefficients.GodementCoefficientSubtrees,
											R,
											C,
											X,
											P,
											a,
											F,
											res,
											FDouble,
											resDouble,
											p,
											J,
											before,
											W,
											s)))
							}))
						d.Show(
							"transport the exact product back through the successor coordinates",
							By(
								in,
								linear.At(next, W),
								bottom,
								leftIso,
								middleIso,
								rightIso,
								leftSquare,
								rightSquare,
								At(
									module_homomorphism.ShortExactIsomorphism,
									R,
									d.Term("«leftLevel»(n+1,W)"),
									d.Term("«middleLevel»(n+1,W)"),
									d.Term("«rightLevel»(n+1,W)"),
									d.Term("«leftStageFamilies»(W)"),
									d.Term("«middleStageFamilies»(W)"),
									d.Term("«rightStageFamilies»(W)"),
									d.Term("«inclDegree»(n+1,W)"),
									d.Term("«projDegree»(n+1,W)"),
									d.Term("«inclStageProduct»(W)"),
									d.Term("«projStageProduct»(W)"),
									d.Term("«leftStageCoordinates»(W)"),
									d.Term("«middleStageCoordinates»(W)"),
									d.Term("«rightStageCoordinates»(W)"))))
					}))
				c.Show(
					"so the successor degree is short exact over every object and as a row of sheaves",
					By(sectionwise.At(next), objectwise))
			})
	}),
})}

// SheafCohomologyLongExact — a short exact sequence of sheaves 0 → F' → F →
// F” → 0 on a site with conservative points gives a short exact sequence of
// their Godement complexes over every object, and so the long exact sequence
// of sheaf cohomology, its connecting map and its naturality being those of
// cochain complexes.
var SheafCohomologyLongExact = sheafCohomologyLongExactThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyLongExact",
	Key:  "prop_611e8f4bb2083f22",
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
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    «leftComplex»(U), " +
			"    «middleComplex»(U), " +
			"    «rightComplex»(U), " +
			"    «inclCochain»(U), " +
			"    «projCochain»(U))",
		Abbrev: Abbrev{
			{Name: "leftLevel", Text: "λd:num. godement_module(R, C, X, P, a, F', res', d)"},
			{Name: "leftRestrictions", Text: "godement_restriction(R, C, X, P, a, F', res')"},
			{Name: "leftComplex", Text: "godement_complex(R, C, X, P, a, F', res')"},
			{Name: "leftBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F', res')"},
			{Name: "leftStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «leftLevel»(n), «leftRestrictions»(n))"},
			{Name: "leftBaseFamilies", Text: "godement_sheaf(C, X, P, a, F', res')"},
			{Name: "leftStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «leftLevel»(n), " +
				"    «leftRestrictions»(n))"},
			{Name: "leftBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F'(V).carrier, " +
				"        res', " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "leftBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«leftBaseGerm»(τ, q):set(prod(A, prod(Z, D))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ σ}, " +
				"        «leftBaseFactors»(q).zero)"},
			{Name: "leftStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «leftLevel»(n, V).carrier, " +
				"        «leftRestrictions»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F', " +
				"            res', " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "leftStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«leftStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            τ ∈ σ}, " +
				"        «leftStageFactors»(q).zero)"},
			{Name: "leftPack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λk:num. " +
				"    COND(k = d, σ, «leftLevel»(k, W).zero)"},
			{Name: "middleLevel", Text: "λd:num. godement_module(R, C, X, P, a, F, res, d)"},
			{Name: "middleComplex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "middleBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "middleStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «middleLevel»(n), «godementRestriction»(n))"},
			{Name: "middleBaseFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "middleStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «middleLevel»(n), " +
				"    «godementRestriction»(n))"},
			{Name: "middleBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F(V).carrier, " +
				"        res, " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "middleBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«middleBaseGerm»(τ, q):set(prod(A, prod(Z, E))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"            τ ∈ σ}, " +
				"        «middleBaseFactors»(q).zero)"},
			{Name: "middleStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «middleLevel»(n, V).carrier, " +
				"        «godementRestriction»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F, " +
				"            res, " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "middleStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«middleStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"            τ ∈ σ}, " +
				"        «middleStageFactors»(q).zero)"},
			{Name: "middlePack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"λk:num. " +
				"    COND(k = d, σ, «middleLevel»(k, W).zero)"},
			{Name: "rightLevel", Text: "λd:num. godement_module(R, C, X, P, a, F'', res'', d)"},
			{Name: "rightRestrictions", Text: "godement_restriction(R, C, X, P, a, F'', res'')"},
			{Name: "rightComplex", Text: "godement_complex(R, C, X, P, a, F'', res'')"},
			{Name: "rightBaseFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F'', res'')"},
			{Name: "rightStageFactors", Text: "λq:prod(I, Z). " +
				"    site_stalk(C, P(fst(q)), a(fst(q)), «rightLevel»(n), «rightRestrictions»(n))"},
			{Name: "rightBaseFamilies", Text: "godement_sheaf(C, X, P, a, F'', res'')"},
			{Name: "rightStageFamilies", Text: "godement_sheaf(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    «rightLevel»(n), " +
				"    «rightRestrictions»(n))"},
			{Name: "rightBaseGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. F''(V).carrier, " +
				"        res'', " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        snd(snd(τ(«singlePath»(q)))))"},
			{Name: "rightBaseCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«rightBaseGerm»(τ, q):set(prod(A, prod(Z, H))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)) | " +
				"            τ ∈ σ}, " +
				"        «rightBaseFactors»(q).zero)"},
			{Name: "rightStageGerm", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «rightLevel»(n, V).carrier, " +
				"        «rightRestrictions»(n), " +
				"        fst(τ(«singlePath»(q))), " +
				"        fst(snd(τ(«singlePath»(q)))), " +
				"        godement_class(R, " +
				"            C, " +
				"            X, " +
				"            P, " +
				"            a, " +
				"            F'', " +
				"            res'', " +
				"            n, " +
				"            fst(τ(«singlePath»(q))), " +
				"            λc:prod(num, num → prod(I, Z)). τ(«prependLift»(q, c))))"},
			{Name: "rightStageCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, W), " +
				"        ⋃{«rightStageGerm»(τ, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))))) | " +
				"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)) | " +
				"            τ ∈ σ}, " +
				"        «rightStageFactors»(q).zero)"},
			{Name: "rightPack", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
				"λk:num. " +
				"    COND(k = d, σ, «rightLevel»(k, W).zero)"},
			{Name: "inclDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    godement_complex_map(R, C, X, P, a, F, res, W, i, «leftPack»(d, W, σ), d)"},
			{Name: "inclCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F, res, W, i)"},
			{Name: "inclBaseStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λV:A. F(V).carrier, res, i)"},
			{Name: "inclStageStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «middleLevel»(n, V).carrier, " +
				"        «godementRestriction»(n), " +
				"        «inclDegree»(n))"},
			{Name: "inclBaseProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «middleBaseFactors», «inclBaseStalk»)"},
			{Name: "inclStageProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «middleStageFactors», «inclStageStalk»)"},
			{Name: "projDegree", Text: "λd:num. " +
				"λW:A. " +
				"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    godement_complex_map(R, C, X, P, a, F'', res'', W, p, «middlePack»(d, W, σ), d)"},
			{Name: "projCochain", Text: "λW:A. λd:num. godement_complex_map(R, C, X, P, a, F'', res'', W, p)"},
			{Name: "projBaseStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, P(fst(q)), a(fst(q)), λV:A. F''(V).carrier, res'', p)"},
			{Name: "projStageStalk", Text: "λq:prod(I, Z). " +
				"    site_stalk_map(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λV:A. «rightLevel»(n, V).carrier, " +
				"        «rightRestrictions»(n), " +
				"        «projDegree»(n))"},
			{Name: "projBaseProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «rightBaseFactors», «projBaseStalk»)"},
			{Name: "projStageProduct", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), «rightStageFactors», «projStageStalk»)"},
			{Name: "leftTermModule", Text: "λd:num. complex_module(«leftComplex»(U), d)"},
			{Name: "middleTermModule", Text: "λd:num. complex_module(«middleComplex»(U), d)"},
			{Name: "rightTermModule", Text: "λd:num. complex_module(«rightComplex»(U), d)"},
			{Name: "leftEval", Text: "λd:num. " +
				"λs:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    s(d)"},
			{Name: "middleEval", Text: "λd:num. " +
				"λs:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
				"    s(d)"},
			{Name: "rightEval", Text: "λd:num. " +
				"λs:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))). " +
				"    s(d)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		L *Arrow[A, ModuleOps[B, D]],
		lr *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		N *Arrow[A, ModuleOps[B, H]],
		nr *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the short exact sheaf sequence",
			"the object")
		seq := b.Conjuncts(
			b.Unfolded(hs[2], site.SiteShortExactDef),
			"the left sheaf",
			"the middle sheaf",
			"the right sheaf",
			"the inclusion",
			"the projection",
			"left exactness",
			"local surjectivity")
		pre := b.Have(
			"all three sheaves are presheaves of modules",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, L, lr),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, N, nr)))
		Ql := b.Term("«leftComplex»(U)")
		Qm := b.Term("«middleComplex»(U)")
		Qr := b.Term("«rightComplex»(U)")
		ic := b.Term("«inclCochain»(U)")
		pc := b.Term("«projCochain»(U)")
		zero := b.TermAs[Nat]("0")
		data := b.Have(
			"the three resolutions and the two maps are cochain complexes and maps",
			"cochain_complex(R,«leftComplex»(U)) ∧ "+
				"cochain_complex(R,«middleComplex»(U)) ∧ "+
				"cochain_complex(R,«rightComplex»(U)) ∧ "+
				"cochain_map(R,«leftComplex»(U),«middleComplex»(U),«inclCochain»(U)) ∧ "+
				"cochain_map(R,«middleComplex»(U),«rightComplex»(U),«projCochain»(U))",
			By(
				hs[0],
				hs[1],
				hs[3],
				pre,
				seq[3],
				seq[4],
				At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, L, lr, F, res, i, J, zero),
				At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, F, res, N, nr, p, J, zero)))
		cc := b.Conjuncts(
			data,
			"left cochain complex",
			"middle cochain complex",
			"right cochain complex",
			"inclusion cochain map",
			"projection cochain map")
		exact := b.Have(
			"the row of cochain complexes is exact in each degree",
			"exact_complexes( "+
				"    «leftComplex»(U),«middleComplex»(U),«rightComplex»(U),«inclCochain»(U),«projCochain»(U))",
			Derive(func(c *Argument) {
				cochainRows := c.Have(
					"the modules of supported cochains are short exact in every degree",
					"∀n:num. "+
						"    short_exact_modules( "+
						"        R,«leftTermModule»(n),«middleTermModule»(n),«rightTermModule»(n),«inclCochain»(U,n),«projCochain»( "+
						"            U,n))",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						terms := d.Have(
							"the active classes form a short exact row",
							"short_exact_modules( "+
								"    R,«leftLevel»(n,U),«middleLevel»(n,U),«rightLevel»(n,U),«inclDegree»(n,U),«projDegree»(n,U))",
							By(h, At(GodementDegreeRows, R, C, J, X, P, a, L, lr, F, res, N, nr, i, p, n)))
						termLaws := d.Conjuncts(
							d.Unfolded(terms, module_homomorphism.ShortExactModules),
							"active inclusion",
							"active projection",
							"active injectivity",
							"active exactness",
							"active surjectivity")
						linear := d.Have(
							"the cochain maps are linear on the supported families",
							"module_homomorphism(R,«leftTermModule»(n),«middleTermModule»(n),«inclCochain»(U,n)) ∧ "+
								"module_homomorphism(R,«middleTermModule»(n),«rightTermModule»(n),«projCochain»(U,n))",
							By(
								cc[3],
								cc[4],
								At(cochain_complex.CochainMapDef, R, Ql, Qm, ic),
								At(cochain_complex.CochainMapDef, R, Qm, Qr, pc)))
						leftIso := d.Have(
							"the left cochains identify with the active class",
							"module_isomorphism(R,«leftTermModule»(n),«leftLevel»(n,U),«leftEval»(n))",
							By(
								cc[0],
								module_homomorphism.HomSource.Read(termLaws[0]),
								At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, L, lr, n, U)))
						middleIso := d.Have(
							"the middle cochains identify with the active class",
							"module_isomorphism(R,«middleTermModule»(n),«middleLevel»(n,U),«middleEval»(n))",
							By(
								cc[1],
								module_homomorphism.HomTarget.Read(termLaws[0]),
								At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U)))
						rightIso := d.Have(
							"the right cochains identify with the active class",
							"module_isomorphism(R,«rightTermModule»(n),«rightLevel»(n,U),«rightEval»(n))",
							By(
								cc[2],
								module_homomorphism.HomTarget.Read(termLaws[1]),
								At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, N, nr, n, U)))
						leftSquare := d.Have(
							"the inclusion commutes with active-degree evaluation",
							Statement{
								Binders: "∀s:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
								Hypotheses: []string{
									"s ∈ «leftTermModule»(n).carrier",
								},
								Conclusion: "«middleEval»(n)(«inclCochain»(U, n, s)) = «inclDegree»(n, U, «leftEval»(n)(s))",
							},
							By(
								hs[0],
								hs[1],
								hs[3],
								pre,
								seq[3],
								At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, L, lr, F, res, i, J, n)))
						rightSquare := d.Have(
							"the projection commutes with active-degree evaluation",
							Statement{
								Binders: "∀s:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))).",
								Hypotheses: []string{
									"s ∈ «middleTermModule»(n).carrier",
								},
								Conclusion: "«rightEval»(n)(«projCochain»(U, n, s)) = «projDegree»(n, U, «middleEval»(n)(s))",
							},
							By(
								hs[0],
								hs[1],
								hs[3],
								pre,
								seq[4],
								At(godement_coefficients.GodementCoefficientResolution, R, C, X, P, a, F, res, N, nr, p, J, n)))
						d.Show(
							"transport exactness of the active classes to the supported cochains",
							By(
								terms,
								linear,
								leftIso,
								middleIso,
								rightIso,
								leftSquare,
								rightSquare,
								At(
									module_homomorphism.ShortExactIsomorphism,
									R,
									d.Term("«leftTermModule»(n)"),
									d.Term("«middleTermModule»(n)"),
									d.Term("«rightTermModule»(n)"),
									d.Term("«leftLevel»(n,U)"),
									d.Term("«middleLevel»(n,U)"),
									d.Term("«rightLevel»(n,U)"),
									d.Term("«inclCochain»(U,n)"),
									d.Term("«projCochain»(U,n)"),
									d.Term("«inclDegree»(n,U)"),
									d.Term("«projDegree»(n,U)"),
									d.Term("«leftEval»(n)"),
									d.Term("«middleEval»(n)"),
									d.Term("«rightEval»(n)"))))
					}))
				consequence := c.Have(
					"read degreewise injectivity, middle exactness and surjectivity",
					"∀n:num. "+
						"    injective_on(«leftComplex»(U).terms(n),«inclCochain»(U,n)) ∧ "+
						"    exact_at( "+
						"        «rightComplex»(U).zero,«leftComplex»(U).terms(n),«middleComplex»(U).terms(n),«inclCochain»(U,n),«projCochain»( "+
						"            U,n)) ∧ "+
						"    image(«projCochain»(U,n),«middleComplex»(U).terms(n))=«rightComplex»(U).terms(n)",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						ses := d.Unfolded(cochainRows.At(n), module_homomorphism.ShortExactModules)
						d.Show(
							"the carrier and zero fields of the cochain modules are the exactness data",
							By(d.Simplified(
								ses,
								Fwd(chain_complex.ComplexModuleDef),
								Fwd(module_record.ModCarrierDef),
								Fwd(module_record.ModZeroDef))))
					}))
				c.Show(
					"this is exactness of the row of cochain complexes",
					By(consequence, At(chain_complex.ExactComplexesDef, Ql, Qm, Qr, ic, pc)))
			}))
		b.Show(
			"the Godement resolutions form a short exact sequence of cochain complexes",
			By(data, exact, At(cohomology_long_exact.ShortExactCochainComplexes, R, Ql, Qm, Qr, ic, pc)))
	}),
})}
