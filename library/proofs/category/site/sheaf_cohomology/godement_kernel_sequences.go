package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementKernelSequences — the kernels of the successive differentials of
// the Godement resolution of a presheaf of modules over a site with
// conservative points, and its terms, form short exact sequences of sheaves
// 0 → Z(n) → G(n) → Z(n + 1) → 0: the differentials are maps of sheaves
// that square to zero, and they are locally exact.
var GodementKernelSequences = godementKernelSequencesThm{family.Add(registry.ProofEntry{
	Name: "GodementKernelSequences",
	Key:  "prop_8b4411187b6cbe5e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "site_short_exact(R, " +
			"    C, " +
			"    J, " +
			"    «cycleSheaf»(n), " +
			"    «restrict»(n), " +
			"    «terms»(n), " +
			"    «restrict»(n), " +
			"    «cycleSheaf»(n + 1), " +
			"    «restrict»(n + 1), " +
			"    λU:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s, " +
			"    «d»(n))",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		coverage, points, presheaf Fact,
	) {
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		values := b.TermAs[Fun2[Nat, A, ModuleOps[B, Class]]]("«terms»")
		maps := b.TermAs[Fun3[Nat, A, Class, Class]]("«d»")
		restrict := b.TermAs[Fun3[Nat, M, Class, Class]]("«restrict»")
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		natural := b.Have(
			"the differentials commute with restriction",
			Statement{
				Binders: "∀k:num. ∀f:M. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ «terms»(k, C.target(f)).carrier",
				},
				Conclusion: "«d»(k, C.source(f), «restrict»(k, f, s)) = " +
					"«restrict»(k + 1, f, «d»(k, C.target(f), s))",
			},
			Derive(func(c *Argument) {
				k, f, s := c.FixAs[Nat]("k"), c.FixAs[M]("f"), c.FixAs[Class]("s")
				c.Show(
					"the Godement differential is natural",
					By(
						coverage,
						eachPoint,
						presheaf,
						c.Assume(),
						At(godement_complex.GodementDifferentialRestriction, R, C, J, X, P, a, F, res, k, f, s)))
			}))
		sheaves := b.Have(
			"every term is a sheaf of modules",
			"∀k:num. module_site_sheaf(R, C, J, «terms»(k), «restrict»(k))",
			b.ForEach(func(k *Expr[Nat]) Action {
				return By(
					coverage,
					eachPoint,
					presheaf,
					At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, k))
			}))
		modules := b.Have(
			"over each object the term sheaves give modules",
			"∀k:num. ∀U:A. U ∈ C.objects ⇒ module_on(R, «terms»(k, U))",
			By(sheaves, site.ModuleSiteSheafDef, site.ModuleSitePresheafDef))
		objectwise := b.Have(
			"the term differential is linear and squares to zero over each object",
			Statement{
				Binders: "∀k:num. ∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, «terms»(k, U), «terms»(k + 1, U), «d»(k, U)) ∧ " +
					"(∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"    s ∈ «terms»(k, U).carrier ⇒ «d»(k + 1, U, «d»(k, U, s)) = «terms»(k + 1 + 1, U).zero)",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				U := c.FixAs[A]("U")
				obj := c.Assume()
				mods := c.Have(
					"all term section modules belong to this object",
					"∀m:num. module_on(R, «terms»(m, U))",
					Derive(func(d *Argument) {
						m := d.FixAs[Nat]("m")
						d.Show(
							"the degree m term is a module on U",
							By(obj, modules.At(m, U)))
					}))
				c.Show(
					"take the term differential and read its square on the cochain coordinates",
					By(
						coverage,
						eachPoint,
						presheaf,
						obj,
						mods,
						At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U),
						At(godementTermDifferential, R, C, J, X, P, a, F, res, U, k)))
			}))
		differentials := b.Have(
			"the natural differentials are sheaf maps",
			"∀k:num. "+
				"    site_sheaf_map(R, C, «terms»(k), «restrict»(k), «terms»(k + 1), «restrict»(k + 1), «d»(k))",
			Simp(Fwd(site.SiteSheafMapDef)),
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"objectwise linearity and naturality are the sheaf map axioms",
					By(objectwise.At(k), natural.At(k)))
			}))
		squares := b.Have(
			"the two differentials at n square to zero sectionwise",
			Statement{
				Binders: "∀U:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"s ∈ «terms»(n, U).carrier",
				},
				Conclusion: "«d»(n + 1, U, «d»(n, U, s)) = «terms»(n + 1 + 1, U).zero",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				s := c.FixAs[Class]("s")
				input := c.Conjuncts(
					c.Assume(),
					"the object is in the site",
					"the section is in degree n")
				operations := c.Conjuncts(
					GroupPremises(input[0], objectwise.At(n, U)),
					"the differential at this object is linear",
					"the differential at this object squares to zero")
				c.Show(
					"take the square of the term differential on the given section",
					By(GroupPremises(input[1], operations[1].At(s))))
			}))
		local := b.Have(
			"each section of the next kernel is locally the image of a preceding section",
			Statement{
				Binders: "∀U:A. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"s ∈ «cycles»(n + 1, U)",
				},
				Conclusion: "∃S:set(M). " +
					"    S ∈ J(U) ∧ " +
					"    (∀f:M. " +
					"        f ∈ S ⇒ " +
					"        ∃v:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"            v ∈ «terms»(n, C.source(f)).carrier ∧ " +
					"            «d»(n, C.source(f), v) = «restrict»(n + 1, f, s))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				s := c.FixAs[Class]("s")
				c.Show(
					"the local cochain exactness gives the local term preimage",
					By(
						coverage,
						points,
						presheaf,
						c.Assume(),
						At(godement_complex.GodementTermsLocallyExact, R, C, J, X, P, a, F, res, U, n, s)))
			}))
		b.Show(
			"Godement terms give short exact sequences between their successive kernel sheaves",
			By(
				coverage,
				sheaves,
				differentials,
				squares,
				local,
				At(sheafCochainKernelShortExact, R, C, J, values, restrict, maps, n)))
	}),
})}

// GodementKernelRows — the rows of the Godement resolution of a sheaf of
// modules over a site with conservative points: the kernels Z(k) of the
// successive differentials and the terms G(k) form short exact sequences of
// sheaves 0 → Z(k) → G(k) → Z(k + 1) → 0, and the sheaf itself is the
// kernel at the foot, 0 → F → G(0) → Z(1) → 0.
var GodementKernelRows = godementKernelRowsThm{family.Add(registry.ProofEntry{
	Name: "GodementKernelRows",
	Key:  "prop_2bca97f61f32b181",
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
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
		},
		Conclusion: "(∀k:num. «row»(k)) ∧ «augmented»",
		Abbrev: Abbrev{
			{Name: "terms", Text: "godement_module(R, C, X, P, a, F, res)"},
			{Name: "restrict", Text: "godement_restriction(R, C, X, P, a, F, res)"},
			{Name: "d", Text: "godement_differential(R, C, X, P, a, F, res)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«terms»(n + 1, U).zero, «terms»(n, U).carrier, «d»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«terms»(n, U), «cycles»(n, U))"},
			{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
			{Name: "row", Text: "λk:num. " +
				"    site_short_exact(R, " +
				"        C, " +
				"        J, " +
				"        «cycleSheaf»(k), " +
				"        «restrict»(k), " +
				"        «terms»(k), " +
				"        «restrict»(k), " +
				"        «cycleSheaf»(k + 1), " +
				"        «restrict»(k + 1), " +
				"        «include», " +
				"        «d»(k))"},
			{Name: "augmented", Text: "site_short_exact(R, " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «terms»(0), " +
				"    «restrict»(0), " +
				"    «cycleSheaf»(1), " +
				"    «restrict»(1), " +
				"    godement_unit(R, C, X, P, a, F, res), " +
				"    «d»(0))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		coverage, points, sheaf Fact,
	) {
		presheaf := b.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, C, F, res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		rows := b.Have(
			"the successive kernels give short exact rows",
			"∀k:num. «row»(k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"each row is a kernel sequence of the resolution",
					By(coverage, points, presheaf, At(GodementKernelSequences, R, C, J, X, P, a, F, res, k)))
			}))
		b.Show(
			"the sheaf is the kernel at the foot",
			By(
				rows,
				rows.At(b.Ctx().Nat(0)),
				coverage,
				points,
				sheaf,
				At(GodementAugmentationShortExact, R, C, J, X, P, a, F, res)))
	}),
})}
