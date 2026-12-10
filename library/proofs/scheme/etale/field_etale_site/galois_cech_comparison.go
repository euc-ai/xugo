// galois_cech_comparison.go — reading a Čech cochain of the cover of L
// by L' at the components is an isomorphism, in each degree, onto the
// inhomogeneous cochains of the Galois group with values in the sections
// over L', and it carries the Čech differential to the group coboundary:
// face 0 of a component is the pullback of the component of the tail along
// the first automorphism, which reads as that automorphism acting, and
// face i + 1 is the component of the i-th group face.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type galoisCechCochain = Fun[fieldEtaleOverlap, D]
type galoisGroupCochain = Fun[galoisTuple, D]

// galoisComparisonLinear — in each degree the comparison map from the Čech
// cochains of the cover of L by L' to the cochains of Gal(L'/L) with values in
// the sections over L' is linear: at a group tuple it is the evaluation at the
// tuple's component, linear into the sections over L', and off the group
// tuples it is zero.
var galoisComparisonLinear = galoisComparisonLinearThm{family.Add(registry.ProofEntry{
	Name: "galoisComparisonLinear", Key: "prop_8b1fcc0a774f5807",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
		},
		Conclusion: "module_homomorphism(R, «degree», «gdegree», «read»)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "cech", Text: "site_cech_complex(R, field_etale_site(M, K), F, res, «cover»)"},
			{Name: "groupCochains", Text: "group_cochain_complex(R, " +
				"    galois_group(M, L, L'), " +
				"    F(L'), " +
				"    «galoisAction»)"},
			{Name: "degree", Text: "complex_module(«cech», n)"},
			{Name: "gdegree", Text: "complex_module(«groupCochains», n)"},
			{Name: "gTuples", Text: "group_tuples(galois_group(M, L, L'), n)"},
			{Name: "comparison", Text: "galois_cech_comparison(M, L, L', F(L').zero)"},
			{Name: "read", Text: "«comparison»(n)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		n *Expr[Nat],
		lo, eo, le, presheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		inc := a.Have(
			"the singleton cover contains a site arrow",
			"«cover» ⊆ field_etale_site(M, K).morphisms",
			BySets(ambient, lo, eo, le, At(FieldEtaleInclusionArrow, M, K, L, LPrime)))
		groupRecord := a.Have(
			"the target degree is the module of functions on group tuples",
			"«gdegree» = function_module(F(L'), «gTuples»)",
			Simp(
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(function_module.FunctionModuleDef)),
			Refl())
		evaluations := a.Have(
			"at a group tuple, evaluation at its component is linear into the sections over L'",
			Statement{
				Binders:    "∀u:(num → permutation(A)).",
				Hypotheses: []string{"u ∈ «gTuples»"},
				Conclusion: "module_homomorphism(R, " +
					"    «degree», " +
					"    F(L'), " +
					"    λα:(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → " +
					"            D). " +
					"        α(«tuple»(u)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[galoisTuple]("u")
				b.Show(
					"the component is an overlap tuple over L', where evaluation is linear",
					By(
						ambient,
						lo,
						eo,
						le,
						b.Assume(),
						presheaf,
						inc,
						At(galoisOverlapComponentTuple, M, K, L, LPrime, n, u),
						At(galoisOverlapComponentSource, M, K, L, LPrime, n, u),
						cech_complex.CechEvaluationLinear.At(R, C, F, res, cover, n,
							b.TermAs[fieldEtaleOverlap]("«tuple»(u)"))))
			}))
		a.Show(
			"by its definition the comparison evaluates at the components and is zero off the group tuples",
			Simp(Fwd(GaloisCechComparisonDef)),
			By(
				groupRecord,
				presheaf,
				inc,
				cech_complex.CechDegreeModuleOn.At(R, C, F, res, cover, n),
				eo,
				site.ModulePresheafModule.Read(presheaf).AsFact().At(LPrime),
				evaluations,
				function_module.PaddedFamilyHom.At(R,
					a.TermAs[ModuleOps[B, galoisCechCochain]]("«degree»"),
					F.Apply(LPrime),
					a.TermAs[Set[galoisTuple]]("«gTuples»"),
					a.TermAs[Fun2[galoisTuple, galoisCechCochain, D]](
						"λu:(num → permutation(A)). "+
							"λα:(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → D). "+
							"    α(«tuple»(u))"))))
	}),
})}

// galoisComparisonIsomorphism — for L' Galois over L the comparison map is in
// each degree an isomorphism from the Čech cochains of the cover of L by L'
// onto the cochains of Gal(L'/L) with values in the sections over L': it is
// the restriction to the Galois components, an isomorphism onto the product
// of the sections over them because they decompose the overlaps, followed by
// the reading of that product along the group tuples, which name the
// components one to one, each with the sections over L'.
var galoisComparisonIsomorphism = galoisComparisonIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "galoisComparisonIsomorphism", Key: "prop_b278369179ee074e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀n:num.",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"galois_over(M, L, L')",
		},
		Conclusion: "module_isomorphism(R, «degree», «gdegree», «read»)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "components", Text: "λn:num. " +
				"    {galois_overlap_tuple(L, L', n, u):prod(num, " +
				"            num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) | " +
				"        u:(num → permutation(A)) | " +
				"        u ∈ group_tuples(galois_group(M, L, L'), n)}"},
			{Name: "cech", Text: "site_cech_complex(R, field_etale_site(M, K), F, res, «cover»)"},
			{Name: "groupCochains", Text: "group_cochain_complex(R, " +
				"    galois_group(M, L, L'), " +
				"    F(L'), " +
				"    «galoisAction»)"},
			{Name: "degree", Text: "complex_module(«cech», n)"},
			{Name: "gdegree", Text: "complex_module(«groupCochains», n)"},
			{Name: "gTuples", Text: "group_tuples(galois_group(M, L, L'), n)"},
			{Name: "comparison", Text: "galois_cech_comparison(M, L, L', F(L').zero)"},
			{Name: "read", Text: "«comparison»(n)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    F(overlap_source(field_etale_site(M, K), t))"},
			{Name: "evaluate", Text: "λα:(prod(num, " +
				"            num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → " +
				"        D). " +
				"λt:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    COND(t ∈ «components»(n), α(t), «factor»(t).zero)"},
			{Name: "reindex", Text: "λβ:(prod(num, " +
				"            num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → " +
				"        D). " +
				"λu:(num → permutation(A)). " +
				"    COND(u ∈ «gTuples», β(«tuple»(u)), F(L').zero)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		n *Expr[Nat],
		lo, eo, le, presheaf, galois Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		parts := a.TermAs[Set[fieldEtaleOverlap]]("«components»(n)")
		product := a.TermAs[ModuleOps[B, galoisCechCochain]](
			"indexed_product_module(«components»(n), «factor»)")
		evaluate := a.TermAs[Fun[galoisCechCochain, galoisCechCochain]]("«evaluate»")
		reindex := a.TermAs[Fun[galoisCechCochain, galoisGroupCochain]]("«reindex»")
		inc := a.Have(
			"the cover consists of site morphisms",
			"«cover» ⊆ field_etale_site(M, K).morphisms",
			BySets(ambient, lo, eo, le, At(FieldEtaleInclusionArrow, M, K, L, LPrime)))
		decomp := a.Have(
			"the Galois components give an overlap decomposition",
			"overlap_decomposition(field_etale_site(M, K), «cover», n, «components»(n))",
			By(ambient, lo, eo, le, galois, At(galoisCoverOverlapDecomposition, M, K, L, LPrime, n)))
		restriction := a.Have(
			"restriction to the components identifies the source "+
				"degree with the product of the sections over them",
			"module_isomorphism(R, «degree», indexed_product_module(«components»(n), «factor»), «evaluate»)",
			By(presheaf, inc, decomp, cech_complex.SiteCechComplex.At(R, C, F, res, cover)))
		factors := a.Have(
			"the sections over each component are the sections over L'",
			Statement{
				Binders: "∀t:prod(num, " +
					"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
				Hypotheses: []string{
					"t ∈ «components»(n)",
				},
				Conclusion: "«factor»(t) = F(L')",
			},
			Derive(func(b *Argument) {
				b.FixAs[fieldEtaleOverlap]("t")
				part := b.Assume()
				u, pre := b.ObtainAs[galoisTuple](
					"choose the group tuple of the component",
					"∃u:(num → permutation(A)). u ∈ «gTuples» ∧ t = «tuple»(u)",
					BySets(part))
				b.Show(
					"the selected component is over L'",
					By(Normalized, pre, At(galoisOverlapComponentSource, M, K, L, LPrime, n, u)))
			}))
		oneToOne := a.Have(
			"a Galois component has one group tuple parameter",
			"injective_on(«gTuples», «tuple»)",
			By(ambient, lo, eo, le, At(galoisOverlapComponentInjective, M, K, L, LPrime, n)))
		named := a.Have(
			"the components are the images of the group tuples",
			"image(«tuple», «gTuples») = «components»(n)",
			BySets())
		reindexing := a.Have(
			"read along the group tuples, the product of the sections "+
				"over the components is the module of functions on the tuples",
			"module_isomorphism(R, "+
				"    indexed_product_module(«components»(n), «factor»), "+
				"    function_module(F(L'), «gTuples»), "+
				"    «reindex»)",
			By(
				eo,
				site.ModulePresheafModule.Read(presheaf).AsFact().At(LPrime),
				factors,
				oneToOne,
				named,
				function_module.IndexedProductReindexing.At(R,
					parts,
					a.TermAs[Fun[fieldEtaleOverlap, ModuleOps[B, D]]]("«factor»"),
					F.Apply(LPrime),
					a.TermAs[Set[galoisTuple]]("«gTuples»"),
					a.TermAs[Fun[galoisTuple, fieldEtaleOverlap]]("«tuple»"))))
		composite := a.Have(
			"the comparison is the restriction followed by the reading along the group tuples",
			"«read» = «reindex» ∘ «evaluate»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[galoisCechCochain]("α")
				b.FixAs[galoisTuple]("u")
				b.Show(
					"the component of a group tuple is one of the components",
					Simp(Fwd(GaloisCechComparisonDef), Fwd(functions.ComposeApply)),
					BySets())
			}))
		groupRecord := a.Have(
			"the target degree is the module of functions on group tuples",
			"«gdegree» = function_module(F(L'), «gTuples»)",
			Simp(
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(function_module.FunctionModuleDef)),
			Refl())
		a.Show(
			"a composite of isomorphisms is an isomorphism",
			By(
				groupRecord,
				composite,
				restriction,
				reindexing,
				module_homomorphism.IsomorphismCompose.At(R,
					a.TermAs[ModuleOps[B, galoisCechCochain]]("«degree»"),
					product,
					a.TermAs[ModuleOps[B, galoisGroupCochain]]("function_module(F(L'), «gTuples»)"),
					evaluate,
					reindex)))
	}),
})}

// galoisComparisonActiveDifferential — the comparison commutes with the
// differentials: the Čech coboundary of a cochain α, read at the component of
// an (n + 1)-tuple u of automorphisms, is the group coboundary of the compared
// cochain at u.
var galoisComparisonActiveDifferential = galoisComparisonActiveDifferentialThm{family.Add(registry.ProofEntry{
	Name: "galoisComparisonActiveDifferential", Key: "prop_772bfff51fafedb6",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) → D). " +
			"∀u:(num → permutation(A)).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"α ∈ «terms»",
			"u ∈ group_tuples(galois_group(M, L, L'), n + 1)",
		},
		Conclusion: "«cd»(α, «upper»(u)) = «gd»(«beta», u)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
			{Name: "upper", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n + 1, u)"},
			{Name: "del", Text: "λu:(num → permutation(A)). λd:num. overlap_delete(«upper»(u), d)"},
			{Name: "face", Text: "λu:(num → permutation(A)). λi:num. " +
				"    group_tuple_face(galois_group(M, L, L'), n, i, u)"},
			{Name: "terms", Text: "site_cech_terms(field_etale_site(M, K), F, res, «cover», n)"},
			{Name: "comparison", Text: "galois_cech_comparison(M, L, L', F(L').zero)"},
			{Name: "read", Text: "«comparison»(n)"},
			{Name: "cd", Text: "site_cech_differential(R, field_etale_site(M, K), F, «cover», n)"},
			{Name: "gd", Text: "group_coboundary(R, galois_group(M, L, L'), F(L'), «galoisAction», n)"},
			{Name: "beta", Text: "«read»(α)"},
			{Name: "signed", Text: "λi:num. F(L').smul(alternating_sign(R.one, R.neg, i), α(«del»(u, i)))"},
			{Name: "gsigned", Text: "λi:num. " +
				"    F(L').smul(alternating_sign(R.one, R.neg, i + 1), «beta»(«face»(u, i)))"},
			{Name: "lead", Text: "«galoisAction»(u(0), «beta»(tuple_drop(1, u)))"},
			{Name: "short", Text: "{j:num | j ≤ n}"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		n *Expr[Nat],
		α *Arrow[fieldEtaleOverlap, D],
		u *Arrow[Nat, Permutation[A]],
		lo, eo, le, presheaf, cochain, tuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		tail := a.TermAs[Fun[Nat, Permutation[A]]]("tuple_drop(1, u)")
		high := a.TermAs[fieldEtaleOverlap]("«upper»(u)")
		head := a.TermAs[fieldEtaleArrow]("«automorphism»(u(0))")
		next := a.TermAs[Nat]("n + 1")
		zero := a.Ctx().Nat(0)
		z := a.TermAs[D]("F(L').zero")
		gon := a.Have(
			"the field automorphisms form a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		mod := a.Have(
			"sections over L' form an R-module",
			"module_on(R, F(L'))",
			By(eo, site.ModulePresheafModule.Read(presheaf).AsFact().At(LPrime)))
		part := a.Conjuncts(
			a.Have(
				"the component is a Čech overlap tuple of degree n + 1 over L'",
				"«upper»(u) ∈ overlap_tuples(field_etale_site(M, K), «cover», n + 1) ∧ «W»(«upper»(u)) = L'",
				By(
					ambient,
					lo,
					eo,
					le,
					tuple,
					At(galoisOverlapComponentTuple, M, K, L, LPrime, next, u),
					At(galoisOverlapComponentSource, M, K, L, LPrime, next, u))),
			"the overlap",
			"the source")
		values := a.Conjuncts(
			a.Have(
				"the cochain takes sections at each overlap tuple and commutes with restriction",
				"(∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
					"    t ∈ «tuples» ⇒ α(t) ∈ F(«W»(t)).carrier) ∧ "+
					"(∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
					"∀h:morphism_triple(set(A), A → A). "+
					"    t ∈ «tuples» ∧ "+
					"    h ∈ field_etale_site(M, K).morphisms ∧ "+
					"    field_etale_site(M, K).target(h) = «W»(t) ⇒ "+
					"    α(«pull»(t, h)) = res(h, α(t)))",
				By(cochain, At(cech_complex.InSiteCechTerms, C, F, res, cover, n, α))),
			"sections",
			"naturality")
		faceValues := a.Have(
			"all face evaluations are sections over L'",
			"∀i:num. α(«del»(u, i)) ∈ F(L').carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				t := b.TermAs[fieldEtaleOverlap]("«del»(u, i)")
				b.Show(
					"the face is an overlap over the same source",
					By(part[0], part[1], At(cech_complex.OverlapFaceTuple, C, cover, n, i, high), values[0].At(t)))
			}))
		signs := a.Have(
			"the signs belong to the scalar ring",
			"∀i:num. alternating_sign(R.one, R.neg, i) ∈ R.carrier",
			By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(mod))))
		signed := a.Have(
			"each signed face evaluation is a section over L'",
			"∀i:num. «signed»(i) ∈ F(L').carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"section carrier is closed under scaling",
					By(
						signs.At(i),
						faceValues.At(i),
						module.SmulIn.Read(mod).AsFact().At(
							b.TermAs[B]("alternating_sign(R.one, R.neg, i)"), b.TermAs[D]("α(«del»(u, i))"))))
			}))
		headTail := a.Conjuncts(
			a.Have(
				"the first permutation acts and the tail is normalized",
				"u(0) ∈ galois_group(M, L, L').carrier ∧ "+
					"tuple_drop(1, u) ∈ group_tuples(galois_group(M, L, L'), n)",
				By(tuple, At(group_cohomology.GroupTupleHeadTail, G, n, u))),
			"the head",
			"the tail")
		tailComponent := a.Have(
			"the tail gives an overlap component over L'",
			"«tuple»(tuple_drop(1, u)) ∈ «tuples» ∧ «W»(«tuple»(tuple_drop(1, u))) = L'",
			By(
				ambient,
				lo,
				eo,
				le,
				headTail[1],
				At(galoisOverlapComponentTuple, M, K, L, LPrime, n, tail),
				At(galoisOverlapComponentSource, M, K, L, LPrime, n, tail)))
		headArrow := a.Have(
			"the first permutation gives an endomorphism of L'",
			"«automorphism»(u(0)) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).target(«automorphism»(u(0))) = L'",
			By(
				ambient,
				lo,
				eo,
				le,
				headTail[0],
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, a.TermAs[Permutation[A]]("u(0)"))))
		leadEq := a.Have(
			"naturality makes the zeroth face the first permutation acting on the tail value",
			"α(«del»(u, 0)) = «lead»",
			By(
				ambient,
				lo,
				eo,
				le,
				tuple,
				headTail[1],
				tailComponent,
				headArrow,
				At(galoisOverlapHeadFace, M, K, L, LPrime, n, u),
				values[1].At(a.TermAs[fieldEtaleOverlap]("«tuple»(tuple_drop(1, u))"), head),
				GaloisCechComparisonDef.At(M, L, LPrime, z, n, α, tail)))
		headSum := a.Have(
			"the positive sign at zero leaves the acted term unchanged",
			"«signed»(0) = «lead»",
			Simp(Fwd(group.AlternatingSignDef)),
			By(
				leadEq,
				faceValues.At(zero),
				module.SmulOne.Read(mod).AsFact().At(a.TermAs[D]("α(«del»(u, 0))"))))
		tailSum := a.Have(
			"the remaining signed terms are the corresponding group faces",
			"∀i:num. i ∈ «short» ⇒ «signed»(i + 1) = «gsigned»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				member := b.Assume()
				bound := b.Have(
					"the predecessor index is at most n",
					"i ≤ n",
					BySets(member))
				face := b.TermAs[Fun[Nat, Permutation[A]]]("«face»(u, i)")
				padded := b.Have(
					"the group face is a normalized n-tuple",
					"«face»(u, i) ∈ group_tuples(galois_group(M, L, L'), n)",
					By(gon, tuple, bound, At(group_cohomology.GroupTupleFaceIn, G, n, i, u)))
				eq := b.Have(
					"deletion gives the component of the multiplication face",
					"«del»(u, i + 1) = «tuple»(«face»(u, i))",
					By(ambient, tuple, bound, At(galoisOverlapMultiplicationFace, M, L, LPrime, n, i, u)))
				b.Show(
					"retained group and Čech terms have the same sign and section",
					By(padded, eq, GaloisCechComparisonDef.At(M, L, LPrime, z, n, α, face)))
			}))
		reindexed := a.Have(
			"replace the positive Čech summands by the group summands",
			"module_sum(F(L').add, F(L').zero, «short», λi:num. «signed»(i + 1)) = "+
				"module_sum(F(L').add, F(L').zero, «short», «gsigned»)",
			By(
				tailSum,
				At(
					finite_sum.ModuleSumCongruence,
					a.TermAs[Fun2[D, D, D]]("F(L').add"),
					z,
					a.TermAs[Set[Nat]]("«short»"),
					a.TermAs[Fun[Nat, D]]("λi:num. «signed»(i + 1)"),
					a.TermAs[Fun[Nat, D]]("«gsigned»"))))
		segment := a.Have(
			"the indices up to n form the segment from 0 to n",
			"(0 .. n) = «short»",
			Simp(Fwd(set_basic.Extension)),
			BySets(num_segment.MembershipFromZero))
		fullSum := a.Have(
			"the signed Čech sum is the first group term plus the remaining group sum",
			"module_sum(F(L').add, F(L').zero, 0 .. n + 1, «signed») = "+
				"F(L').add(«lead», module_sum(F(L').add, F(L').zero, «short», «gsigned»))",
			By(
				signed,
				headSum,
				segment,
				reindexed,
				finite_sum.ModuleSumSegmentFirst.Read(module.AddMonoidOn.Read(mod)).At(
					n, a.TermAs[Fun[Nat, D]]("«signed»"))))
		a.Show(
			"the two coboundaries have the same value at the original tuple",
			Simp(Fwd(cech_complex.SiteCechDifferentialDef), Fwd(group_cohomology.GroupCoboundaryDef)),
			By(tuple, part[0], part[1], fullSum))
	}),
})}

// galoisComparisonCochainMap — the comparison is a map of cochain complexes
// from the Čech complex of the cover of L by L' to the cochain complex of
// Gal(L'/L) on the sections over L'.
var galoisComparisonCochainMap = galoisComparisonCochainMapThm{family.Add(registry.ProofEntry{
	Name: "galoisComparisonCochainMap", Key: "prop_cdec638f61c59943",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
		},
		Conclusion: "cochain_map(R, «cech», «groupCochains», «comparison»)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "upper", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n + 1, u)"},
			{Name: "cech", Text: "site_cech_complex(R, field_etale_site(M, K), F, res, «cover»)"},
			{Name: "groupCochains", Text: "group_cochain_complex(R, " +
				"    galois_group(M, L, L'), " +
				"    F(L'), " +
				"    «galoisAction»)"},
			{Name: "comparison", Text: "galois_cech_comparison(M, L, L', F(L').zero)"},
			{Name: "cd", Text: "site_cech_differential(R, field_etale_site(M, K), F, «cover», n)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		lo, eo, le, presheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"the comparison is linear in each degree and commutes with the differential",
			Simp(Fwd(cochain_complex.CochainMapDef)),
			SplitConjAll(
				Case(
					"the comparison is linear in each degree",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"apply degreewise linearity",
							By(ambient, lo, eo, le, presheaf, At(galoisComparisonLinear, M, K, L, LPrime, R, F, res, n)))
					})),
				Case(
					"each differential square commutes",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						α := b.FixAs[galoisCechCochain]("α")
						member := b.Assume()
						b.Do(Funext(), Derive(func(c *Argument) {
							u := c.FixAs[galoisTuple]("u")
							c.Cases(c.Term("u ∈ group_tuples(galois_group(M, L, L'), n + 1)"))
							c.When(
								"the tuple is active",
								func(d *Argument, in Fact) {
									read := d.Have(
										"the comparison reads the Čech coboundary on the active component",
										"«comparison»(n + 1, «cd»(α), u) = «cd»(α, «upper»(u))",
										By(
											in,
											GaloisCechComparisonDef.At(M, L, LPrime, d.TermAs[D]("F(L').zero"),
												d.TermAs[Nat]("n + 1"), d.TermAs[Fun[fieldEtaleOverlap, D]]("«cd»(α)"), u)))
									d.Show(
										"the signed Čech sum is the group coboundary at the tuple",
										By(
											read,
											ambient,
											lo,
											eo,
											le,
											presheaf,
											member,
											in,
											At(galoisComparisonActiveDifferential, M, K, L, LPrime, R, F, res, n, α, u)))
								})
							c.Otherwise(
								"the tuple is outside the support",
								func(d *Argument, off Fact) {
									d.Show(
										"both coboundaries vanish on the inactive tuple",
										Simp(Fwd(GaloisCechComparisonDef), Fwd(group_cohomology.GroupCoboundaryDef)),
										By(off))
								})
						}))
					}))))
	}),
})}

// GaloisCoverCechComplex — For a Galois extension among the objects, the tuples of the Galois group name the components of the overlaps of the one-member cover, and reading cochains at them identifies the Čech complex with the cochain complex of the group.
var GaloisCoverCechComplex = galoisCoverCechComplexThm{family.Add(registry.ProofEntry{
	Name: "GaloisCoverCechComplex",
	Key:  "prop_6f91753b88d965bc",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"galois_over(M, L, L')",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
		},
		Conclusion: "(∀n:num. " +
			"    overlap_decomposition(field_etale_site(M, K), " +
			"        «cover», " +
			"        n, " +
			"        {galois_overlap_tuple(L, L', n, u):prod(num, " +
			"                num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) | " +
			"            u:(num → permutation(A)) | " +
			"            u ∈ group_tuples(galois_group(M, L, L'), n)})) ∧ " +
			"group_module(R, galois_group(M, L, L'), F(L'), «galoisAction») ∧ " +
			"cochain_map(R, «cech», «groupCochains», galois_cech_comparison(M, L, L', F(L').zero)) ∧ " +
			"(∀n:num. " +
			"    module_isomorphism(R, " +
			"        complex_module(«cech», n), " +
			"        complex_module(«groupCochains», n), " +
			"        galois_cech_comparison(M, L, L', F(L').zero, n)))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "cech", Text: "site_cech_complex(R, field_etale_site(M, K), F, res, «cover»)"},
			{Name: "groupCochains", Text: "group_cochain_complex(R, " +
				"    galois_group(M, L, L'), " +
				"    F(L'), " +
				"    «galoisAction»)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, E *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		lo, eo, le, galois, presheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"Galois components identify the two cochain complexes degree by degree",
			SplitConjAll(
				Case(
					"every overlap has its Galois component and a unique factor arrow",
					By(ambient, lo, eo, le, galois, At(galoisCoverOverlapDecomposition, M, K, L, E))),
				Case(
					"the section module carries the action by automorphisms",
					By(ambient, lo, eo, le, presheaf, At(GaloisCoverSectionsModule, M, K, L, E, R, F, res))),
				Case(
					"the comparison is a cochain map",
					By(ambient, lo, eo, le, presheaf, At(galoisComparisonCochainMap, M, K, L, E, R, F, res))),
				Case(
					"the comparison is a module isomorphism in each degree",
					By(ambient, lo, eo, le, presheaf, galois, At(galoisComparisonIsomorphism, M, K, L, E, R, F, res)))))
	}),
	Reading: "The product of the Galois group is composition applying the right factor first, " +
		"and the action σ ↦ res of the automorphism of the object L' induced by σ is a left action " +
		"for it; for the sheaf of units it is σ itself. With these the 1-cocycle rule read through " +
		"the comparison is f(στ) = f(σ) + σ·f(τ), field_automorphism.Hilbert90Cocycle's rule " +
		"written additively, and the 0-cocycles are the invariants. No hypothesis on M or K beyond " +
		"the two objects is used: the category laws come with the presheaf, and normality replaces " +
		"an algebraically closed M. The presheaf need not be a sheaf. At L' = L the group is trivial.",
})}
