package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// targetSection is the section type of a second sheaf, the statement letter E;
// the member closures below name their object binder E.
type targetSection = E

// fieldEtaleShortExactStalks — a short exact sequence of sheaves on the field site
// is short exact on the stalks at its point, which is conservative alone.
var fieldEtaleShortExactStalks = fieldEtaleShortExactStalksThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleShortExactStalks", Key: "prop_4ddd11784cab1b2d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀T:(set(A) → module_ops(B, I)). " +
			"∀rt:(morphism_triple(set(A), A → A) → I → I). " +
			"∀f:(set(A) → D → E). " +
			"∀p:(set(A) → E → I).",
		Hypotheses: []string{"algebraically_closed_field(M)", "subfield(M, K)", "«shortExact»"},
		Conclusion: "short_exact_modules(R, «stalk», «targetStalk», «thirdStalk», «map», «project»)",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "project", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). T(U).carrier, " +
				"    rt, " +
				"    p)"},
			{Name: "shortExact", Text: "site_short_exact(R, " +
				"    field_etale_site(M, K), " +
				"    field_etale_coverage(M, K), " +
				"    F, " +
				"    res, " +
				"    G, " +
				"    rest, " +
				"    T, " +
				"    rt, " +
				"    f, " +
				"    p)"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "thirdStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    T, " +
				"    rt)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, E]],
		rest *Arrow2[fieldEtaleArrow, E, E],
		T *Arrow[Set[A], ModuleOps[B, I]],
		rt *Arrow2[fieldEtaleArrow, I, I],
		f *Arrow2[Set[A], D, E],
		p *Arrow2[Set[A], E, I],
		closed, base, exact Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		X := a.TermAs[Set[Bool]]("{⊤}")
		lifts := a.TermAs[Fun3[Bool, Set[A], Fun[A, A], Bool]]("λx:bool. field_etale_lifts(M, K)")
		push := a.TermAs[Fun3[Bool, fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("λx:bool. field_etale_push")
		coverage := a.Have(
			"covering families give a coverage",
			"coverage(field_etale_site(M, K), field_etale_coverage(M, K))",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleCoverageOn, M, K)))
		point := a.Have(
			"the lifts form a point",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		conservative := a.Have(
			"one copy of the point is conservative",
			"conservative_points(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    {⊤}, "+
				"    λx:bool. field_etale_lifts(M, K), "+
				"    λx:bool. field_etale_push)",
			BySets(ambient, point, At(field_etale_site.FieldEtaleConservative, M, K, X)))
		parts := a.Conjuncts(
			a.Unfolded(exact, site.SiteShortExactDef),
			"left sheaf",
			"middle sheaf",
			"right sheaf",
			"left sheaf map",
			"right sheaf map",
			"objectwise injectivity and middle exactness",
			"local surjectivity")
		stalks := a.Have(
			"the stalk sequence at the point is exact",
			"∀x:bool. x ∈ {⊤} ⇒ short_exact_modules(R, «stalk», «targetStalk», «thirdStalk», «map», «project»)",
			By(
				coverage,
				conservative,
				exact,
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				parts[4],
				site_points.ExactIffStalks.At(R, C, J, X, lifts, push, F, res, G, rest, T, rt, f, p)))
		a.Show(
			"the point is the sole member of the family",
			BySets(stalks.At(a.TermAs[Bool]("⊤"))))
	}),
})}

// fieldEtaleAbsoluteShortExact — a short exact sequence of sheaves gives a short
// exact sequence of the Galois cochain complexes of their stalks: the stalks
// form a short exact sequence of discrete modules of the Galois group.
var fieldEtaleAbsoluteShortExact = fieldEtaleAbsoluteShortExactThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteShortExact", Key: "prop_4d8fc5e781a46d19",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀T:(set(A) → module_ops(B, I)). " +
			"∀rt:(morphism_triple(set(A), A → A) → I → I). " +
			"∀f:(set(A) → D → E). " +
			"∀p:(set(A) → E → I). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"«shortExact»",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    «sourceAbsolute», " +
			"    «targetAbsolute», " +
			"    «thirdAbsolute», " +
			"    «cochains», " +
			"    «projection»)",
		Abbrev: Abbrev{
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "cochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    «map»(c(t))"},
			{Name: "project", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). T(U).carrier, " +
				"    rt, " +
				"    p)"},
			{Name: "projection", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"λt:(num → permutation(A)). " +
				"    «project»(c(t))"},
			{Name: "shortExact", Text: "site_short_exact(R, " +
				"    field_etale_site(M, K), " +
				"    field_etale_coverage(M, K), " +
				"    F, " +
				"    res, " +
				"    G, " +
				"    rest, " +
				"    T, " +
				"    rt, " +
				"    f, " +
				"    p)"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "sourceAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «targetStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "thirdStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    T, " +
				"    rt)"},
			{Name: "thirdAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «thirdStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		T *Arrow[Set[A], ModuleOps[B, I]],
		rt *Arrow2[fieldEtaleArrow, I, I],
		f *Arrow2[Set[A], D, targetSection],
		p *Arrow2[Set[A], targetSection, I],
		E *Expr[Set[A]],
		closed, base, exact, eo Fact,
	) {
		type TargetStalk = Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]
		type ThirdStalk = Set[Prod[Set[A], Prod[Fun[A, A], I]]]
		M := a.TermAs[FieldOps[A]]("M")
		N1 := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		N2 := a.TermAs[ModuleOps[B, TargetStalk]]("«targetStalk»")
		N3 := a.TermAs[ModuleOps[B, ThirdStalk]]("«thirdStalk»")
		α := a.TermAs[Fun2[Permutation[A], fieldStalkValue, fieldStalkValue]](
			"site_stalk_action(field_etale_lift_action)")
		β := a.TermAs[Fun2[Permutation[A], TargetStalk, TargetStalk]](
			"site_stalk_action(field_etale_lift_action)")
		γ := a.TermAs[Fun2[Permutation[A], ThirdStalk, ThirdStalk]](
			"site_stalk_action(field_etale_lift_action)")
		i := a.TermAs[Fun[fieldStalkValue, TargetStalk]]("«map»")
		q := a.TermAs[Fun[TargetStalk, ThirdStalk]]("«project»")
		parts := a.Conjuncts(
			a.Unfolded(exact, site.SiteShortExactDef),
			"F is a sheaf",
			"G is a sheaf",
			"T is a sheaf",
			"f is a map of sheaves",
			"p is a map of sheaves",
			"f is one-to-one and the sections are exact at G",
			"p is locally onto")
		presheaves := a.Conjuncts(
			a.Have(
				"the three sheaves are presheaves of modules",
				"module_site_presheaf(R, field_etale_site(M, K), F, res) ∧ "+
					"module_site_presheaf(R, field_etale_site(M, K), G, rest) ∧ "+
					"module_site_presheaf(R, field_etale_site(M, K), T, rt)",
				By(
					a.Unfolded(parts[0], site.ModuleSiteSheafDef),
					a.Unfolded(parts[1], site.ModuleSiteSheafDef),
					a.Unfolded(parts[2], site.ModuleSiteSheafDef))),
			"F is a presheaf",
			"G is a presheaf",
			"T is a presheaf")
		subE := a.Have(
			"E is a subfield of M",
			"subfield(M, E)",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		left := a.Have(
			"the map of stalks f induces commutes with the Galois action",
			"group_module_homomorphism(R, "+
				"    galois_group(M, E, separable_closure(M, E)), "+
				"    «stalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «targetStalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «map»)",
			By(
				ambient,
				closed,
				base,
				presheaves[0],
				presheaves[1],
				parts[3],
				eo,
				At(fieldEtaleAbsoluteStalkMap, M, K, R, F, res, G, rest, f, E)))
		right := a.Have(
			"the map of stalks p induces commutes with the Galois action",
			"group_module_homomorphism(R, "+
				"    galois_group(M, E, separable_closure(M, E)), "+
				"    «targetStalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «thirdStalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «project»)",
			By(
				ambient,
				closed,
				base,
				presheaves[1],
				presheaves[2],
				parts[4],
				eo,
				At(fieldEtaleAbsoluteStalkMap, M, K, R, G, rest, T, rt, p, E)))
		stalks := a.Have(
			"the stalks form a short exact sequence",
			"short_exact_modules(R, «stalk», «targetStalk», «thirdStalk», «map», «project»)",
			By(
				ambient,
				closed,
				base,
				exact,
				At(fieldEtaleShortExactStalks, M, K, R, F, res, G, rest, T, rt, f, p)))
		discrete := a.Have(
			"the Galois action on the stalk of G is discrete",
			"galois_discrete(M, E, «targetStalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, parts[1], eo, At(fieldEtaleStalkDiscrete, M, K, R, G, rest, E)))
		a.Show(
			"a short exact sequence of modules with a discrete middle term",
			By(
				ambient,
				closed,
				subE,
				left,
				right,
				stalks,
				discrete,
				At(galois_cohomology.GaloisCochainsShortExact, M, E, R, N1, N2, N3, α, β, γ, i, q)))
	}),
})}

// fieldEtaleAbsoluteZeroSections — the sections of a sheaf over an object targetSection are its
// Galois cohomology in degree zero: the germ map onto the germs the whole
// group fixes, followed by the inverse of evaluation at the empty tuple.
var fieldEtaleAbsoluteZeroSections = fieldEtaleAbsoluteZeroSectionsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteZeroSections", Key: "prop_190f8f6ce782597c",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "module_isomorphism(R, F(E), «Hzero», «zeroCompare») ∧ " +
			"module_isomorphism(R, «Hzero», «fibre», induced_map(«eval»)) ∧ " +
			"module_isomorphism(R, F(E), «fibre», «germE»)",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "Hzero", Text: "cohomology_module( " +
				"    galois_cochain_complex(R, M, E, «stalk», site_stalk_action(field_etale_lift_action)), 0)"},
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "eval", Text: "λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"    c(λj:num. «abs».one)"},
			{Name: "fibre", Text: "restrict_module(«stalk», " +
				"    group_invariants(«abs», «stalk».carrier, site_stalk_action(field_etale_lift_action)))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "germE", Text: "«germ»(E, «inclusion of»(E))"},
			{Name: "unEval", Text: "inverse_on(«Hzero».carrier, induced_map(«eval»))"},
			{Name: "zeroCompare", Text: "«unEval» ∘ «germE»"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E *Expr[Set[A]],
		closed, base, sheaf, obj Fact,
	) {
		type Cochain = Fun[Fun[Nat, Permutation[A]], fieldStalkValue]
		M := a.TermAs[FieldOps[A]]("M")
		fibre := a.TermAs[ModuleOps[B, D]]("F(E)")
		invariants := a.TermAs[ModuleOps[B, fieldStalkValue]]("«fibre»")
		N := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		H0 := a.TermAs[ModuleOps[B, Set[Cochain]]]("«Hzero»")
		act := a.TermAs[Fun2[Permutation[A], fieldStalkValue, fieldStalkValue]](
			"site_stalk_action(field_etale_lift_action)")
		germ := a.TermAs[Fun[D, fieldStalkValue]]("«germE»")
		eval := a.TermAs[Fun[Set[Cochain], fieldStalkValue]]("induced_map(«eval»)")
		unEval := a.TermAs[Fun[fieldStalkValue, Set[Cochain]]]("«unEval»")
		presheaf := a.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		subfield := a.Have(
			"the object E is a subfield of M",
			"subfield(M, E)",
			By(obj, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		action := a.Have(
			"the absolute Galois group acts linearly on the stalk",
			"group_module(R, «abs», «stalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, presheaf, obj, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E)))
		section := a.Have(
			"the germ map identifies sections over E with the absolute invariants",
			"module_isomorphism(R, F(E), «fibre», «germE»)",
			By(
				ambient,
				closed,
				base,
				sheaf,
				obj,
				set_order.SubsetRefl.At(E),
				At(fieldEtaleStalkInvariantModule, M, K, R, F, res, E, E)))
		evaluation := a.Have(
			"evaluation identifies absolute degree-zero cohomology with the absolute invariants",
			"module_isomorphism(R, «Hzero», «fibre», induced_map(«eval»))",
			By(
				ambient,
				closed,
				subfield,
				action,
				At(galois_cohomology.GaloisCohomologyZero, M, E, R, N, act),
				galois_cohomology.GaloisCohomologyDef))
		inverse := a.Have(
			"the inverse of evaluation is an isomorphism onto degree-zero cohomology",
			"module_isomorphism(R, «fibre», «Hzero», «unEval»)",
			By(evaluation, At(module_homomorphism.IsomorphismInverse, R, H0, invariants, eval)))
		a.Show(
			"the inverse evaluation of the germ gives the desired isomorphism",
			By(
				section,
				evaluation,
				inverse,
				At(module_homomorphism.IsomorphismCompose, R, fibre, invariants, H0, germ, unEval)))
	}),
})}

// fieldEtaleAbsoluteZeroSectionsNaturality — the identification of the sections
// over targetSection with the Galois cohomology in degree zero commutes with a map of
// sheaves.
var fieldEtaleAbsoluteZeroSectionsNaturality = fieldEtaleAbsoluteZeroSectionsNaturalityThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteZeroSectionsNaturality", Key: "prop_6263711d20ec0665",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀f:(set(A) → D → E). " +
			"∀E:set(A). " +
			"∀s:D.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), G, rest)",
			"site_sheaf_map(R, field_etale_site(M, K), F, res, G, rest, f)",
			"E ∈ field_etale_site(M, K).objects",
			"s ∈ F(E).carrier",
		},
		Conclusion: "cohomology_map(«targetAbsolute», «cochains», 0, «zeroCompare»(s)) = " +
			"«targetCompare»(f(E, s))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "Hzero", Text: "cohomology_module( " +
				"    galois_cochain_complex(R, M, E, «stalk», site_stalk_action(field_etale_lift_action)), 0)"},
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "cochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    «map»(c(t))"},
			{Name: "eval", Text: "λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"    c(λj:num. «abs».one)"},
			{Name: "fibre", Text: "restrict_module(«stalk», " +
				"    group_invariants(«abs», «stalk».carrier, site_stalk_action(field_etale_lift_action)))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "germE", Text: "«germ»(E, «inclusion of»(E))"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «targetStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "mapZero", Text: "cohomology_map(«targetAbsolute», «cochains», 0)"},
			{Name: "sourceAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "targetHzero", Text: "cohomology_module(«targetAbsolute», 0)"},
			{Name: "targetEval", Text: "λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"    c(λj:num. «abs».one)"},
			{Name: "targetUnEval", Text: "inverse_on(«targetHzero».carrier, induced_map(«targetEval»))"},
			{Name: "targetGerm", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest)"},
			{Name: "targetGermE", Text: "«targetGerm»(E, «inclusion of»(E))"},
			{Name: "targetCompare", Text: "«targetUnEval» ∘ «targetGermE»"},
			{Name: "targetFibre", Text: "restrict_module(«targetStalk», " +
				"    group_invariants(«abs», «targetStalk».carrier, site_stalk_action(field_etale_lift_action)))"},
			{Name: "unEval", Text: "inverse_on(«Hzero».carrier, induced_map(«eval»))"},
			{Name: "zeroCompare", Text: "«unEval» ∘ «germE»"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		f *Arrow2[Set[A], D, targetSection],
		E *Expr[Set[A]],
		s *Expr[D],
		closed, base, source, target, sheafMap, obj, inS Fact,
	) {
		type Source = Fun[Fun[Nat, Permutation[A]], fieldStalkValue]
		type TargetValue = Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]
		type Target = Fun[Fun[Nat, Permutation[A]], TargetValue]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		Q := a.TermAs[chain_complex.ComplexOps[B, Source]]("«sourceAbsolute»")
		T := a.TermAs[chain_complex.ComplexOps[B, Target]]("«targetAbsolute»")
		cochains := a.TermAs[Fun2[Nat, Source, Target]]("«cochains»")
		eval := a.TermAs[Fun[Source, fieldStalkValue]]("«eval»")
		targetEval := a.TermAs[Fun[Target, TargetValue]]("«targetEval»")
		stalkMap := a.TermAs[Fun[fieldStalkValue, TargetValue]]("«map»")
		n := a.TermAs[Nat]("0")
		point := a.Have(
			"the lifts form the point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		inclusion := a.TermAs[Fun[A, A]]("«inclusion of»(E)")
		lift := a.Have(
			"the inclusion of E is a lift",
			"«inclusion of»(E) ∈ field_etale_lifts(M, K, E)",
			By(ambient, base, obj, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, E)))
		from := a.Have(
			"the source sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(source, site.ModuleSiteSheafDef)))
		to := a.Have(
			"the target sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), G, rest)",
			By(a.Unfolded(target, site.ModuleSiteSheafDef)))
		germs := a.Have(
			"the stalk map on the inclusion lift is the germ of the mapped section",
			"«map»(«germE»(s)) = «targetGermE»(f(E, s))",
			Derive(func(b *Argument) {
				germ := b.Have(
					"the map on stalks takes representatives to their image sections",
					Statement{
						Binders: "∀U:set(A). ∀x:(A → A). ∀t:D.",
						Hypotheses: []string{
							"U ∈ field_etale_site(M, K).objects",
							"x ∈ field_etale_lifts(M, K, U)",
							"t ∈ F(U).carrier",
						},
						Conclusion: "«map»(«germ»(U, x, t)) = «targetGerm»(U, x, f(U, t))",
					},
					By(
						site_points.SitePointFiltering.Read(point),
						from,
						to,
						sheafMap,
						At(site_points.StalkMapLinear, R, C, P, push, F, res, G, rest, f)))
				b.Show(
					"apply germ naturality at the inclusion",
					By(obj, lift, inS, germ.At(E, inclusion, s)))
			}))
		sourceIso := a.Conjuncts(
			a.Have(
				"the source absolute degree-zero cohomology identifies with sections",
				"module_isomorphism(R, F(E), «Hzero», «zeroCompare») ∧ "+
					"module_isomorphism(R, «Hzero», «fibre», induced_map(«eval»)) ∧ "+
					"module_isomorphism(R, F(E), «fibre», «germE»)",
				By(ambient, closed, base, source, obj, At(fieldEtaleAbsoluteZeroSections, M, K, R, F, res, E))),
			"source sections identify with degree-zero cohomology",
			"source evaluation is an isomorphism",
			"source germ is an isomorphism on invariants")
		targetIso := a.Conjuncts(
			a.Have(
				"the target absolute degree-zero cohomology identifies with sections",
				"module_isomorphism(R, G(E), «targetHzero», «targetCompare») ∧ "+
					"module_isomorphism(R, «targetHzero», «targetFibre», induced_map(«targetEval»)) ∧ "+
					"module_isomorphism(R, G(E), «targetFibre», «targetGermE»)",
				By(ambient, closed, base, target, obj, At(fieldEtaleAbsoluteZeroSections, M, K, R, G, rest, E))),
			"target sections identify with degree-zero cohomology",
			"target evaluation is an isomorphism",
			"target germ is an isomorphism on invariants")
		subfieldE := a.Have(
			"E is a subfield of M",
			"subfield(M, E)",
			By(obj, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		N := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		NT := a.TermAs[ModuleOps[B, TargetValue]]("«targetStalk»")
		act := a.TermAs[Fun2[Permutation[A], fieldStalkValue, fieldStalkValue]](
			"site_stalk_action(field_etale_lift_action)")
		actT := a.TermAs[Fun2[Permutation[A], TargetValue, TargetValue]](
			"site_stalk_action(field_etale_lift_action)")
		sourceModule := a.Have(
			"the Galois group acts on the stalk of F",
			"group_module(R, «abs», «stalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, from, obj, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E)))
		targetModule := a.Have(
			"the Galois group acts on the stalk of G",
			"group_module(R, «abs», «targetStalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, to, obj, At(fieldEtaleStalkGroupModule, M, K, R, G, rest, E)))
		equivariant := a.Have(
			"the map of stalks commutes with the Galois action",
			"group_module_homomorphism(R, "+
				"    «abs», "+
				"    «stalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «targetStalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «map»)",
			By(
				ambient,
				closed,
				base,
				from,
				to,
				sheafMap,
				obj,
				At(fieldEtaleAbsoluteStalkMap, M, K, R, F, res, G, rest, f, E)))
		sourceComplex := a.Have(
			"the source absolute cochains form a complex",
			"cochain_complex(R, «sourceAbsolute»)",
			By(
				ambient,
				closed,
				subfieldE,
				sourceModule,
				At(galois_cohomology.GaloisCochainComplex, M, E, R, N, act)))
		targetComplex := a.Have(
			"the target absolute cochains form a complex",
			"cochain_complex(R, «targetAbsolute»)",
			By(
				ambient,
				closed,
				subfieldE,
				targetModule,
				At(galois_cohomology.GaloisCochainComplex, M, E, R, NT, actT)))
		maps := a.Have(
			"the coefficientwise stalk map commutes with the absolute differentials",
			"cochain_map(R, «sourceAbsolute», «targetAbsolute», «cochains»)",
			By(
				ambient,
				closed,
				subfieldE,
				equivariant,
				At(galois_cohomology.GaloisCoefficientCochainMap, M, E, R, N, NT, act, actT, stalkMap)))
		square := a.Have(
			"evaluation at the empty tuple commutes with the coefficientwise stalk map",
			Statement{
				Binders: "∀c:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))).",
				Hypotheses: []string{
					"c ∈ cocycles(«sourceAbsolute», 0)",
				},
				Conclusion: "«targetEval»(«cochains»(0, c)) = «map»(«eval»(c))",
			},
			Basic())
		evalSquare := a.Have(
			"the evaluations on degree-zero classes commute with the map of stalks",
			Statement{
				Binders: "∀z:set((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))).",
				Hypotheses: []string{
					"z ∈ «Hzero».carrier",
				},
				Conclusion: "induced_map(«targetEval», «mapZero»(z)) = «map»(induced_map(«eval», z))",
			},
			By(
				sourceComplex,
				targetComplex,
				maps,
				square,
				At(
					sheaf_cohomology.CohomologyZeroEvaluationNaturality,
					R,
					Q,
					T,
					cochains,
					eval,
					targetEval,
					stalkMap)))
		fibreMap := a.Have(
			"the map of sheaves is linear on the sections over E",
			"module_homomorphism(R, F(E), G(E), f(E))",
			By(obj, sheafMap, site.SiteSheafMapDef.At(R, C, F, res, G, rest, f)))
		H0map := a.Have(
			"the map of degree-zero cohomology is linear",
			"module_homomorphism(R, «Hzero», «targetHzero», «mapZero»)",
			Simp(Fwd(cochain_complex.CohomologyModuleDef)),
			By(sourceComplex, targetComplex, maps, cochain_complex.CohomologyMapHom.At(R, Q, T, cochains, n)))
		sourceGerm := a.TermAs[Fun[D, fieldStalkValue]]("«germE»")
		targetGerm := a.TermAs[Fun[targetSection, TargetValue]]("«targetGermE»")
		sourceFibre := a.TermAs[ModuleOps[B, fieldStalkValue]]("«fibre»")
		targetFibre := a.TermAs[ModuleOps[B, TargetValue]]("«targetFibre»")
		sourceH0 := a.TermAs[ModuleOps[B, Set[Source]]]("«Hzero»")
		targetH0 := a.TermAs[ModuleOps[B, Set[Target]]]("«targetHzero»")
		sourceEvaluation := a.TermAs[Fun[Set[Source], fieldStalkValue]]("induced_map(«eval»)")
		targetEvaluation := a.TermAs[Fun[Set[Target], TargetValue]]("induced_map(«targetEval»)")
		sourceGermLinear := a.Have(
			"the source section germ is linear on its invariant module",
			"module_homomorphism(R,F(E),«fibre»,«germE»)",
			By(
				sourceIso[2],
				module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(E), sourceFibre, sourceGerm)))
		targetGermLinear := a.Have(
			"the target section germ is linear on its invariant module",
			"module_homomorphism(R,G(E),«targetFibre»,«targetGermE»)",
			By(
				targetIso[2],
				module_homomorphism.ModuleIsomorphismDef.At(R, G.Apply(E), targetFibre, targetGerm)))
		sourceOnto := a.Have(
			"source evaluation has image the source invariant module",
			"image(induced_map(«eval»),«Hzero».carrier)=«fibre».carrier",
			By(
				sourceIso[1],
				module_homomorphism.ModuleIsomorphismDef.At(R, sourceH0, sourceFibre, sourceEvaluation)))
		targetOnto := a.Have(
			"target evaluation has image the target invariant module",
			"image(induced_map(«targetEval»),«targetHzero».carrier)=«targetFibre».carrier",
			By(
				targetIso[1],
				module_homomorphism.ModuleIsomorphismDef.At(R, targetH0, targetFibre, targetEvaluation)))
		targetInjective := a.Have(
			"target evaluation is injective on cohomology classes",
			"injective_on(«targetHzero».carrier,induced_map(«targetEval»))",
			By(
				targetIso[1],
				module_homomorphism.ModuleIsomorphismDef.At(R, targetH0, targetFibre, targetEvaluation)))

		sourceComparison := a.TermAs[Fun[D, Set[Source]]]("«zeroCompare»")
		targetComparison := a.TermAs[Fun[targetSection, Set[Target]]]("«targetCompare»")
		sourceLinear := a.Have(
			"the source comparison to degree zero is linear",
			"module_homomorphism(R,F(E),«Hzero»,«zeroCompare»)",
			By(
				sourceIso[0],
				module_homomorphism.ModuleIsomorphismDef.At(R, F.Apply(E), sourceH0, sourceComparison)))
		targetLinear := a.Have(
			"the target comparison to degree zero is linear",
			"module_homomorphism(R,G(E),«targetHzero»,«targetCompare»)",
			By(
				targetIso[0],
				module_homomorphism.ModuleIsomorphismDef.At(R, G.Apply(E), targetH0, targetComparison)))
		a.Show(
			"the two paths in the degree-zero cohomology square have the same evaluation",
			Derive(func(b *Argument) {
				sectionImage := b.Have(
					"the mapped section belongs to G(E)",
					"f(E, s) ∈ G(E).carrier",
					By(inS, module_homomorphism.HomIn.Read(fibreMap).AsFact().At(s)))
				sourceClass := b.Have(
					"the source comparison gives a degree-zero class",
					"«zeroCompare»(s) ∈ «Hzero».carrier",
					By(inS, module_homomorphism.HomIn.Read(sourceLinear).AsFact().At(s)))
				class := b.TermAs[Set[Source]]("«zeroCompare»(s)")
				carriers := b.Have(
					"both classes of the desired equality lie in target degree-zero cohomology",
					"«mapZero»(«zeroCompare»(s)) ∈ «targetHzero».carrier ∧ "+
						"«targetCompare»(f(E, s)) ∈ «targetHzero».carrier",
					By(
						sourceClass,
						sectionImage,
						module_homomorphism.HomIn.Read(H0map).AsFact().At(class),
						module_homomorphism.HomIn.Read(targetLinear).AsFact().At(f.Apply(E, s))))
				fromImage := b.Have(
					"the germ of s is in the image of source evaluation",
					"«germE»(s) ∈ image(induced_map(«eval»), «Hzero».carrier)",
					sourceOnto.Rw(),
					By(inS, module_homomorphism.HomIn.Read(sourceGermLinear).AsFact().At(s)))
				toImage := b.Have(
					"the germ of the mapped section is in the image of target evaluation",
					"«targetGermE»(f(E, s)) ∈ image(induced_map(«targetEval»), «targetHzero».carrier)",
					targetOnto.Rw(),
					By(sectionImage, module_homomorphism.HomIn.Read(targetGermLinear).AsFact().At(f.Apply(E, s))))
				sourceInverse := GroupPremises(fromImage, functions.InverseOnRight.At(
					b.TermAs[Set[Set[Source]]]("«Hzero».carrier"),
					sourceEvaluation,
					b.TermAs[fieldStalkValue]("«germE»(s)")))
				targetInverse := GroupPremises(toImage, functions.InverseOnRight.At(
					b.TermAs[Set[Set[Target]]]("«targetHzero».carrier"),
					targetEvaluation,
					b.TermAs[TargetValue]("«targetGermE»(f(E, s))")))
				fromValue := b.Have(
					"source evaluation sends the inverse lift back to the germ",
					"induced_map(«eval», «unEval»(«germE»(s))) = «germE»(s)",
					By(Normalized, sourceInverse))
				toValue := b.Have(
					"target evaluation sends the inverse lift back to the germ",
					"induced_map(«targetEval», «targetUnEval»(«targetGermE»(f(E,s)))) = «targetGermE»(f(E,s))",
					By(Normalized, targetInverse))
				fromEvaluation := b.Have(
					"evaluating the source comparison gives the germ of s",
					"induced_map(«eval», «zeroCompare»(s)) = «germE»(s)",
					Simp(Fwd(functions.ComposeApply), Fwd(fromValue)),
					Basic())
				toEvaluation := b.Have(
					"evaluating the target comparison gives the germ of the mapped section",
					"induced_map(«targetEval», «targetCompare»(f(E, s))) = «targetGermE»(f(E, s))",
					Simp(Fwd(functions.ComposeApply), Fwd(toValue)),
					Basic())
				same := b.Have(
					"the two classes have the same evaluation",
					"induced_map(«targetEval», «mapZero»(«zeroCompare»(s))) = "+
						"induced_map(«targetEval», «targetCompare»(f(E, s)))",
					By(inS, sourceClass, germs, evalSquare.At(class), fromEvaluation, toEvaluation))
				b.Show(
					"evaluation is injective on the target classes",
					By(
						carriers,
						same,
						targetInjective,
						functions.InjectiveOnDef.At(b.TermAs[Set[Set[Target]]]("«targetHzero».carrier"), targetEvaluation)))
			}))
	}),
})}

// fieldEtaleAbsoluteTransportExactness — an isomorphism of sheaves carries
// exactness of the Galois cochains of one stalk in a degree to the other:
// composing with the isomorphism of stalks is a bijection of Galois cochains.
var fieldEtaleAbsoluteTransportExactness = fieldEtaleAbsoluteTransportExactnessThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteTransportExactness", Key: "prop_abfdfa652269dc62",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A)→module_ops(B,E)). " +
			"∀rest:(morphism_triple(set(A), A → A)→E→E). " +
			"∀f:(set(A)→D→E). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M,K)",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),F,res)",
			"module_site_sheaf(R,field_etale_site(M, K),field_etale_coverage(M, K),G,rest)",
			"site_sheaf_map(R,field_etale_site(M, K),F,res,G,rest,f)",
			"∀U:set(A). U∈field_etale_site(M, K).objects ⇒ module_isomorphism(R,F(U),G(U),f(U))",
			"E∈field_etale_site(M, K).objects",
			"cocycles(«sourceAbsolute»,n)=coboundaries(«sourceAbsolute»,n)",
		},
		Conclusion: "cocycles(«targetAbsolute»,n)=coboundaries(«targetAbsolute»,n)",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "sourceAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetAbsolute", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «targetStalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
			{Name: "cochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
				"λt:(num → permutation(A)). " +
				"    «map»(c(t))"},
			{Name: "inverseCochains", Text: "λn:num. " +
				"λc:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
				"λt:(num → permutation(A)). " +
				"    inverse_on(«stalk».carrier, «map», c(t))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		f *Arrow2[Set[A], D, targetSection],
		E *Expr[Set[A]],
		n *Expr[Nat],
		closed, base, source, target, maps, isos, obj, exact Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type TargetStalk = Set[Prod[Set[A], Prod[Fun[A, A], targetSection]]]
		type SourceCochain = Fun[Tuple, fieldStalkValue]
		type TargetCochain = Fun[Tuple, TargetStalk]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		J := a.TermAs[Fun2[Set[A], Set[fieldEtaleArrow], Bool]]("field_etale_coverage(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		Q1 := a.TermAs[chain_complex.ComplexOps[B, SourceCochain]]("«sourceAbsolute»")
		Q2 := a.TermAs[chain_complex.ComplexOps[B, TargetCochain]]("«targetAbsolute»")
		mapsQ := a.TermAs[Fun2[Nat, SourceCochain, TargetCochain]]("«cochains»")
		N := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		act := a.TermAs[Fun2[Permutation[A], fieldStalkValue, fieldStalkValue]](
			"site_stalk_action(field_etale_lift_action)")
		point := a.Have(
			"the lifts define the field site point",
			"site_point( "+
				"    field_etale_site(M, K),field_etale_coverage(M, K),field_etale_lifts(M, K),field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		cat := a.Have(
			"the base is a category",
			"category(field_etale_site(M, K))",
			By(
				ambient,
				closed,
				base,
				At(field_etale_site.FieldEtaleCoverageOn, M, K),
				site.CoverageDef.At(C, J)))
		from := a.Have(
			"the source sheaf is a module presheaf",
			"module_site_presheaf(R,field_etale_site(M, K),F,res)",
			By(a.Unfolded(source, site.ModuleSiteSheafDef)))
		to := a.Have(
			"the target sheaf is a module presheaf",
			"module_site_presheaf(R,field_etale_site(M, K),G,rest)",
			By(a.Unfolded(target, site.ModuleSiteSheafDef)))
		iso := a.Have(
			"the map of stalks is an isomorphism",
			"module_isomorphism(R,«stalk»,«targetStalk»,«map»)",
			By(
				point,
				cat,
				from,
				to,
				maps,
				isos,
				site_points.SitePointFiltering.Read(point),
				site.SiteSheafIsomorphismDef.At(R, C, F, res, G, rest, f),
				At(site_points.SiteStalkMapIsomorphism, R, C, P, push, F, res, G, rest, f)))
		inj := a.Have(
			"the stalk map is injective",
			"injective_on(«stalk».carrier,«map»)",
			By(iso, module_homomorphism.ModuleIsomorphismDef))
		surj := a.Have(
			"the stalk map is onto",
			"image(«map»,«stalk».carrier)=«targetStalk».carrier",
			By(iso, module_homomorphism.ModuleIsomorphismDef))
		subE := a.Have(
			"E is a subfield of M",
			"subfield(M, E)",
			By(obj, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		NT := a.TermAs[ModuleOps[B, TargetStalk]]("«targetStalk»")
		actT := a.TermAs[Fun2[Permutation[A], TargetStalk, TargetStalk]](
			"site_stalk_action(field_etale_lift_action)")
		stalkMap := a.TermAs[Fun[fieldStalkValue, TargetStalk]]("«map»")
		inverse := a.TermAs[Fun[TargetStalk, fieldStalkValue]]("inverse_on(«stalk».carrier, «map»)")
		sourceModule := a.Have(
			"the Galois group acts on the stalk of F",
			"group_module(R, «abs», «stalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, from, obj, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E)))
		targetModule := a.Have(
			"the Galois group acts on the stalk of G",
			"group_module(R, «abs», «targetStalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, to, obj, At(fieldEtaleStalkGroupModule, M, K, R, G, rest, E)))
		equivariant := a.Have(
			"the map of stalks commutes with the Galois action",
			"group_module_homomorphism(R, "+
				"    «abs», "+
				"    «stalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «targetStalk», "+
				"    site_stalk_action(field_etale_lift_action), "+
				"    «map»)",
			By(
				ambient,
				closed,
				base,
				from,
				to,
				maps,
				obj,
				At(fieldEtaleAbsoluteStalkMap, M, K, R, F, res, G, rest, f, E)))
		inverseEquivariant := a.Simplified(GroupPremises(
			equivariant,
			iso,
			At(group_module.GroupModuleIsomorphismInverse, R, a.Term("«abs»"), N, act, NT, actT, stalkMap)))
		complexFrom := a.Have(
			"the Galois cochains of the stalk of F form a complex",
			"cochain_complex(R, «sourceAbsolute»)",
			By(
				ambient,
				closed,
				subE,
				sourceModule,
				At(galois_cohomology.GaloisCochainComplex, M, E, R, N, act)))
		complexTo := a.Have(
			"the Galois cochains of the stalk of G form a complex",
			"cochain_complex(R, «targetAbsolute»)",
			By(
				ambient,
				closed,
				subE,
				targetModule,
				At(galois_cohomology.GaloisCochainComplex, M, E, R, NT, actT)))
		forward := a.Have(
			"composing with the map of stalks is a map of cochain complexes",
			"cochain_map(R, «sourceAbsolute», «targetAbsolute», «cochains»)",
			By(
				ambient,
				closed,
				subE,
				equivariant,
				At(galois_cohomology.GaloisCoefficientCochainMap, M, E, R, N, NT, act, actT, stalkMap)))
		backward := a.Have(
			"composing with its inverse is a map of cochain complexes back",
			"cochain_map(R, «targetAbsolute», «sourceAbsolute», «inverseCochains»)",
			By(
				ambient,
				closed,
				subE,
				inverseEquivariant,
				At(galois_cohomology.GaloisCoefficientCochainMap, M, E, R, NT, N, actT, act, inverse)))
		sourceValues := a.Have(
			"a Galois cochain of the stalk of F takes its values there",
			Statement{
				Binders: "∀k:num. " +
					"∀c:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))). " +
					"∀t:(num → permutation(A)).",
				Hypotheses: []string{
					"c ∈ «sourceAbsolute».terms(k)",
				},
				Conclusion: "c(t) ∈ «stalk».carrier",
			},
			Simp(
				Fwd(galois_cohomology.GaloisCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef),
				Fwd(galois_cohomology.GaloisCochainsDef),
				Fwd(function_module.FunModuleDef)),
			BySets())
		targetValues := a.Have(
			"a Galois cochain of the stalk of G takes its values there",
			Statement{
				Binders: "∀k:num. " +
					"∀c:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))). " +
					"∀t:(num → permutation(A)).",
				Hypotheses: []string{
					"c ∈ «targetAbsolute».terms(k)",
				},
				Conclusion: "c(t) ∈ «targetStalk».carrier",
			},
			Simp(
				Fwd(galois_cohomology.GaloisCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef),
				Fwd(galois_cohomology.GaloisCochainsDef),
				Fwd(function_module.FunModuleDef)),
			BySets())
		intoTerms := a.Have(
			"a cochain map carries terms to terms",
			Statement{
				Binders: "∀k:num. ∀c:((num → permutation(A)) → set(prod(set(A), prod(A → A, D)))).",
				Hypotheses: []string{
					"c ∈ «sourceAbsolute».terms(k)",
				},
				Conclusion: "«cochains»(k, c) ∈ «targetAbsolute».terms(k)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				c := b.FixAs[SourceCochain]("c")
				in := b.Assume()
				linear := b.Have(
					"composing is linear in degree k",
					"module_homomorphism(R, "+
						"    complex_module(«sourceAbsolute», k), "+
						"    complex_module(«targetAbsolute», k), "+
						"    «cochains»(k))",
					By(At(cochain_complex.CochainMapHom.Read(forward), k)))
				member := b.Have(
					"c is in the degree module",
					"c ∈ complex_module(«sourceAbsolute», k).carrier",
					Simp(Fwd(chain_complex.ComplexModuleDef)),
					By(in))
				b.Show(
					"its image is in the degree module of G",
					Simp(Fwd(chain_complex.ComplexModuleDef)),
					By(module_homomorphism.HomIn.Read(linear).At(b.MemberOf[on.Any](c, member))))
			}))
		backTerms := a.Have(
			"composing with the inverse carries terms to terms",
			Statement{
				Binders: "∀c:((num → permutation(A)) → set(prod(set(A), prod(A → A, E)))).",
				Hypotheses: []string{
					"c ∈ «targetAbsolute».terms(n)",
				},
				Conclusion: "«inverseCochains»(n, c) ∈ «sourceAbsolute».terms(n)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[TargetCochain]("c")
				in := b.Assume()
				linear := b.Have(
					"composing with the inverse is linear in degree n",
					"module_homomorphism(R, "+
						"    complex_module(«targetAbsolute», n), "+
						"    complex_module(«sourceAbsolute», n), "+
						"    «inverseCochains»(n))",
					By(At(cochain_complex.CochainMapHom.Read(backward), n)))
				member := b.Have(
					"c is in the degree module",
					"c ∈ complex_module(«targetAbsolute», n).carrier",
					Simp(Fwd(chain_complex.ComplexModuleDef)),
					By(in))
				b.Show(
					"its image is in the degree module of F",
					Simp(Fwd(chain_complex.ComplexModuleDef)),
					By(module_homomorphism.HomIn.Read(linear).At(b.MemberOf[on.Any](c, member))))
			}))
		onto := a.Have(
			"composing with the map of stalks is onto in degree n",
			"image(«cochains»(n), «sourceAbsolute».terms(n)) = «targetAbsolute».terms(n)",
			Derive(func(b *Argument) {
				mapn := b.TermAs[Fun[SourceCochain, TargetCochain]]("«cochains»(n)")
				sourceTerms := b.TermAs[Set[SourceCochain]]("«sourceAbsolute».terms(n)")
				into := b.Have(
					"the images are cochains of G",
					"image(«cochains»(n), «sourceAbsolute».terms(n)) ⊆ «targetAbsolute».terms(n)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						c.FixAs[TargetCochain]("v")
						u, from := c.UnpackAs[SourceCochain](c.Simplified(c.Assume(), Fwd(set_basic.InImage)), "u")
						c.Show(
							"a cochain map carries terms to terms",
							By(from, intoTerms.At(n, u)))
					}))
				lifts := b.Have(
					"every cochain of G is the image of one of F",
					"«targetAbsolute».terms(n) ⊆ image(«cochains»(n), «sourceAbsolute».terms(n))",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						v := c.FixAs[TargetCochain]("v")
						in := c.Assume()
						u := c.TermAs[SourceCochain]("«inverseCochains»(n, v)")
						back := c.Have(
							"the map of stalks undoes its inverse on the values of v",
							"«cochains»(n, «inverseCochains»(n, v)) = v",
							Funext(),
							Derive(func(d *Argument) {
								t := d.FixAs[Tuple]("t")
								value := d.Have(
									"v(t) is an image of the map of stalks",
									"v(t) ∈ image(«map», «stalk».carrier)",
									surj.Rw(),
									By(in, targetValues.At(n, v, t)))
								d.Show(
									"the inverse chooses a preimage",
									By(
										value,
										functions.InverseOnRight.At(d.TermAs[Set[fieldStalkValue]]("«stalk».carrier"), stalkMap,
											d.TermAs[TargetStalk]("v(t)"))))
							}))
						c.Show(
							"v is an image",
							By(in, back, backTerms.At(v), set_image.FunInImage.At(mapn, sourceTerms, u)))
					}))
				b.Show(
					"the two inclusions",
					By(into, lifts, set_order.SubsetAntisym))
			}))
		successor := a.TermAs[Nat]("n + 1")
		injective := a.Have(
			"composing with the map of stalks is one-to-one in degree n + 1",
			"injective_on(«sourceAbsolute».terms(n + 1), «cochains»(n + 1))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[SourceCochain]("u")
				v := b.FixAs[SourceCochain]("v")
				args := b.Conjuncts(
					b.Assume(),
					"u is a cochain of F",
					"v is a cochain of F",
					"the images agree")
				b.Do(Funext())
				t := b.FixAs[Tuple]("t")
				same := b.Have(
					"the map of stalks takes one value at u(t) and v(t)",
					"«map»(u(t)) = «map»(v(t))",
					By(Normalized, args[2]))
				b.Show(
					"the map of stalks is one-to-one",
					inj.Simp(Fwd(functions.InjectiveOnDef)),
					By(same, sourceValues.At(successor, u, t), sourceValues.At(successor, v, t), args[0], args[1], inj))
			}))
		a.Show(
			"the map of stalks carries exactness in degree n",
			By(
				complexFrom,
				complexTo,
				forward,
				onto,
				injective,
				exact,
				cochain_complex.CochainMapTransportsExactness.At(R, Q1, Q2, mapsQ, n)))
	}),
})}

// fieldEtaleGaloisLevelObject — a finite Galois extension of an object of the
// field site is an object.
var fieldEtaleGaloisLevelObject = fieldEtaleGaloisLevelObjectThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleGaloisLevelObject", Key: "prop_5a1a4ba3ad7003f8",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E L:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"subfield(M, L)",
			"E ⊆ L",
			"galois_over(M, E, L)",
		},
		Conclusion: "L ∈ field_etale_site(M, K).objects",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, E, L *Expr[Set[A]],
		closed, base, eo, lf, el, galois Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		ef := a.Have(
			"E is a finite separable extension of K",
			"subfield(M, E) ∧ K ⊆ E ∧ finite_extension(M, K, E) ∧ (∀x:A. x ∈ E ⇒ separable_over(M, K, x))",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		lg := a.Have(
			"L is finite and separable over E",
			"finite_extension(M, E, L) ∧ (∀x:A. x ∈ L ⇒ separable_over(M, E, x))",
			By(galois, galois_correspondence.GaloisOverDef.At(M, E, L)))
		kInL := a.Have(
			"L contains K",
			"K ⊆ L",
			BySets(ef, el))
		finite := a.Have(
			"L is finite over K by the tower law",
			"finite_extension(M, K, L)",
			By(base, ef, lf, el, lg, field_extension.TowerLaw.Read(ambient).At(K, E, L)))
		eWithin := a.Have(
			"E lies within the separable closure over K",
			"E ⊆ separable_closure(M, K)",
			Simp(Fwd(separable_closure.SeparableClosureDef)),
			BySets(ef, field.SubfieldSubset.At(M, E)))
		sep := a.Have(
			"every element of L is separable over K",
			"∀x:A. x ∈ L ⇒ separable_over(M, K, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				inM := b.Have(
					"the element lies in M",
					"x ∈ M.carrier",
					BySets(member, lf, field.SubfieldSubset.At(M, L)))
				alg := b.Have(
					"the element is algebraic over K",
					"algebraic_over(M, K, x)",
					By(
						base,
						lf,
						kInL,
						finite,
						member,
						algebraic_element.FiniteExtensionAlgebraic.Read(ambient).At(K, L, x)))
				inS := b.Have(
					"the element lies in the separable closure over K",
					"x ∈ separable_closure(M, K)",
					By(
						ambient,
						closed,
						base,
						ef,
						eWithin,
						inM,
						alg,
						member,
						lg,
						separable_closure.SeparableOverIntermediate.At(M, K, E, x)))
				b.Show(
					"membership in the separable closure supplies separability",
					BySets(b.Unfolded(inS, separable_closure.SeparableClosureDef)))
			}))
		a.Show(
			"the finite separable extension L is an object of the field site",
			By(lf, kInL, finite, sep, field_etale_site.FieldEtaleObjectIff.At(M, K, L)))
	}),
})}

// fieldEtaleLevelVanishing — At a finite Galois extension L of an object E, the quotient of the Galois group of the separable closure of E by the automorphisms fixing L, acting on the germs they fix, has no cohomology in a positive degree when Gal(L/E) acting on the sections over L has none: the germ map at the inclusion of L identifies the two modules, restriction to L the two groups.
var fieldEtaleLevelVanishing = fieldEtaleLevelVanishingThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLevelVanishing",
	Key:  "prop_46b88320002bc4d1",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E L:set(A). " +
			"∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
			"L ∈ field_etale_site(M, K).objects",
			"E ⊆ L",
			"galois_over(M, E, L)",
			"cocycles(«sections», m + 1) = coboundaries(«sections», m + 1)",
		},
		Conclusion: "cocycles(«level», m + 1) = coboundaries(«level», m + 1)",
		Abbrev: Abbrev{
			{Name: "G", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "H", Text: "field_automorphisms(M, L, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "fixedPart", Text: "restrict_module(«stalk», " +
				"    group_invariants(restrict_group(«G», «H»), " +
				"        «stalk».carrier, " +
				"        site_stalk_action(field_etale_lift_action)))"},
			{Name: "sectionAction", Text: "λσ:permutation(A). " +
				"    res(field_etale_morphism(L, L, permutation_map(σ)))"},
			{Name: "sections", Text: "group_cochain_complex(R, galois_group(M, E, L), F(L), «sectionAction»)"},
			{Name: "restriction", Text: "induced_map(λp:permutation(A). permutation_restrict(L, p))"},
			{Name: "level", Text: "group_cochain_complex(R, " +
				"    quotient_group(«G», «H»), " +
				"    «fixedPart», " +
				"    coset_action(site_stalk_action(field_etale_lift_action)))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E, L *Expr[Set[A]],
		m *Expr[Nat],
		closed, base, sheaf, eo, lo, el, galois, vanishing Fact,
	) {
		type GermSet = Set[Prod[Set[A], Prod[Fun[A, A], D]]]
		type Coset = Set[Permutation[A]]
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		N := a.TermAs[ModuleOps[B, GermSet]]("«stalk»")
		act := a.TermAs[Fun2[Permutation[A], GermSet, GermSet]](
			"site_stalk_action(field_etale_lift_action)")
		Q := a.TermAs[GroupOps[Coset]]("quotient_group(«G», «H»)")
		J := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, E, L)")
		sections := a.TermAs[ModuleOps[B, D]]("F(L)")
		fixed := a.TermAs[ModuleOps[B, GermSet]]("«fixedPart»")
		sectionAct := a.TermAs[Fun2[Permutation[A], D, D]]("«sectionAction»")
		cosetAct := a.TermAs[Fun2[Coset, GermSet, GermSet]](
			"coset_action(site_stalk_action(field_etale_lift_action))")
		restriction := a.TermAs[Fun[Coset, Permutation[A]]]("«restriction»")
		germ := a.TermAs[Fun[D, GermSet]]("«germ»(L, «inclusion of»(L))")
		fields := a.Have(
			"E and L are subfields of M",
			"subfield(M, E) ∧ subfield(M, L)",
			By(
				eo,
				lo,
				field_etale_site.FieldEtaleObjectIff.At(M, K, E),
				field_etale_site.FieldEtaleObjectIff.At(M, K, L)))
		presheaf := a.Have(
			"the sheaf is a presheaf of modules",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		cosets := a.Conjuncts(
			a.Have(
				"the automorphisms fixing L are normal, with quotient Gal(L/E) by restriction",
				"normal_subgroup(«G», «H») ∧ "+
					"group_isomorphism(quotient_group(«G», «H»), galois_group(M, E, L), «restriction») ∧ "+
					"(∀p q:permutation(A). "+
					"    p ∈ «G».carrier ∧ q ∈ «G».carrier ⇒ "+
					"    (left_coset(«G».mul, p, «H») = left_coset(«G».mul, q, «H») ⇔ "+
					"        ∀x:A. x ∈ L ⇒ permutation_map(p, x) = permutation_map(q, x)))",
				By(ambient, closed, fields, el, galois, At(separable_closure.FiniteLevelQuotient, M, E, L))),
			"H is normal",
			"the quotient is Gal(L/E) by restriction",
			"cosets are read on L")
		stalkModule := a.Have(
			"the Galois group acts on the stalk",
			"group_module(R, «G», «stalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, presheaf, eo, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E)))
		quotientModule := a.Conjuncts(
			a.Have(
				"the quotient acts on the germs fixed above L",
				"group_module(R, "+
					"    quotient_group(«G», «H»), "+
					"    «fixedPart», "+
					"    coset_action(site_stalk_action(field_etale_lift_action))) ∧ "+
					"group_homomorphism(«G», quotient_group(«G», «H»), coset_map(«G».mul, «H»)) ∧ "+
					"image(coset_map(«G».mul, «H»), «G».carrier) = quotient_group(«G», «H»).carrier ∧ "+
					"module_homomorphism(R, «fixedPart», «stalk», λx:set(prod(set(A), prod(A → A, D))). x) ∧ "+
					"(∀g:permutation(A). ∀x:set(prod(set(A), prod(A → A, D))). "+
					"    g ∈ «G».carrier ∧ x ∈ «fixedPart».carrier ⇒ "+
					"    site_stalk_action(field_etale_lift_action, g, x) = "+
					"    coset_action(site_stalk_action(field_etale_lift_action), coset_map(«G».mul, «H», g), x))",
				By(
					ambient,
					closed,
					fields,
					el,
					galois,
					stalkModule,
					At(galois_cohomology.LevelQuotientModule, M, E, L, R, N, act))),
			"the quotient acts on the fixed germs",
			"the projection is a homomorphism",
			"the projection is onto",
			"the fixed germs are germs",
			"the group acts through the quotient")
		sectionModule := a.Have(
			"Gal(L/E) acts on the sections over L",
			"group_module(R, galois_group(M, E, L), F(L), «sectionAction»)",
			By(
				ambient,
				eo,
				lo,
				el,
				presheaf,
				At(field_etale_site.GaloisCoverSectionsModule, M, K, E, L, R, F, res)))
		germIso := a.Have(
			"the germs at the inclusion of L identify the sections over L with the germs fixed above L",
			"module_isomorphism(R, "+
				"    F(L), "+
				"    restrict_module(«stalk», "+
				"        group_invariants(galois_group(M, L, separable_closure(M, E)), "+
				"            «stalk».carrier, "+
				"            site_stalk_action(field_etale_lift_action))), "+
				"    «germ»(L, «inclusion of»(L)))",
			By(
				ambient,
				closed,
				base,
				sheaf,
				eo,
				lo,
				el,
				At(fieldEtaleStalkInvariantModule, M, K, R, F, res, E, L)))
		sameFixed := a.Have(
			"the germs fixed by Gal(S/L) are those the automorphisms fixing L fix",
			"group_invariants(galois_group(M, L, separable_closure(M, E)), "+
				"    «stalk».carrier, "+
				"    site_stalk_action(field_etale_lift_action)) = "+
				"group_invariants(restrict_group(«G», «H»), "+
				"    «stalk».carrier, "+
				"    site_stalk_action(field_etale_lift_action))",
			Simp(Fwd(group_module.GroupInvariantsDef), Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
			BySets(field_automorphism.GaloisGroupCarrier.At(M, L, S)))
		isoFixed := a.Have(
			"the germ map at the inclusion of L is an isomorphism onto the fixed germs",
			"module_isomorphism(R, F(L), «fixedPart», «germ»(L, «inclusion of»(L)))",
			sameFixed.RwRev(),
			By(germIso))
		inclusion := a.Have(
			"the inclusion of L is a lift",
			"«inclusion of»(L) ∈ field_etale_lifts(M, K, L)",
			By(lo, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, L)))
		rangeFact := a.Have(
			"the inclusion of L has image L",
			"image(«inclusion of»(L), L) = L",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
			BySets(functions.NormalizeOnIn))
		closure := a.Have(
			"the separable closure of E is a subfield containing L",
			"subfield(M, separable_closure(M, E)) ∧ L ⊆ separable_closure(M, E)",
			By(
				Normalized,
				ambient,
				closed,
				base,
				eo,
				lo,
				inclusion,
				rangeFact,
				fields,
				At(fieldEtaleLiftSeparableRange, M, K, E, L, a.TermAs[Fun[A, A]]("«inclusion of»(L)")),
				separable_closure.SeparableClosureUnion.Read(ambient).At(E)))
		equivariant := a.Have(
			"a coset acts on the germ of a section as its restriction to L acts on the section",
			Statement{
				Binders:    "∀ξ:set(permutation(A)). ∀x:D.",
				Hypotheses: []string{"ξ ∈ quotient_group(«G», «H»).carrier", "x ∈ F(L).carrier"},
				Conclusion: "«germ»(L, «inclusion of»(L), «sectionAction»(«restriction»(ξ), x)) = " +
					"coset_action(site_stalk_action(field_etale_lift_action), ξ, «germ»(L, «inclusion of»(L), x))",
			},
			Derive(func(b *Argument) {
				ξ := b.FixAs[Coset]("ξ")
				x := b.FixAs[D]("x")
				members := b.Conjuncts(
					b.Assume(),
					"ξ is a coset",
					"x is a section over L")
				groupOn := b.Have(
					"the Galois group is a group",
					"group_on(«G»)",
					By(field_automorphism.GaloisGroupOn.Read(ambient).At(E, S)))
				within := b.Have(
					"the automorphisms fixing L lie in the Galois group",
					"«H» ⊆ «G».carrier",
					By(
						el,
						field_automorphism.GaloisGroupCarrier.At(M, E, S),
						field_automorphism.AutomorphismsAntitone.Read(ambient).At(E, L, S)))
				g, coset := b.ObtainAs[Permutation[A]](
					"ξ is the coset of an automorphism g",
					"∃g:permutation(A). ξ = left_coset(«G».mul, g, «H») ∧ g ∈ «G».carrier",
					By(
						members[0],
						within,
						quotient_group.QuotientGroupDef,
						quotient_group.InLeftCosets.Read(groupOn).At(b.TermAs[Coset]("«H»"), ξ)),
					Named("g"))
				subgroup := b.Have(
					"H is a subgroup",
					"subgroup(«G», «H»)",
					By(cosets[0], group.NormalSubgroupSubgroup))
				nonempty := b.Have(
					"g lies in ξ",
					"g ∈ ξ",
					By(
						Normalized,
						coset,
						subgroup,
						group.InOwnLeftCosetOn.Read(groupOn).AsFact().At(g, b.TermAs[Coset]("«H»"))))
				inside := b.Have(
					"ξ lies in the Galois group",
					"ξ ⊆ «G».carrier",
					By(
						Normalized,
						coset,
						within,
						group.LeftCosetIn.Read(groupOn).AsFact().At(g, b.TermAs[Coset]("«H»"))))
				rep := b.TermAs[Permutation[A]]("εp:permutation(A). p ∈ ξ")
				chosen := b.Have(
					"the chosen representative lies in ξ",
					"(εp:permutation(A). p ∈ ξ) ∈ ξ",
					By(HilbertDenoted, nonempty))
				repIn := b.Have(
					"the representative is in the Galois group",
					"(εp:permutation(A). p ∈ ξ) ∈ «G».carrier",
					BySets(inside, chosen))
				repAut := b.Have(
					"the representative is an automorphism of the separable closure over E",
					"(εp:permutation(A). p ∈ ξ) ∈ field_automorphisms(M, E, separable_closure(M, E))",
					By(repIn, field_automorphism.GaloisGroupCarrier.At(M, E, S)))
				normal := b.Have(
					"L is finite and normal over E",
					"finite_extension(M, E, L) ∧ normal_over(M, E, L)",
					By(galois, galois_correspondence.GaloisOverDef.At(M, E, L)))
				restricted := b.Conjuncts(
					b.Have(
						"the restriction of the representative to L is an automorphism of L that agrees with it",
						"permutation_restrict(L, εp:permutation(A). p ∈ ξ) ∈ field_automorphisms(M, E, L) ∧ "+
							"(∀y:A. "+
							"    y ∈ L ⇒ "+
							"    permutation_map(permutation_restrict(L, εp:permutation(A). p ∈ ξ), y) = "+
							"    permutation_map(εp:permutation(A). p ∈ ξ, y))",
						By(
							ambient,
							fields,
							closure,
							el,
							normal,
							repAut,
							galois_correspondence.RestrictionAutomorphism.Read(ambient).At(E, L, S, rep))),
					"the restriction is an automorphism of L over E",
					"the restriction agrees with the representative on L")
				small := b.Have(
					"the restriction is in Gal(L/E)",
					"permutation_restrict(L, εp:permutation(A). p ∈ ξ) ∈ galois_group(M, E, L).carrier",
					By(restricted[0], field_automorphism.GaloisGroupCarrier.At(M, E, L)))
				moved := b.Have(
					"the representative moves the germ as its restriction moves the section",
					"site_stalk_action(field_etale_lift_action, "+
						"    εp:permutation(A). p ∈ ξ, "+
						"    «germ»(L, «inclusion of»(L), x)) = "+
						"«germ»(L, "+
						"    «inclusion of»(L), "+
						"    res(field_etale_morphism(L, "+
						"            L, "+
						"            permutation_map(permutation_restrict(L, εp:permutation(A). p ∈ ξ))), "+
						"        x))",
					By(
						ambient,
						closed,
						base,
						presheaf,
						eo,
						lo,
						el,
						small,
						repIn,
						members[1],
						restricted[1],
						At(
							fieldEtaleGermAutomorphismRestriction,
							M,
							K,
							R,
							F,
							res,
							E,
							E,
							L,
							b.TermAs[Permutation[A]]("permutation_restrict(L, εp:permutation(A). p ∈ ξ)"),
							rep,
							x)))
				b.Show(
					"both sides apply the representative",
					Simp(Fwd(group_module.CosetActionDef), Fwd(equivalence.InducedMapDef)),
					By(moved))
			}))
		a.Show(
			"the germ map and restriction to L carry the vanishing for Gal(L/E) to the quotient",
			By(
				quotientModule[0],
				sectionModule,
				cosets[1],
				isoFixed,
				equivariant,
				vanishing,
				inflation_restriction.IsomorphicModulesCohomologyVanishes.At(
					R, Q, fixed, cosetAct, J, sections, sectionAct, restriction, germ, m)))
	}),
})}

// fieldEtaleCechAcyclicGalois — a Čech-acyclic sheaf has no Galois cohomology in
// positive degrees over any object E: at each finite Galois extension L of E,
// the Čech complex of the cover of E by L is the cochain complex of Gal(L/E)
// on the sections over L, and the levels are compared by
// fieldEtaleLevelVanishing.
var fieldEtaleCechAcyclicGalois = fieldEtaleCechAcyclicGaloisThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleCechAcyclicGalois", Key: "prop_4be82bd248fd1701",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E:set(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"cech_acyclic(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
			"0 < n",
		},
		Conclusion: "cocycles(«continuous», n) = coboundaries(«continuous», n)",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "continuous", Text: "galois_cochain_complex(R, " +
				"    M, " +
				"    E, " +
				"    «stalk», " +
				"    site_stalk_action(field_etale_lift_action))"},
			{Name: "finiteAt", Text: "λW:set(A). " +
				"    group_cochain_complex(R, " +
				"        galois_group(M, E, W), " +
				"        F(W), " +
				"        λσ:permutation(A). res(field_etale_morphism(W, W, permutation_map(σ))))"},
			{Name: "finiteAction", Text: "λσ:permutation(A). " +
				"    res(field_etale_morphism(L, L, permutation_map(σ)))"},
			{Name: "finiteComplex", Text: "group_cochain_complex(R, " +
				"    galois_group(M, E, L), " +
				"    F(L), " +
				"    «finiteAction»)"},
			{Name: "iota", Text: "field_etale_morphism(L, E, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "cech", Text: "site_cech_complex(R, field_etale_site(M, K), F, res, «cover»)"},
			{Name: "compare", Text: "galois_cech_comparison(M, E, L, F(L).zero)"},
			{Name: "fixedPart", Text: "λL:set(A). " +
				"    restrict_module(«stalk», " +
				"        group_invariants( " +
				"            restrict_group(«abs», field_automorphisms(M, L, separable_closure(M, E))), " +
				"            «stalk».carrier, " +
				"            site_stalk_action(field_etale_lift_action)))"},
			{Name: "levelCochains", Text: "λL:set(A). " +
				"    group_cochain_complex(R, " +
				"        quotient_group(«abs», field_automorphisms(M, L, separable_closure(M, E))), " +
				"        «fixedPart»(L), " +
				"        coset_action(site_stalk_action(field_etale_lift_action)))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E *Expr[Set[A]],
		n *Expr[Nat],
		closed, base, sheaf, acyclic, eo, positive Fact,
	) {
		type CechCochain = Fun[Prod[Nat, Fun[Nat, Prod[fieldEtaleArrow, fieldEtaleArrow]]], D]
		type Cochain = Fun[Fun[Nat, Permutation[A]], D]
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		presheaf := a.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		exact := a.Have(
			"the group complex is exact at each finite Galois level",
			Statement{
				Binders: "∀L:set(A).",
				Hypotheses: []string{
					"L ∈ field_etale_site(M, K).objects",
					"E ⊆ L",
					"galois_over(M, E, L)",
				},
				Conclusion: "cocycles(«finiteAt»(L), n) = coboundaries(«finiteAt»(L), n)",
			},
			Derive(func(b *Argument) {
				L := b.FixAs[Set[A]]("L")
				hyp := b.Assume()
				arrow := b.TermAs[fieldEtaleArrow]("«iota»")
				cover := b.TermAs[Set[fieldEtaleArrow]]("«cover»")
				Q := b.TermAs[chain_complex.ComplexOps[B, CechCochain]]("«cech»")
				P := b.TermAs[chain_complex.ComplexOps[B, Cochain]]("«finiteComplex»")
				f := b.TermAs[Fun2[Nat, CechCochain, Cochain]]("«compare»")
				inc := b.Have(
					"the inclusion of E into L gives an arrow over E",
					"«iota» ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(«iota») = L ∧ "+
						"field_etale_site(M, K).target(«iota») = E",
					By(ambient, eo, hyp, At(field_etale_site.FieldEtaleInclusionArrow, M, K, E, L)))
				covered := b.Have(
					"the singleton Galois arrow covers E",
					"«cover» ∈ field_etale_coverage(M, K)(E)",
					By(inc, At(field_etale_site.FieldEtaleSingletonCover, M, K, E, arrow)))
				within := b.Have(
					"the singleton cover consists of arrows of the site",
					"«cover» ⊆ field_etale_site(M, K).morphisms",
					BySets(inc))
				cech := b.Have(
					"the Čech cochains of the cover form a complex",
					"cochain_complex(R, «cech»)",
					By(presheaf, within, At(cech_complex.SiteCechComplex, R, C, F, res, cover)))
				exactCech := b.Have(
					"the Čech complex of this cover is exact in positive degree n",
					"cocycles(«cech», n) = coboundaries(«cech», n)",
					By(
						eo,
						covered,
						positive,
						At(b.Unfolded(acyclic, godement_germ_families.CechAcyclicDef), E, cover, n)))
				action := b.Have(
					"the finite Galois group acts on the sections over L",
					"group_module(R, galois_group(M, E, L), F(L), «finiteAction»)",
					By(
						ambient,
						eo,
						hyp,
						presheaf,
						At(field_etale_site.GaloisCoverSectionsModule, M, K, E, L, R, F, res)))
				finite := b.Have(
					"the finite group cochains form a complex",
					"cochain_complex(R, «finiteComplex»)",
					By(
						action,
						At(
							group_cohomology.GroupCochainComplex,
							R,
							b.Term("galois_group(M, E, L)"),
							b.Term("F(L)"),
							b.Term("«finiteAction»"))))
				comparison := b.Conjuncts(
					b.Have(
						"the Galois comparison is a cochain map and its components are isomorphisms",
						"cochain_map(R, «cech», «finiteComplex», «compare») ∧ "+
							"(∀k:num. "+
							"    module_isomorphism(R, "+
							"        complex_module(«cech», k), "+
							"        complex_module(«finiteComplex», k), "+
							"        «compare»(k)))",
						By(ambient, eo, hyp, presheaf, At(field_etale_site.GaloisCoverCechComplex, M, K, E, L, R, F, res))),
					"the Galois comparison is a cochain map",
					"the comparison is degreewise an isomorphism")
				onto := b.Have(
					"the comparison is onto in degree n",
					"image(«compare»(n), «cech».terms(n)) = «finiteComplex».terms(n)",
					By(b.Simplified(
						comparison[1].At(n),
						Fwd(module_homomorphism.ModuleIsomorphismDef),
						Fwd(chain_complex.ComplexModuleDef))))
				inj := b.Have(
					"the comparison is injective in the successor degree",
					"injective_on(«cech».terms(n + 1), «compare»(n + 1))",
					By(b.Simplified(
						comparison[1].At(b.TermAs[Nat]("n + 1")),
						Fwd(module_homomorphism.ModuleIsomorphismDef),
						Fwd(chain_complex.ComplexModuleDef))))
				b.Show(
					"the comparison transports exactness to the finite group complex",
					By(
						cech,
						finite,
						comparison[0],
						onto,
						inj,
						exactCech,
						At(cochain_complex.CochainMapTransportsExactness, R, Q, P, f, n)))
			}))
		subE := a.Have(
			"E is a subfield of M",
			"subfield(M, E)",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		stalkModule := a.Have(
			"the Galois group acts on the stalk",
			"group_module(R, «abs», «stalk», site_stalk_action(field_etale_lift_action))",
			By(ambient, closed, base, presheaf, eo, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E)))
		m, successor := a.ObtainAs[Nat](
			"write the degree as a successor",
			"∃m:num. n = m + 1",
			ByArith(positive, nat_arith.NonzeroIsSucc.At(n)),
			Named("m"))
		levels := a.Have(
			"no finite Galois level has cohomology in degree n",
			Statement{
				Binders:    "∀L:set(A).",
				Hypotheses: []string{"subfield(M, L)", "E ⊆ L", "galois_over(M, E, L)"},
				Conclusion: "cocycles(«levelCochains»(L), n) = coboundaries(«levelCochains»(L), n)",
			},
			Derive(func(b *Argument) {
				L := b.FixAs[Set[A]]("L")
				level := b.Assume()
				lo := b.Have(
					"L is an object",
					"L ∈ field_etale_site(M, K).objects",
					By(ambient, closed, base, eo, level, At(fieldEtaleGaloisLevelObject, M, K, E, L)))
				finite := b.Have(
					"Gal(L/E) acting on the sections over L has no cohomology in degree m + 1",
					"cocycles(«finiteAt»(L), m + 1) = coboundaries(«finiteAt»(L), m + 1)",
					By(successor, lo, level, exact.At(L)))
				b.Show(
					"so the quotient acting on the germs fixed above L has none",
					By(
						successor,
						ambient,
						closed,
						base,
						sheaf,
						eo,
						lo,
						level,
						finite,
						At(fieldEtaleLevelVanishing, M, K, R, F, res, E, L, m)))
			}))
		N := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		act := a.TermAs[Fun2[Permutation[A], fieldStalkValue, fieldStalkValue]](
			"site_stalk_action(field_etale_lift_action)")
		a.Show(
			"the Galois cohomology vanishes where every finite level's does",
			By(
				ambient,
				closed,
				subE,
				stalkModule,
				positive,
				levels,
				At(galois_cohomology.GaloisCohomologyVanishesFromLevels, M, E, R, N, act, n)))
	}),
})}
