package chern_thom

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_weil"
	"github.com/euc-ai/xugo/library/proofs/manifold/compact_chern"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_thom"
	"github.com/euc-ai/xugo/library/proofs/manifold/projective_bundle"
	"github.com/euc-ai/xugo/library/proofs/topology/k_thom"
	"github.com/euc-ai/xugo/library/proofs/vector/angular_form"
	"github.com/euc-ai/xugo/library/registry"
)

var InverseTodd = inverseToddThm{family.Add(registry.ProofEntry{
	Name: "InverseTodd",
	Key:  "prop_dc59030a0e4097bc",
	Deps: []registry.EntryLike{chern_weil.ToddSeries},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A).",
		Hypotheses: []string{"smooth_projection_bundle(M, E)"},
		Conclusion: "(∀k:num. " +
			"    inverse_todd_class(M, E, k) ∈ de_rham_cohomology_module(M, 2 * k).carrier) ∧ " +
			"(∀k:num. " +
			"    module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"        de_rham_cohomology_module(M, 2 * k).zero, " +
			"        {j:num | j ≤ k}, " +
			"        λj:num. " +
			"            de_rham_wedge(M, " +
			"                2 * j, " +
			"                2 * (k - j), " +
			"                todd_class(M, E, j), " +
			"                inverse_todd_class(M, E, k - j))) = " +
			"    COND(k = 0, " +
			"        de_rham_class(M, 0, manifold_form_unit(M)), " +
			"        de_rham_cohomology_module(M, 2 * k).zero))",
	},
		"Todd has constant component one. Degree induction uniquely solves "+
			"the finite convolution inverse in the graded de Rham algebra."),
})}

var LineKoszulCharacter = lineKoszulCharacterThm{family.Add(registry.ProofEntry{
	Name: "LineKoszulCharacter",
	Key:  "prop_8795760f78fe5af3",
	Deps: []registry.EntryLike{
		InverseTodd,
		compact_chern.CharacterOnTriple,
		de_rham_thom.FiberProjectionFormula,
		k_thom.ThomMapDescends,
		angular_form.TransgressionDef,
		angular_form.AngularVolumeDef,
		angular_form.RadialCutoffExists,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀a:set(relative_triple(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"r = 1",
			"a ∈ kc_group(M.topology).carrier",
		},
		Conclusion: "compact_chern_character(projection_total_manifold(M, E, r), " +
			"    kc_thom_map(M.topology, E, a), " +
			"    k + r) = " +
			"compact_de_rham_module(projection_total_manifold(M, E, r), 2 * (k + r)).smul(real_pow(-&1, r), " +
			"    compact_de_rham_thom(M, E, r, 2 * k, thom_corrected_character(M, E, a, k)))",
	},
		"On the punctured line assemble the angular one-form eta from angular_form.TransgressionDef "+
			"(whose fibre restriction is angular_form.AngularVolumeDef at m = 0, with fibre integral "+
			"one and d eta = -pi*x). For a smooth radial cutoff from angular_form.RadialCutoffExists "+
			"(shifting rho to chi = 1 + rho from zero to one), the adapted target normalized curvature "+
			"is (1-chi)pi*x+d chi wedge eta. Integrating 1-exp(curvature) gives -sum x^j/(j+1)!, hence "+
			"-Td(L*) inverse. Multiply by the pulled-back compact character to control total support."),
})}

var ChernThom = chernThomThm{family.Add(registry.ProofEntry{
	Name: "ChernThom",
	Key:  "prop_35a55d36fe7007fa",
	Reading: "The input is a compactly supported K class. On a noncompact base the bare Koszul " +
		"triple is only fibre-supported, whereas its product with this input has compact total support.",
	Deps: []registry.EntryLike{
		LineKoszulCharacter,
		InverseTodd,
		projective_bundle.CompactPullbackInjective,
		projective_bundle.TautologicalSplitting,
		chern_weil.ChernTensor,
		chern_weil.ToddDirectSum,
		de_rham_thom.ThomFormIndependent,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀a:set(relative_triple(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"a ∈ kc_group(M.topology).carrier",
		},
		Conclusion: "compact_chern_character(projection_total_manifold(M, E, r), " +
			"    kc_thom_map(M.topology, E, a), " +
			"    k + r) = " +
			"compact_de_rham_module(projection_total_manifold(M, E, r), 2 * (k + r)).smul(real_pow(-&1, r), " +
			"    compact_de_rham_thom(M, E, r, 2 * k, thom_corrected_character(M, E, a, k)))",
	},
		"Rank zero is the unit. For positive rank pull back to the projective bundle, split "+
			"off its tautological line, and use the line calculation with the lower-rank "+
			"induction. The character product and fibre-integration base-change formulas identify "+
			"the pullbacks; proper projective pullback injectivity descends the equality."),
})}
