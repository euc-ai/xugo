package dirac_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/clifford_spin"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/analytic_index"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_weil"
	"github.com/euc-ai/xugo/library/proofs/manifold/cohomological_index"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/pseudo_differential"
	"github.com/euc-ai/xugo/library/proofs/manifold/sobolev_section"
	"github.com/euc-ai/xugo/library/proofs/manifold/spin_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var AHatSquare = aHatSquareThm{family.Add(registry.ProofEntry{
	Name: "AHatSquare",
	Key:  "prop_5eb3d1a6c5b6cf81",
	Deps: []registry.EntryLike{
		cohomological_index.TangentToddOnEmbedding,
		cohomological_index.ComplexTangent,
		manifold_embedding.CompactSmoothEmbedding,
		chern_weil.GrassmannConnection,
		chern_weil.ToddRecurrence,
		chern_weil.ToddClosed,
		de_rham.Complex,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassCarrier,
		de_rham_product.WedgeUnit,
		de_rham_product.WedgeBilinear,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
		Conclusion: "a_hat_class(M, 0) = de_rham_class(M, 0, manifold_form_unit(M)) ∧ " +
			"(∀k:num. a_hat_class(M, k) ∈ de_rham_cohomology_module(M, 2 * k).carrier) ∧ " +
			"(∀k:num. " +
			"    module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"        de_rham_cohomology_module(M, 2 * k).zero, " +
			"        {j:num | j ≤ k}, " +
			"        λj:num. " +
			"            de_rham_wedge(M, 2 * j, 2 * (k - j), a_hat_class(M, j), a_hat_class(M, k - j))) = " +
			"    tangent_todd_class(M, k)) ∧ " +
			"(∀b:(num → set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"    b(0) = de_rham_class(M, 0, manifold_form_unit(M)) ∧ " +
			"    (∀k:num. b(k) ∈ de_rham_cohomology_module(M, 2 * k).carrier) ∧ " +
			"    (∀k:num. " +
			"        module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"            de_rham_cohomology_module(M, 2 * k).zero, " +
			"            {j:num | j ≤ k}, " +
			"            λj:num. de_rham_wedge(M, 2 * j, 2 * (k - j), b(j), b(k - j))) = " +
			"        tangent_todd_class(M, k)) ⇒ " +
			"    b = a_hat_class(M))",
	},
		"Compactness gives a Euclidean embedding, so the tangent Todd class is the Todd class of "+
			"an embedded tangent projection: closed in every degree (hence in de Rham cohomology via "+
			"DeRhamCocyclesCoboundaries and CohomologyClassCarrier), with the unit in degree zero. By "+
			"the unit law the degree-k equation has leading term twice the unknown coefficient, so "+
			"strong induction solves it uniquely in each degree; the chosen class is that solution."),
})}

var DiracElliptic = diracEllipticThm{family.Add(registry.ProofEntry{
	Name: "DiracElliptic",
	Key:  "prop_10e9d0326733fe85",
	Deps: []registry.EntryLike{
		clifford_spin.CliffordRelation,
		spin_geometry.GradedSpinorBundles,
		spin_geometry.FrameVector,
		pseudo_differential.FirstOrderPseudoDifferential,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀σ:spin_structure_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex).",
		Hypotheses: []string{
			"spinor_connection(M, σ)",
			"projection_connection(M, E, Δ)",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "pseudo_differential_operator(M, " +
			"    projection_tensor(spinor_parity(M, σ, 0), E), " +
			"    projection_tensor(spinor_parity(M, σ, 1), E), " +
			"    int_of_num(1), " +
			"    spin_dirac_symbol(M, σ, E), " +
			"    spin_dirac_operator(M, σ, E, Δ)) ∧ " +
			"ps_elliptic_symbol(M, " +
			"    projection_tensor(spinor_parity(M, σ, 0), E), " +
			"    projection_tensor(spinor_parity(M, σ, 1), E), " +
			"    int_of_num(1), " +
			"    spin_dirac_symbol(M, σ, E))",
	},
		"The Spin transition identity and lifted connection glue the displayed frame "+
			"formula, so in every chart it is a first-order differential operator with smooth "+
			"coefficients and symbol i c(xi sharp); the first-order criterion makes it a "+
			"pseudo-differential operator. The Clifford relation makes the symbol's square the "+
			"squared covector norm, and the connection preserves parity, so it maps even to odd."),
})}

var TwistedDiracIndex = twistedDiracIndexThm{family.Add(registry.ProofEntry{
	Name: "TwistedDiracIndex",
	Key:  "prop_d1f550a5b04f55c1",
	Deps: []registry.EntryLike{
		AHatSquare,
		DiracElliptic,
		analytic_index.EllipticOperatorIndexDef,
		sobolev_section.LocalizationExists,
		analytic_index.IndexLocalizationIndependent,
		analytic_index.IndexSobolevIndependent,
		analytic_index.OrderReduction,
		analytic_index.SymbolExtensionExists,
		analytic_index.SymbolExtensionIndependent,
		cohomological_index.AtiyahSingerCohomological,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀σ:spin_structure_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex).",
		Hypotheses: []string{
			"spinor_connection(M, σ)",
			"projection_connection(M, E, Δ)",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "real_of_int(elliptic_operator_index(M, " +
			"        projection_tensor(spinor_parity(M, σ, 0), E), " +
			"        projection_tensor(spinor_parity(M, σ, 1), E), " +
			"        int_of_num(1), " +
			"        spin_dirac_operator(M, σ, E, Δ))) = " +
			"compact_de_rham_integral(M, twisted_dirac_character(M, E))",
	},
		"LocalizationExists, EllipticOperatorIndexDef and IndexLocalizationIndependent unpack "+
			"elliptic_operator_index to ps_operator_index at Sobolev order 0 (invariant across all "+
			"orders by IndexSobolevIndependent). OrderReduction equates that index with the analytic "+
			"index of the concrete first-order elliptic symbol from DiracElliptic, and "+
			"SymbolExtensionExists with SymbolExtensionIndependent places its class in the compact "+
			"K-group, where AtiyahSingerCohomological applies. The Spin symbol-character comparison "+
			"then reduces the cotangent integral to the A-hat–Chern integral on the base via AHatSquare."),
})}
