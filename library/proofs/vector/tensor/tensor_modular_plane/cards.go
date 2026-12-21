package tensor_modular_plane

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_diagonal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_rational_modular"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/wire_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var NonTreePlane = nonTreePlaneThm{family.Add(registry.ProofEntry{
	Name: "NonTreePlane",
	Key:  "prop_16e11e8a09f12d7c",
	Reading: "A rational modular wire metric strictly violates the tree four-point condition. " +
		"Consequently every finite planar distance table is realized by the rational modular spectrum.",
	Deps: []registry.EntryLike{
		tensor_diagonal.NoCrossing,
		tensor_rational_modular.TreeCrossingRule,
		tensor_rational_modular.RationalMidpoints,
		wire_geometry.NonTreeFlat,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ⊆ vec_plane",
			"2 ≤ card(S)",
		},
		Conclusion: "¬(∀S:set(num). ∀p:(site_tensor(complex, num) → real). " +
			"        finite(S) ∧ 2 ≤ card(S) ∧ modular_point(S, p) ⇒ " +
			"        ∀a b c d:num. " +
			"            a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ⇒ " +
			"            modular_length(p, a, c) + modular_length(p, b, d) ≤ " +
			"            max(modular_length(p, a, b) + modular_length(p, c, d), " +
			"                modular_length(p, a, d) + modular_length(p, b, c))) ∧ " +
			"(∃p:(site_tensor(complex, num → real) → real). ∃c:real. " +
			"    &0 < c ∧ " +
			"    modular_point(S, p) ∧ " +
			"    (∀x y:(num → real). x ∈ S ∧ y ∈ S ⇒ modular_length(p, x, y) = c * ‖λi:num. x(i) - y(i)‖_2))",
	},
		"If every metric were a tree metric, TreeCrossingRule would contradict "+
			"NoCrossing. Apply NonTreeFlat to the closed family from RationalMidpoints. "+
			"The sides and diagonals of a square give a check on the resulting realization."),
})}

var RationalModularPlane = rationalModularPlaneThm{family.Add(registry.ProofEntry{
	Name: "RationalModularPlane",
	Key:  "prop_1ba85eee68a98463",
	Reading: "The rational plane has a coherent spectral functional with " +
		"Euclidean wire distances that is monotone for unblocked two-error comparison.",
	Deps: []registry.EntryLike{
		tensor_rational_modular.RationalTwoErrors,
		NonTreePlane,
		spectral_comparison.SpectralComparison,
		placement_convexity.JointMotion,
		tensor_mean_width.FlatLaw,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(
		"∃H:(site_tensor(complex, num → real) → real). "+
			"    geom_price(field_ring(modular_base), H) ∧ "+
			"    (∀S:set(num → real). ∀X Y:site_tensor(complex, num → real). "+
			"        S ⊆ vec_plane ∧ "+
			"        2 ≤ card(S) ∧ "+
			"        site_tensor_on(field_ring(modular_base), S, X) ∧ "+
			"        site_tensor_on(field_ring(modular_base), S, Y) ∧ "+
			"        site_nonzero(complex_ring, X) ∧ "+
			"        site_nonzero(complex_ring, Y) ∧ "+
			"        modular_rational(S, X, Y) ⇒ "+
			"        H(X) ≤ H(Y))",
		"Bound all coordinates on finite placements and impose closed compatibility conditions. "+
			"Use NonTreePlane once on the union for each finite list. Compactness fixes all formats, "+
			"repeated points and subconfigurations simultaneously. Normalize the width by FlatLaw."),
})}
