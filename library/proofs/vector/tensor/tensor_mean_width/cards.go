package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_scalar_extension"
	"github.com/euc-ai/xugo/library/registry"
)

var CopyWidth = copyWidthThm{family.Add(registry.ProofEntry{
	Name: "CopyWidth",
	Key:  "prop_eb6f94ad754358bb",
	Reading: "The price of a shared bit is monotone and " +
		"submodular on intersecting finite sets of spectral sites.",
	Deps: []registry.EntryLike{
		tensor_reveal.Reveal,
		spectral_prices.PriceDiagonal,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀S T:set(B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"finite(S)",
			"finite(T)",
			"S ⊆ M",
			"T ⊆ M",
			"S ∩ T ≠ ∅",
		},
		Conclusion: "price_diversity(R, H, S) ≤ price_diversity(R, H, S ∪ T) ∧ " +
			"price_diversity(R, H, S ∪ T) + price_diversity(R, H, S ∩ T) ≤ " +
			"price_diversity(R, H, S) + price_diversity(R, H, T)",
	},
		"Use the general copying inequality for the shared label. Charging one extra wire "+
			"costs at most its length. The argument uses only the abstract spectral diversity."),
})}

var FlatWidthLower = flatWidthLowerThm{family.Add(registry.ProofEntry{
	Name: "FlatWidthLower",
	Key:  "prop_854e51912cebd01",
	Reading: "A half-perimeter upper bound throughout a flat convex " +
		"region also implies the matching lower bound for the shared-bit price.",
	Deps: []registry.EntryLike{
		PlaneWidth,
		placement_convexity.JointMotion,
		CopyWidth,
		ConvexPolygonPerimeter,
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀C S:set(num → real). " +
			"∀i:((num → real) → B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"C ⊆ vec_plane",
			"convex(C)",
			"∀x y:(num → real). x ∈ C ∧ y ∈ C ⇒ i(x) ∈ M ∧ price_distance(R, H, i(x), i(y)) = dist⟨2⟩(x, y)",
			"S ⊆ C",
			"finite(S)",
			"S ≠ ∅",
			"∀T:set(num → real). " +
				"    T ⊆ C ∧ finite(T) ∧ T ≠ ∅ ⇒ price_diversity(R, H, image(i, T)) ≤ plane_width(T)",
		},
		Conclusion: "plane_width(S) ≤ price_diversity(R, H, image(i, S))",
	},
		"Take a right limit of rescalings about an interior point to extend the width "+
			"to the plane. Add the same segment repeatedly. Submodularity and the diameter "+
			"bound force every increment to equal its length. Apply ConvexPolygonPerimeter "+
			"to the difference body and use additivity of half-perimeter."),
})}

var FlatLaw = flatLawThm{family.Add(registry.ProofEntry{
	Name: "FlatLaw",
	Key:  "prop_46290f3135a45acf",
	Reading: "In an isometrically embedded convex planar region, every finite " +
		"nonempty configuration has shared-bit price equal to its planar width.",
	Deps: []registry.EntryLike{
		PlaneWidth,
		placement_convexity.JointMotion,
		CopyWidth,
		ConvexPolygonPerimeter,
		TriangleWireBound,
		FlatWidthLower,
		tensor_scalar_extension.Degeneration,
		placement_convexity.PriceBusemannConvexity,
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀C S:set(num → real). " +
			"∀i:((num → real) → B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"C ⊆ vec_plane",
			"convex(C)",
			"∀x y:(num → real). x ∈ C ∧ y ∈ C ⇒ i(x) ∈ M ∧ price_distance(R, H, i(x), i(y)) = dist⟨2⟩(x, y)",
			"S ⊆ C",
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "price_diversity(R, H, image(i, S)) = plane_width(S)",
	},
		"Start with equality on segments. Add triangles from the fan triangulation, "+
			"using TriangleWireBound for their half-perimeter bound and submodularity to "+
			"subtract the full length of each shared diagonal. Interior edges cancel. Apply "+
			"FlatWidthLower to the resulting upper bound to get the reverse inequality."),
})}
