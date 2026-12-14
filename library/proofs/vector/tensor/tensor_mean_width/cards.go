package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placement_convexity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var ConvexPolygonPerimeter = convexPolygonPerimeterThm{family.Add(registry.ProofEntry{
	Name: "ConvexPolygonPerimeter",
	Key:  "prop_355a2d967b09aa83",
	Reading: "A finite planar hull admits a cyclic normal fan. For an " +
		"origin-symmetric hull the support function is a sum of absolute linear forms.",
	Deps: []registry.EntryLike{
		finite_polyhedra.PolygonPresentation,
		convex.Combination,
		convex_topology.NearestPointVariational,
		real_trigonometry.SinDerivative,
		real_trigonometry.CosDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
		},
		Conclusion: "(∃n:num. ∃a:(num → real). ∃v:(num → num → real). polygon_fan(S, n, a, v)) ∧ " +
			"((∀x:(num → real). x ∈ S ⇒ (λi:num. -x(i)) ∈ S) ⇒ " +
			"    ∃m:num. ∃w:(num → num → real). " +
			"        (∀i:num. i < m ⇒ vec⟨2⟩(real_of_num(0), w(i))) ∧ " +
			"        (∀u:(num → real). " +
			"            vec⟨2⟩(real_of_num(0), u) ⇒ " +
			"            plane_support(S, u) = Σ_{i<m} |dot⟨2⟩(real_add, real_mul, w(i), u)|))",
	},
		"G31 · §4.2 · Angular/Width. Remove duplicates and redundant collinear points. "+
			"Rotate the unit normal and compare the maximizing vertices on either side of each "+
			"tie direction. Pair opposite edges in the symmetric case. The resulting segment sum "+
			"has the same jumps of supporting vertices. Handle points and segments separately."),
})}

var PlaneWidth = planeWidthThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidth",
	Key:  "prop_a559928c30ebf54c",
	Reading: "The half-arc integral of planar support equals half the " +
		"perimeter of the convex hull. A segment contributes its length.",
	Deps: []registry.EntryLike{
		ConvexPolygonPerimeter,
		finite_polyhedra.PolygonPresentation,
		euclidean.EuclideanMetric,
		dot.Sym,
		real_trigonometry.SinDerivative,
		real_trigonometry.CosDerivative,
		real_integral.NewtonLeibniz,
		lebesgue_riemann.LebesgueIntegralInterval,
		convex.Combination,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"polygon_fan(S, n, a, v)",
		},
		Conclusion: "&2 * plane_width(S) = Σ_{i<n} dist⟨2⟩(v(i), v(i + 1))",
	},
		"G04 · §4.2 · Angular/Width. Integrate x cos θ + y sin θ on each normal arc from G31. At a "+
			"change of vertex, the difference of the primitives x sin θ − y cos θ gives an edge length. "+
			"Divide the arc measure by two. A point contributes zero and a segment is traversed twice."),
})}

var TriangleWireBound = triangleWireBoundThm{family.Add(registry.ProofEntry{
	Name: "TriangleWireBound",
	Key:  "prop_827210c4ee367e6f",
	Reading: "The shared-bit price at three sites is at " +
		"most half the sum of the three pairwise distances.",
	Deps: []registry.EntryLike{
		tensor_spectrum_geometry.Degeneration,
		tensor_spectrum_geometry.SpectralComparison,
		spectral_prices.PriceDiagonal,
		site_tensor.RestrictionByMatrices,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀x y z:B.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"x ∈ M",
			"y ∈ M",
			"z ∈ M",
		},
		Conclusion: "&2 * price_diversity(R, H, {x, y, z}) ≤ " +
			"price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)",
	},
		"G32 · Lemma 16.2 · TensorRate/FlatLaw. Degenerate a product of three "+
			"m-dimensional wires to a diagonal of size m(m+1)/2. Transfer the upper bound by "+
			"G03, divide by log m and pass to the limit. Coincident sites reduce to a segment."),
})}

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
		"G06 · §16.1 · TensorRate/Modular. Use the general copying inequality "+
			"for the shared label. Charging one extra wire costs at most its "+
			"length. The argument uses only the abstract spectral diversity."),
})}

var FlatWidthLower = flatWidthLowerThm{family.Add(registry.ProofEntry{
	Name: "FlatWidthLower",
	Key:  "prop_eaa7a083efba075c",
	Reading: "A half-perimeter upper bound throughout a flat convex " +
		"region also implies the matching lower bound for the shared-bit price.",
	Deps: []registry.EntryLike{
		PlaneWidth,
		tensor_spectrum_geometry.JointMotion,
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
			"C ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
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
		"G36 · Lemma 16.2 · TensorRate/FlatLaw. Take a right limit of rescalings about an "+
			"interior point to extend the width to the plane. Add the same segment repeatedly. "+
			"Submodularity and the diameter bound force every increment to equal its length. "+
			"Apply G31 to the difference body and use additivity of half-perimeter."),
})}

var FlatLaw = flatLawThm{family.Add(registry.ProofEntry{
	Name: "FlatLaw",
	Key:  "prop_c113cf516539d916",
	Reading: "In an isometrically embedded convex planar region, every finite " +
		"nonempty configuration has shared-bit price equal to its planar width.",
	Deps: []registry.EntryLike{
		PlaneWidth,
		tensor_spectrum_geometry.JointMotion,
		CopyWidth,
		ConvexPolygonPerimeter,
		TriangleWireBound,
		FlatWidthLower,
		tensor_spectrum_geometry.Degeneration,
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
			"C ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"convex(C)",
			"∀x y:(num → real). x ∈ C ∧ y ∈ C ⇒ i(x) ∈ M ∧ price_distance(R, H, i(x), i(y)) = dist⟨2⟩(x, y)",
			"S ⊆ C",
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "price_diversity(R, H, image(i, S)) = plane_width(S)",
	},
		"G07 · Lemma 16.2 · TensorRate/FlatLaw. Start with equality on segments. Add "+
			"triangles from the fan triangulation, using G32 for their half-perimeter bound and "+
			"submodularity to subtract the full length of each shared diagonal. Interior edges "+
			"cancel. Apply G36 to the resulting upper bound to get the reverse inequality."),
})}
