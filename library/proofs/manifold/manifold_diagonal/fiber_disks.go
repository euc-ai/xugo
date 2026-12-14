// Coordinate fiber disks are open convex neighbourhoods and embed smoothly into the tangent bundle.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var EmbeddedTangentFiberDiskCoordinate = embeddedTangentFiberDiskCoordinateThm{family.Add(registry.ProofEntry{
	Name: "EmbeddedTangentFiberDiskCoordinate",
	Key:  "prop_65c982afe67a2818",
	Reading: "The formula uses the embedded differential norm, which can " +
		"be only a seminorm when i is not an immersion, so a positive disk " +
		"may be unbounded. This coordinate identity holds for every radius.",
	Deps: []registry.EntryLike{
		embeddedTangentFiberDiskDef,
		EmbeddedTangentDiskDef,
		tangent.TangentFromChart,
		tangent.EuclideanDifferentialCoordinate,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀δ:real.",
		Hypotheses: []string{
			"smooth_manifold_map(M, euclidean_manifold(N), i)",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
		},
		Conclusion: "embedded_tangent_fiber_disk(M, N, i, c, x, δ) = " +
			"{u:num → real | " +
			"    vec⟨M.dim⟩(u) ∧ " +
			"    ‖matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, N⟩(i ∘ inverse_on(fst(c), snd(c)), snd(c)(x)), u)‖_N < " +
			"    δ}",
	},
		"TangentFromChart gives a genuine tangent vector whose c component "+
			"is u. EuclideanDifferentialCoordinate identifies its image with "+
			"the displayed Jacobian action; unfold the two disk definitions."),
})}

var EmbeddedTangentFiberDiskGeometry = embeddedTangentFiberDiskGeometryThm{family.Add(registry.ProofEntry{
	Name: "EmbeddedTangentFiberDiskGeometry",
	Key:  "prop_e22541ef040a0b7f",
	Reading: "No immersion or compactness is needed. Positivity of the radius is used for the zero " +
		"point and nonemptiness. In dimension zero the disk is the singleton normalized zero vector.",
	Deps: []registry.EntryLike{
		EmbeddedTangentFiberDiskCoordinate,
		matrix.MatrixActLinear,
		euclidean_topology.NormContinuous,
		euclidean.NormTriangle,
		euclidean.NormSmul,
		convex.ConvexDef,
		path_connected.PathConnectedInDef,
		path_connected.PathConnectedConnected,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀δ:real.",
		Hypotheses: []string{
			"smooth_manifold_map(M, euclidean_manifold(N), i)",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
			"&0 < δ",
		},
		Conclusion: "embedded_tangent_fiber_disk(M, N, i, c, x, δ) ∈ euclidean_topology(M.dim) ∧ " +
			"convex(embedded_tangent_fiber_disk(M, N, i, c, x, δ)) ∧ " +
			"(λj:num. &0) ∈ embedded_tangent_fiber_disk(M, N, i, c, x, δ) ∧ " +
			"connected_in( " +
			"    subtopology(euclidean_topology(M.dim), embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"    embedded_tangent_fiber_disk(M, N, i, c, x, δ))",
	},
		"EmbeddedTangentFiberDiskCoordinate is the inverse image of a strict norm ball under a "+
			"fixed linear map. Norm continuity gives openness, and linearity with NormTriangle and "+
			"NormSmul gives convexity; the positive radius includes zero. Straight segments stay in the "+
			"set and give paths in its subspace topology, so PathConnectedConnected gives connectedness."),
})}

var TangentFiberInclusionSmooth = tangentFiberInclusionSmoothThm{family.Add(registry.ProofEntry{
	Name: "TangentFiberInclusionSmooth",
	Key:  "prop_18e6abdee00fe4",
	Reading: "The base point is fixed and retained in the total-space pair. Smoothness is " +
		"asserted on normalized M.dim-vectors; no arbitrary family of tangent components is admitted.",
	Deps: []registry.EntryLike{
		tangent.TangentFromChart,
		tangent.TangentChartInverse,
		tangent.TangentChartImage,
		tangent.TangentManifold,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.LinearSmoothMap,
		vec_smooth.SmoothConst,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀x:A.",
		Hypotheses: []string{"compatible_chart(M, c)", "x ∈ fst(c)"},
		Conclusion: "smooth_manifold_map(euclidean_manifold(M.dim), " +
			"    tangent_manifold(M), " +
			"    λu:(num → real). (x, tangent_from_chart(M, c, x, u)))",
	},
		"In the lifted c chart the map has coordinates u↦(c(x),u). This affine map is "+
			"smooth and lands in the lifted chart image; TangentChartInverse identifies "+
			"its inverse-coordinate expression with the displayed total-space map."),
})}
