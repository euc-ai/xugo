// Compact Euclidean embeddings admit smooth normal tubular neighbourhoods
// and retractions.

package manifold_embedding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/embedding_normal"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	_ "github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var CompactTubularRetraction = compactTubularRetractionThm{family.Add(registry.ProofEntry{
	Name: "CompactTubularRetraction",
	Key:  "prop_3e29f0827d126419",
	Reading: "The open set U is the exact image of the open ε-normal tube of " +
		"embedding_normal_projection(M, N, i), with r recovering the unique base " +
		"point of every normal displacement of norm less than ε. When M is empty, U = " +
		"∅ and ε = &1 witness the conclusion; M.dim = 0 and codimension 0 are included.",
	Deps: []registry.EntryLike{
		smooth_manifold.EmbeddingDef,
		smooth_manifold.ImmersionDimensionBound,
		smooth_manifold.ImmersionAtlasCriterion,
		smooth_manifold.SmoothMapLocal,
		smooth_manifold.SmoothMapRestrict,
		smooth_manifold.SmoothMapEuclidean,
		embedding_normal.NormalProjectionSpec,
		embedding_normal.NormalProjectionRealSmooth,
		continuous.ImageCompact,
		continuous.CompactLocallyInjectiveNeighbourhood,
		vec_smooth.SmoothInverseFunction,
		vec_smooth.SmoothPartial,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃U:set(num → real). ∃r:((num → real) → A). ∃ε:real. " +
			"    U ∈ euclidean_topology(N) ∧ " +
			"    image(i, ⋃M.topology) ⊆ U ∧ " +
			"    smooth_manifold_map(M, euclidean_open_manifold(N, U), i) ∧ " +
			"    smooth_manifold_map(euclidean_open_manifold(N, U), M, r) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ r(i(x)) = x) ∧ " +
			"    &0 < ε ∧ " +
			"    (∀x:A. ∀u:(num → real). " +
			"        x ∈ ⋃M.topology ∧ " +
			"        vec⟨N⟩(u) ∧ " +
			"        matrix_act⟨N⟩(embedding_normal_projection(M, N, i, x), u) = u ∧ " +
			"        ‖u‖_N < ε ⇒ " +
			"        i(x) + u ∈ U ∧ r(i(x) + u) = x) ∧ " +
			"    (∀y:(num → real). " +
			"        y ∈ U ⇒ " +
			"        matrix_act⟨N⟩(embedding_normal_projection(M, N, i, r(y)), y - i(r(y))) = y - i(r(y)) ∧ " +
			"        ‖y - i(r(y))‖_N < ε)",
	},
		"At each x ∈ ⋃M.topology, P(x) = embedding_normal_projection(M, N, i, x) projects ℝ^N onto the "+
			"(N − M.dim)-dimensional normal space (NormalProjectionSpec) with smooth entries "+
			"(NormalProjectionRealSmooth). Selecting N − M.dim linearly independent columns of P(x) yields "+
			"a smooth local normal frame near x without Gram–Schmidt. In these coordinates the normal "+
			"endpoint map (z, w) ↦ i(z) + Σ_k w_k P(z) e_{j_k} has invertible Jacobian at (x, 0), so "+
			"SmoothInverseFunction gives a local smooth inverse onto an open set in ℝ^N. The endpoint map "+
			"(x, u) ↦ i(x) + u on the normal bundle is therefore locally injective along the compact zero "+
			"section and injective on it (since i is an embedding); CompactLocallyInjectiveNeighbourhood "+
			"and compactness of M give a uniform ε > 0 on whose open ε-normal tube the endpoint map is a "+
			"diffeomorphism onto an open set U ∈ euclidean_topology(N), with smooth inverse base "+
			"projection r satisfying both normal-tube clauses. When M is empty take U = ∅ and ε = &1."),
})}
