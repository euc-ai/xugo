// A finite partition localizes a compactly supported form inside covering opens.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/registry"
)

var FormPartitionDecomposition = formPartitionDecompositionThm{family.Add(registry.ProofEntry{
	Name: "FormPartitionDecomposition",
	Key:  "prop_38fa2e3c5324edaa",
	Reading: "For empty K the form is zero and an empty sum is valid. Taking C to be " +
		"chart domains produces compact chart-supported summands for integration and Stokes.",
	Deps: []registry.EntryLike{
		WeightDef,
		WeightForm,
		WeightSupport,
		SupportDef,
		SupportClosed,
		FormOnDef,
		smooth_manifold.PartitionOfUnityDef,
		compact.ClosedSubsetCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀K:set(A). " +
			"∀C:set(set(A)). " +
			"∀N:num. " +
			"∀ψ:(num → A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, ω)",
			"manifold_partition_of_unity(M, K, C, N, ψ)",
			"manifold_form_support(M, ω) ⊆ K",
		},
		Conclusion: "ω = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    Σ_{i<N} manifold_form_weight(M, ψ(i), ω, c, y, P)) ∧ " +
			"(∀i:num. " +
			"    i < N ⇒ " +
			"    manifold_form_on(M, k, manifold_form_weight(M, ψ(i), ω)) ∧ " +
			"    compact_in(M.topology, manifold_form_support(M, manifold_form_weight(M, ψ(i), ω))) ∧ " +
			"    (∃U:set(A). U ∈ C ∧ manifold_form_support(M, manifold_form_weight(M, ψ(i), ω)) ⊆ U))",
	},
		"Where the form is nonzero, its base point belongs to K and the partition sums to "+
			"one; elsewhere every weighted value is zero. This gives literal family equality "+
			"after the finite sum. WeightForm supplies the carriers, while WeightSupport "+
			"bounds each closed support by its compact scalar support inside one covering set."),
})}
