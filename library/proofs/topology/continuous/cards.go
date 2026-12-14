// cards.go — open cards of topology/continuous.

package continuous

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactLocallyInjectiveNeighbourhood — a continuous map into a Hausdorff
// space that is injective on a compact set K and locally injective at every
// point of K is injective on some open neighbourhood of K.
var CompactLocallyInjectiveNeighbourhood = compactLocallyInjectiveNeighbourhoodThm{family.Add(registry.ProofEntry{
	Name: "CompactLocallyInjectiveNeighbourhood",
	Key:  "prop_8619dbd2811f326c",
	Reading: "No topology axiom on S is asked; only Hausdorff separation of images is used. When " +
		"K is empty, W = ∅ ∈ T satisfies the conclusion; when K = ⋃T, W = ⋃T already works. " +
		"Compactness gives K ⊆ ⋃T and every open set lies in ⋃T, so values of f off ⋃T are never read.",
	Deps: []registry.EntryLike{
		MapsInto,
		PreimageOpen,
		compact.CompactInDef,
		compact.CompactInterClosed,
		topological_space.HausdorffDef,
		topological_space.OpenClosedComplement,
		topological_space.EmptyOpen,
		topological_space.InterOpen,
		topological_space.UnionOpen,
		functions.InjectiveOnDef,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀S:set(set(B)). ∀K:set(A). ∀f:(A → B).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(S)",
			"continuous_map(T, S, f)",
			"compact_in(T, K)",
			"injective_on(K, f)",
			"∀x:A. x ∈ K ⇒ ∃U:set(A). U ∈ T ∧ x ∈ U ∧ injective_on(U, f)",
		},
		Conclusion: "∃W:set(A). W ∈ T ∧ K ⊆ W ∧ injective_on(W, f)",
	},
		"When K is empty take W = ∅ (EmptyOpen). Otherwise choose for each x ∈ K an open "+
			"neighbourhood U_x ∈ T on which f is injective. For each x ∈ K, K ∖ U_x is compact "+
			"(OpenClosedComplement, CompactInterClosed); each y ∈ K ∖ U_x has f(y) ≠ f(x) by "+
			"injectivity on K, so Hausdorff separation in S and continuity (MapsInto, PreimageOpen) "+
			"give open preimages A_{x,y} ∋ x and B_{x,y} ∋ y whose f-images are disjoint. Covering K "+
			"∖ U_x by finitely many B_{x,y_j} (CompactInDef) yields open N_x = U_x ∩ ⋂ A_{x,y_j} ∋ x "+
			"and M_x = U_x ∪ ⋃ B_{x,y_j} ⊇ K such that no point of N_x shares an f-value with a "+
			"distinct point of M_x (the Wallace tube argument on K × K ∖ ⋃(U_x × U_x) without product "+
			"topologies). Covering K by finitely many N_{x_i} and setting W = (⋃ N_{x_i}) ∩ ⋂ M_{x_i} "+
			"gives an open neighbourhood of K (InterOpen, UnionOpen) on which f is injective."),
})}
