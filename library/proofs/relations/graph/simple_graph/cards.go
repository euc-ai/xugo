package simple_graph

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var SpanningForest = spanningForestThm{family.Add(registry.ProofEntry{
	Name: "SpanningForest",
	Key:  "prop_7c940968e21854ea",
	Reading: "Every finite simple graph admits a spanning forest preserving " +
		"its connected components, with a deterministic choice given an edge order.",
	Deps: []registry.EntryLike{
		GraphTree,
		ComponentsPartition,
		ComponentConnected,
		DeleteEdgeConnectedIff,
		DeleteEdgeSymmetric,
		TreeEdgeCount,
		EdgesFinite,
		DeleteEdgeDef,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(A). ∀R:(A → A → bool).",
		Hypotheses: []string{
			"finite(V)",
			"simple_graph_on(V, R)",
		},
		Conclusion: "∃T:(A → A → bool). " +
			"    simple_graph_on(V, T) ∧ " +
			"    graph_edges(V, T) ⊆ graph_edges(V, R) ∧ " +
			"    (∀a b:A. a ∈ V ∧ b ∈ V ⇒ (graph_reachable(V, R, a, b) ⇔ graph_reachable(V, T, a, b))) ∧ " +
			"    (∀a b:A. a ∈ V ∧ b ∈ V ∧ T(a, b) ⇒ ¬graph_reachable(V, graph_delete_edge(T, {a, b}), a, b))",
	},
		"P30 · §7 · Pressure/Mask/ProofPath. Process the edges of each component in "+
			"order, deleting an edge when its endpoints remain connected. Use the edge "+
			"deletion criterion. Since later deletions only reduce reachability, every "+
			"retained edge is finally a bridge. Include isolated vertices separately."),
})}
