package greedy_basis_tree

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

var ThresholdBasis = thresholdBasisThm{family.Add(registry.ProofEntry{
	Name: "ThresholdBasis",
	Key:  "prop_7c460e18c276536",
	Reading: "A greedy independent subfamily of a finite weighted vector " +
		"list spans the full threshold subspace at every weight threshold.",
	Deps: []registry.EntryLike{
		linear_independence.IndependentInsertOutsideSpan,
		linear_independence.MaximalIndependentBasis,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀M:module_ops(A, B). ∀I:set(I). ∀x:(I → B). ∀w:(I → real).",
		Hypotheses: []string{
			"field_on(F)",
			"module_on(field_ring(F), M)",
			"finite(I)",
			"image(x, I) ⊆ M.carrier",
		},
		Conclusion: "∃J:set(I). " +
			"    J ⊆ I ∧ " +
			"    injective_on(J, x) ∧ " +
			"    module_independent(field_ring(F), M, image(x, J)) ∧ " +
			"    (∀t:real. " +
			"        module_span(field_ring(F), M, image(x, {i:I | i ∈ J ∧ t ≤ w(i)})) = " +
			"        module_span(field_ring(F), M, image(x, {i:I | i ∈ I ∧ t ≤ w(i)})))",
	},
		"R30 · §7 · Pressure/Mask/ProofPath. Scan by nonincreasing weight and retain a "+
			"vector exactly when it adds a dimension. Induct on prefixes, allowing ties, "+
			"repetitions and zero vectors. Write total weight using differences of successive "+
			"distinct weights to obtain an optimal basis even for negative weights."),
})}

var PotentialTreeBasis = potentialTreeBasisThm{family.Add(registry.ProofEntry{
	Name: "PotentialTreeBasis",
	Key:  "prop_17fbfaec16a38236",
	Reading: "A graph is a tree exactly when every assignment of oriented edge " +
		"differences has a unique potential after fixing one vertex to zero, over any field.",
	Deps: []registry.EntryLike{
		simple_graph.SpanningForest,
		simple_graph.GraphTree,
		simple_graph.TreeEdgeSeparates,
		simple_graph.TreeEdgeCount,
		simple_graph.TreeSplitsAtEdge,
		simple_graph.ComponentsPartition,
		simple_graph.DeleteEdgeConnectedIff,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(B). ∀R T:(B → B → bool). ∀F:field_ops(A). ∀u v:(set(B) → B). ∀x:B.",
		Hypotheses: []string{
			"finite(V)",
			"V ≠ ∅",
			"simple_graph_on(V, R)",
			"graph_connected(V, R)",
			"simple_graph_on(V, T)",
			"graph_edges(V, T) ⊆ graph_edges(V, R)",
			"field_on(F)",
			"x ∈ V",
			"∀e:set(B). e ∈ graph_edges(V, R) ⇒ e = {u(e), v(e)}",
		},
		Conclusion: "graph_tree(V, T) ⇔ " +
			"∀w:(set(B) → A). " +
			"    (∀e:set(B). e ∈ graph_edges(V, T) ⇒ w(e) ∈ F.carrier) ⇒ " +
			"    ∃h:(B → A). " +
			"        h(x) = F.zero ∧ " +
			"        image(h, V) ⊆ F.carrier ∧ " +
			"        (∀e:set(B). e ∈ graph_edges(V, T) ⇒ F.sub(h(u(e)), h(v(e))) = w(e)) ∧ " +
			"        (∀g:(B → A). " +
			"            g(x) = F.zero ∧ " +
			"            image(g, V) ⊆ F.carrier ∧ " +
			"            (∀e:set(B). e ∈ graph_edges(V, T) ⇒ F.sub(g(u(e)), g(v(e))) = w(e)) ⇒ " +
			"            ∀a:B. a ∈ V ⇒ g(a) = h(a))",
	},
		"R31 · §7 · Pressure/Mask/ProofPath. Integrate along tree paths with coefficients "+
			"0 and ±1. Cutting one edge and using the indicator potential of a component "+
			"isolates its coefficient. Conversely, disconnected components violate uniqueness "+
			"and a redundant edge imposes a path relation that prevents arbitrary assignments."),
})}

var TreeThresholdSpan = treeThresholdSpanThm{family.Add(registry.ProofEntry{
	Name: "TreeThresholdSpan",
	Key:  "prop_14c2f42874953bbc",
	Reading: "Every maximum-weight spanning tree preserves the graph components at " +
		"every weight threshold, so its tree paths realize optimal bottleneck weights.",
	Deps: []registry.EntryLike{
		ThresholdBasis,
		PotentialTreeBasis,
		simple_graph.ConnectedCut,
		simple_graph.ComponentsPartition,
		simple_graph.TreeEdgeSeparates,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(B). ∀R T:(B → B → bool). ∀w:(set(B) → real). ∀t:real.",
		Hypotheses: []string{
			"finite(V)",
			"V ≠ ∅",
			"simple_graph_on(V, R)",
			"graph_connected(V, R)",
			"simple_graph_on(V, T)",
			"graph_edges(V, T) ⊆ graph_edges(V, R)",
			"graph_tree(V, T)",
			"∀S:(B → B → bool). " +
				"    graph_tree(V, S) ∧ graph_edges(V, S) ⊆ graph_edges(V, R) ⇒ " +
				"    Σ_{e∈graph_edges(V, S)} w(e) ≤ Σ_{e∈graph_edges(V, T)} w(e)",
		},
		Conclusion: "graph_components(V, λx:B. λy:B. T(x, y) ∧ t ≤ w({x, y})) = " +
			"graph_components(V, λx:B. λy:B. R(x, y) ∧ t ≤ w({x, y}))",
	},
		"R28 · §7 · Pressure/Mask/ProofPath. Translate equality of threshold spans "+
			"into equality of components by R30 and R31. If the tree disconnected a "+
			"threshold component, insert a high-weight edge across the split and remove "+
			"a lower-weight edge on the tree path. This strictly improves the tree."),
})}
