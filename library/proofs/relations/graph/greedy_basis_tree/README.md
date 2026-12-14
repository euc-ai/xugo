# greedy_basis_tree — greedy bases and spanning forests

Translate equality of threshold spans into equality of components by R30 and R31. If the tree disconnected a threshold component, insert a high-weight edge across the split and remove a lower-weight edge on the tree path. This strictly improves the tree.

Follow the [proof route for R28](../../../../erh_card_graph.md#r28) for prerequisites and sources.

## Members

| Member | Statement |
|---|---|
| `ThresholdBasis` | [R30](../../../../erh_card_graph.md#r30) A greedy independent subfamily of a finite weighted vector list spans the full threshold subspace at every weight threshold. — card |
| `PotentialTreeBasis` | [R31](../../../../erh_card_graph.md#r31) A graph is a tree exactly when every assignment of oriented edge differences has a unique potential after fixing one vertex to zero, over any field. — card |
| `TreeThresholdSpan` | [R28](../../../../erh_card_graph.md#r28) Every maximum-weight spanning tree preserves the graph components at every weight threshold, so its tree paths realize optimal bottleneck weights. — card |
