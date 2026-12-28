# greedy_basis_tree — greedy bases and spanning forests

Translate equality of threshold spans into equality of components by `ThresholdBasis` and `PotentialTreeBasis`. If the tree disconnected a threshold component, insert a high-weight edge across the split and remove a lower-weight edge on the tree path. This strictly improves the tree.

## Members

| Member | Statement |
|---|---|
| `ThresholdBasis` | A greedy independent subfamily of a finite weighted vector list spans the full threshold subspace at every weight threshold. — card |
| `PotentialTreeBasis` | A graph is a tree exactly when every assignment of oriented edge differences has a unique potential after fixing one vertex to zero, over any field. — card |
| `TreeThresholdSpan` | Every maximum-weight spanning tree preserves the graph components at every weight threshold, so its tree paths realize optimal bottleneck weights. — card |
