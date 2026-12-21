# placement_convexity — prices are convex as the indices of a tensor move along geodesics

Move the marked indices of a tensor, each from a(i) to b(i) to the point at
the fraction t(i) of the way (`metric_between`, topology/metric_space),
with any joint law of their endpoints whose marginals are the fractions:
the price is at most the mean of the endpoint prices under that law. Moved
one at a time (index_convexity), the indices give the bound under the
product law, each mark put at its second endpoint independently. For any
other law, splitting each index repeatedly bounds the price by a table of
endpoint prices whose differences along each mark lie in windows that halve
with each split; at the leaves the table is nearly additive across the
marks, where every joint law with the same marginals gives nearly the same
mean. With both ends of a wire moving together this is the convexity of
the distance between two geodesics. Moving the indices from one placement
to another changes the price, times log 2, by at most their displacements
weighted by the logs of their dimensions (`JointMotion`).

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Laws on the subsets of a finite set (means.go)

The product law on the subsets of insert(m, J), m new, read one point at a
time: a subset X of J keeps its weight times 1 − t(m), insert(m, X) takes
X's weight times t(m), and a mean under the law folds onto the subsets of
J. `ProductLawMarginals` and `IndependentRelocation` are proved by this
fold.

| Member | Statement |
|---|---|
| `ProductLawMarginals` | the product law on the subsets of K, each i put in independently with probability t(i), is a probability law with marginals t |
| `NearAdditiveMean` | two probability laws on the subsets of a finite K with the same one-point marginals give means of N that differ by at most the total width of the windows of N's differences |

## The tables of the split tree (windows.go)

A table bounds a price at each endpoint configuration, the set of marks
placed at their second endpoint; its difference along a mark is what it
drops when the mark is added. Moving one mark between its endpoints
(`markMove`) gives each mark its window. A table lowered at each
configuration to its min with itself at the mark i toggled, shifted by a
constant, keeps the window of every other mark (`toggledMin`): the two
cuts of a split and the tightening are such mins. Tightening clamps a
mark's differences into [−D, D], D what moving the mark costs, so that
after a split, where half a window plus the slack can reach past it, the
choice of the wire's degree (`placed_networks.ExteriorLevelWires`) still
sees the window's midpoint inside it. One split at a mark (`splitStep`)
cuts the table at the window's midpoint, the slack to either side, and
leaves each term of the split half the window plus the slack. By
induction on the splits left (`splitTree`), the price at the z-placement
is at most n times the table's mean under any law with the marginals t,
plus each mark's error, its window shrunk by its splits and the slack
they add, plus a bit of S per split; at the leaves `NearAdditiveMean`
trades the product law for any law with the same marginals at the cost of
the remaining widths, and `PlacementJointConvexity` reads the bound at
every power.

## Joint convexity (convexity.go)

| Member | Statement |
|---|---|
| `IndependentRelocation` | moving the marked indices K of a nonzero tensor to the points z at the fractions t, the rest placed by x: its price is at most the mean, under the product law on the subsets X of K, of its price with X at b and K ∖ X at a |
| `PlacementJointConvexity` | moving the marked indices to the points z at the fractions t, the price is at most the mean of the endpoint prices under any law with those marginals |
| `PriceBusemannConvexity` | with z between a and b and w between c and e, at the same fraction t of the way, the distance from z to w is at most (1 − t) times the distance from a to c plus t times the distance from b to e |

## Joint motion (joint_motion.go)

`JointMotion` moves the marked indices one at a time. Each move changes the price, times log 2, by at most that index's displacement weighted by the log of its dimension, and the moves telescope to the displacement bound, read in both directions. For a common interpolation fraction t, joint convexity of the placement price over the corners of the moved indices, with weight 1 − t on the corner that moves no index and t on the corner that moves all of them, bounds the intermediate price by the weighted mean of the two endpoint prices.

| Member | Statement |
|---|---|
| `CommonFractionConvexity` | Over an integral domain, moving every marked index of a nonzero tensor the same fraction t of the way along its geodesic puts the price at most at the combination of the endpoint prices with weights 1 − t and t. |
| `JointMotion` | Moving the marked indices of a nonzero tensor changes its price, times log 2, by at most the sum of their displacements weighted by the logs of their dimensions; moving each the same fraction t of the way puts the price at most at the combination of the endpoint prices with weights 1 − t and t. |
