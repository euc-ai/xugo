# index_convexity — the price is convex as one index of a tensor moves along a geodesic

Move one index of a tensor from a site a to a site b through a site c at
the fraction u of the way (`metric_between`, topology/metric_space): its
price at c is at most the mix (1 − u) times its price at a plus u times
its price at b. The proof prices the n-th power of the tensor with the
index split by a wire on two fresh indices (placed_networks): each term
of the split costs at most the tensor at A or at B together with wires
whose dimensions are binomial coefficients, and choosing the degree of
the exterior algebra balances the two up to an error that vanishes as n
grows.
Moving several indices at once is placement_convexity's.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## The prices of the split (split.go)

| Member | Statement |
|---|---|
| `ExteriorFirstPrice` | the first term of the exterior split, nonzero and with its new index at c, costs at most V with m at b plus a wire a–c of degree l and a wire c–b of degree l + 1 |
| `ExteriorSecondPrice` | the second term of the exterior split, nonzero and with its new index at c, costs at most V with m at a plus a wire a–c of degree l − 1 and a wire c–b of degree l |
| `ExteriorFirstPriceAtStart` | the first term of the exterior split, nonzero and with its new index at a, costs at most V with m at a plus the wire a–b of degree l |
| `ExteriorSecondPriceAtEnd` | the second term of the exterior split, nonzero and with its new index at b, costs at most V with m at b plus the wire a–b of degree l |
| `ExteriorSplitBound` | one split: a tensor with a wire of degree l adjoined costs at most a bound both nonzero terms of the split keep, plus a bit of S |

## One index along a geodesic (one_index.go)

| Member | Statement |
|---|---|
| `OneIndexConvexity` | moving one index of a nonzero tensor to the point c at the fraction u of the way from a to b: its price at c is at most (1 − u) times its price at a plus u times its price at b |
