# good_cover — balls of the chord distance of a manifold, and good covers refining every open cover

A good cover is an open cover whose nonempty finite intersections are connected and smoothly contractible inside one chart, which is what makes Čech cohomology of the constant sheaf on the cover compute de Rham cohomology, its Čech complex being the real cochains of the nerve. Good covers are cofinal: every open cover of an open set of a manifold has a countable refinement that is one, finite when the set is compact. The classical route takes geodesically convex balls of a Riemannian metric and needs the exponential map. This chapter takes another. A countable partition of unity subordinate to charts embeds the manifold in a space of finitely supported sequences, and the squared distance there, the chord distance, is smooth in charts and positive definite at the diagonal. The point of the manifold nearest a point of the chord between two nearby points is unique and depends smoothly on them, and small balls of the chord distance are convex for it, so finite intersections of balls contract along it. The inputs are the inverse function theorem and Taylor bounds in ℝⁿ.

For the exact statements, proof status and dependencies, run `xugo query family manifold/good_cover`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `ChartPartitionDef` | definition | `chart_partition(M, ρ, c)`: a countable smooth partition of unity on `M`, each weight compactly supported in the domain of a compatible chart. |
| `ChordDistanceDef` | definition | `chord_distance⟨n⟩(ρ, c, p, z)`: the squared distance between the images of p and z under the embedding the partition gives. |
| `ChordMinimizerDef` | definition | `chord_minimizer(M, ρ, c, p, q, s)`: a point of `M` nearest the point at time s of the chord from p to q. |
| `ChordBallDef` | definition | `chord_ball(M, ρ, c, x, r)`: the points of `M` at chord distance less than r from x. |
| `SmoothGoodCoverDef` | definition | `smooth_good_cover(M, U, 𝒮)`: open sets in `M.topology` with union U whose nonempty finite intersections are connected and lie in one compatible chart with smoothly contractible image — weaker than diffeomorphic to ℝⁿ, enough for cohomology. |
| `ChartPartitionExists` | theorem | A smooth manifold with nonempty space admits a countable chart partition. |
| `ChartPartitionPositiveWeight` | theorem | Every manifold point has a positive partition weight whose compatible chart contains the point. |
| `WeightedChartCoordinateSmooth` | theorem | Multiplying a chart coordinate by its partition weight gives a smooth function on the manifold. |
| `ChordDistanceFinitePrefix` | theorem | If both points' weights vanish from index N onwards, their chord distance is the sum of the terms below N. |
| `ChordDistanceDiagonalHessian` | theorem | With the first endpoint fixed, the chord distance has positive definite Hessian in the second endpoint at the diagonal. |
| `PartitionChordDistance` | theorem | Under a chart partition the chord distance D is near each pair the sum of its first terms, is nonnegative and zero exactly on the diagonal, is smooth in every pair of compatible charts (read on vectors of length `2 * M.dim`), is bounded below uniformly off any neighbourhood of a point for points near it, and has positive definite Hessian in a chart at the diagonal |
| `ChordDistanceContinuous` | theorem | A chart partition's chord distance is jointly continuous on the product of the manifold with itself. |
| `ChordMinimizerEscapeBound` | theorem | A point with weighted distance no greater than q's lies within five times the chord distance from p to q, measured from p. |
| `ChordMinimizerLocalized` | theorem | For endpoints near x, the weighted distance attains its global minimum inside any prescribed open neighbourhood of x. |
| `ChordMinimumStationaryInChart` | theorem | At a minimizing point within a compatible chart, every coordinate derivative of the smooth weighted distance vanishes. |
| `MatrixKernelDeterminantNonzero` | theorem | A square real matrix with trivial kernel has nonzero determinant. |
| `SmoothStationaryBranch` | theorem | An invertible derivative in the stationary variables gives a smooth, locally unique branch of stationary points. |
| `PackedGradientJacobianKernel` | theorem | The packed gradient Jacobian has trivial kernel when its Hessian block is positive definite. |
| `PackedParameterTube` | theorem | An open set that contains the packed diagonal for a closed parameter interval also contains every packed pair from a common neighbourhood, uniformly over the interval. |
| `ChordParameterPacking` | theorem | A chord parameter vector is determined by its two endpoint coordinate blocks and the scalar parameter. |
| `ChordMinimizerLocalPatch` | theorem | Near each diagonal parameter vector, the chord minimum is strict and varies smoothly in chart coordinates at admissible times. |
| `ChordMinimizerMap` | theorem | The chord minimizer is p at s = 0, q at s = 1, and p when q = p; each point has a neighbourhood W inside a compatible chart where, for p, q in W and s in (−1/2, 3/2), it is the unique minimizer of (1 − s)D(p, ·) + sD(q, ·) and is smooth in the chart coordinates of (p, q, s) |
| `ScalarChordDeviationBound` | theorem | With second derivative bounded in absolute value by B on [0,1], the error of scalar chord interpolation at s is at most B·s·(1−s)/2. |
| `ChordBallOpen` | theorem | Every chord ball centred at a point of the manifold is open. |
| `SquaredNormChordIdentity` | theorem | The squared norm of a chord point is the weighted squared norms of its endpoints minus s(1−s) times their squared distance. |
| `PartitionFeatureSmooth` | theorem | Each scalar feature of a chart partition is smooth. |
| `PositiveWeightCoordinateBound` | theorem | A lower bound on a partition weight controls chart coordinate separation by feature separation. |
| `ChordProjectionDistanceBound` | theorem | A bound on the distance of a competitor from the chord gives a bound on the projected point's distance from the center. |
| `ChordDistanceFeaturePrefix` | theorem | A finite cutoff represents chord distance as a squared Euclidean feature distance. |
| `SmoothVectorChordDeviationBound` | theorem | The image of a coordinate segment under a smooth map deviates from the chord of its endpoint images by a uniform quadratic bound on a compact convex subset. |
| `ChordProjectionInSmallBall` | theorem | For nearby endpoints, the projected point's squared distance from the center is at most the weighted squared endpoint distances. |
| `ChordBallsConvex` | theorem | Each point x has a radius R > 0 below which the chord ball about x is open, lies in such a neighbourhood W, and holds the chord minimizer of any two of its points for s in [0, 1] |
| `ChordConvexNeighbourhood` | theorem | Every point of an open set has a smaller chord ball inside it that lies in a chart and is preserved by the chord minimizer. |
| `PackedHomotopyContractible` | theorem | A smooth packed homotopy with the contraction endpoint values gives a smooth contraction on an open cylinder neighbourhood. |
| `PackedParameterRangeOpen` | theorem | The packed vectors with endpoint blocks in open sets and a final parameter in an open interval form an open set. |
| `FixedFirstBlockCoordinates` | theorem | Prepending a fixed endpoint to a vector with a time coordinate gives the required endpoint blocks and time coordinate. |
| `ChordInvariantContractible` | theorem | A charted open set preserved by the chord minimizer has a smoothly contractible coordinate image. |
| `SmoothContractibleConnected` | theorem | A smoothly contractible open set is connected by the images of its contraction trajectories. |
| `ChartImageConnected` | theorem | Connectedness transfers from an open subset’s chart image through the chart homeomorphism. |
| `ChordGoodIntersection` | theorem | A nonempty finite intersection of opens preserved by the same chord minimizer is connected and smoothly contractible in a chart. |
| `ChordGoodCover` | theorem | Open sets lying in minimizer charts and preserved by the same chord minimizer form a good cover of their union. |
| `OpenGoodCoverAmbient` | theorem | A good cover of an open submanifold is a good cover of that open set in the ambient manifold. |
| `CountableSmoothGoodCover` | theorem | Every open cover of an open set U of a smooth manifold `M` has a countable refinement that is a good cover of U, finite when U is compact |
