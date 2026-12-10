# good_cover — balls of the chord distance of a manifold, and good covers refining every open cover

A good cover is an open cover whose nonempty finite intersections are connected and smoothly contractible inside one chart, which is what makes Čech cohomology of the constant sheaf on the cover compute de Rham cohomology, its Čech complex being the real cochains of the nerve. Good covers are cofinal: every open cover of an open set of a manifold has a countable refinement that is one, finite when the set is compact. The classical route takes geodesically convex balls of a Riemannian metric and needs the exponential map. This chapter takes another. A countable partition of unity subordinate to charts embeds the manifold in a space of finitely supported sequences, and the squared distance there, the chord distance, is smooth in charts and positive definite at the diagonal. The point of the manifold nearest a point of the chord between two nearby points is unique and depends smoothly on them, and small balls of the chord distance are convex for it, so finite intersections of balls contract along it. The inputs are the inverse function theorem and Taylor bounds in ℝⁿ.

For the exact statements, proof status and dependencies, run `xugo query family manifold/good_cover`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `ChartPartitionDef` | definition | `chart_partition⟨n⟩(T, 𝒜, ρ, c)`: a countable smooth partition of unity, each weight compactly supported in the domain of a compatible chart. |
| `ChordDistanceDef` | definition | `chord_distance⟨n⟩(ρ, c, p, z)`: the squared distance between the images of p and z under the embedding the partition gives. |
| `ChordMinimizerDef` | definition | `chord_minimizer⟨n⟩(T, ρ, c, p, q, s)`: a point nearest the point at time s of the chord from p to q. |
| `ChordBallDef` | definition | `chord_ball⟨n⟩(T, ρ, c, x, r)`: the points at chord distance less than r from x. |
| `SmoothGoodCoverDef` | definition | `smooth_good_cover⟨n⟩(T, 𝒜, U, 𝒮)`: open sets with union U whose nonempty finite intersections are connected and lie in one compatible chart with smoothly contractible image — weaker than diffeomorphic to ℝⁿ, enough for cohomology. |
| `PartitionChordDistance` | card | Under a chart partition the chord distance D is near each pair the sum of its first terms, is nonnegative and zero exactly on the diagonal, is smooth in every pair of compatible charts (read on vectors of length 2n), is bounded below uniformly off any neighbourhood of a point for points near it, and has positive definite Hessian in a chart at the diagonal — card |
| `ChordMinimizerMap` | card | The chord minimizer is p at s = 0, q at s = 1, and p when q = p; each point has a neighbourhood W inside a compatible chart where, for p, q in W and s in (−1/2, 3/2), it is the unique minimizer of (1 − s)D(p, ·) + sD(q, ·) and is smooth in the chart coordinates of (p, q, s) — card |
| `ChordBallsConvex` | card | Each point x has a radius R > 0 below which the chord ball about x is open, lies in such a neighbourhood W, and holds the chord minimizer of any two of its points for s in [0, 1] — card |
| `CountableSmoothGoodCover` | card | Every open cover of an open set U of a manifold has a countable refinement that is a good cover of U, finite when U is compact — card |

