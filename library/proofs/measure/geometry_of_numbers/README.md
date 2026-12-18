# geometry_of_numbers — lattice points in convex bodies of ℝⁿ

The geometry of numbers counts the points of a lattice that a set of ℝⁿ
must hold once its volume is large enough. The chapter is stated over
product Lebesgue measure on the Borel sets of ℝⁿ and the lattice
M·ℤⁿ of a nonsingular real matrix M, and it holds the two classical
steps. Blichfeldt's lemma cuts a bounded Borel set into its pieces in
the unit cells of ℤⁿ, translates each piece into the unit cube, and
finds two points with an integral difference when the measure exceeds 1,
since the translated pieces cannot be disjoint. Minkowski's convex body
theorem pulls a symmetric convex body back along x ↦ 2Mx, truncates it
to a cube where its measure still exceeds 1, and applies Blichfeldt's
lemma: the midpoint of the two points it finds is a nonzero lattice point
of the body.

## Members

| Member | Statement |
|---|---|
| `Blichfeldt` | A Borel set inside a cube [−N, N)ⁿ whose measure exceeds 1 holds two distinct points whose difference has integer coordinates. |
| `MinkowskiConvexBody` | A Borel, convex, symmetric set of ℝⁿ whose measure exceeds 2ⁿ·\|det M\| holds a nonzero point of the lattice M·ℤⁿ. |
