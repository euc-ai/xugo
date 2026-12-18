# real_discrete_subgroup — discrete subgroups of ℝʳ and their integer bases

A vector of ℝʳ is a real sequence that vanishes from r on, and a discrete
subgroup of ℝʳ, `real_discrete_subgroup(r, L)`, is a set L of them that holds
0 and the difference of any two of its points and has finitely many points
in every box. The chapter proves that such a subgroup has a basis over the
integers once it is large enough: once it holds r vectors of nonzero
determinant, or once it comes within a fixed distance R of every point of
ℝʳ. Linear coordinates dual to r of its vectors that separate it give,
coordinate by coordinate, a basis triangular in those coordinates: the vector
of least positive k-th coordinate among those the coordinates above k kill
(`CoordinateTriangularBasis`). The inverse of the matrix of r vectors of
nonzero determinant supplies such coordinates, and the triangular basis again
has nonzero determinant (`DiscreteFullRankBasis`). A subgroup that comes
within R of every point holds vectors within R of N times each standard basis
vector, N = r·R + 1, and their matrix is nonsingular by diagonal dominance
(`DiscreteLatticeBasis`). In a hyperplane of positive weights in ℝⁿ, dropping
the last coordinate reduces to ℝⁿ⁻¹, and the basis lifts to n − 1 vectors
that, with 𝟙, form a nonsingular matrix (`HyperplaneLatticeBasis`). The unit
theorem reads the last at the logarithms of the units of a number field.

## Definitions

| Member | Statement |
|---|---|
| `RealDiscreteSubgroupDef` | `real_discrete_subgroup(r, L)`: L holds 0 and the difference of any two of its points, its points vanish from r on, and every box holds finitely many of them. |

## Members

| Member | Statement |
|---|---|
| `CoordinateTriangularBasis` | A subgroup of the real sequences with linear coordinates dual to r of its vectors, separating it on the first r entries and leaving finitely many of its vectors in the unit box, is generated over the integers by r vectors triangular in those coordinates with positive diagonal. |
| `DiscreteFullRankBasis` | A subgroup of ℝʳ finite in every box containing r vectors of nonzero determinant has a basis of r vectors of nonzero determinant. |
| `DiscreteLatticeBasis` | A discrete subgroup of ℝʳ coming within R of every point has a basis of r vectors of nonzero determinant. |
| `HyperplaneLatticeBasis` | A discrete subgroup of a weighted hyperplane of ℝⁿ coming within R of every point of it has n − 1 vectors that, with 𝟙, form a nonsingular matrix, and every point of the subgroup is an integer combination of them. |
