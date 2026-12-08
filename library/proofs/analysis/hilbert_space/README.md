# hilbert_space — complex normed spaces and Hilbert spaces on module carriers

Complex vector spaces use the module record over `complex_ring`. Norms and inner products are explicit components; the inner product is linear in its first argument and conjugate linear in its second. All identities are guarded by the module carrier. Completeness uses the metric induced by subtraction, so a closed subspace retains the ambient distance.

Most of the inner-product theory runs on a positive semidefinite Hermitian form, not only on an inner product: Cauchy–Schwarz (through `real_order_field.NonnegQuadraticDiscriminant`), the diagonal seminorm, the parallelogram law, the midpoint estimate and the orthogonality of the minimizing residual hold there, and `InnerSpaceSemiInner` specializes them to inner products. The same forms meet their quotients in the second half of the chapter: a seminorm's quotient by its kernel is normed, and Banach when the seminorm is complete; a semidefinite form descends to an inner product on that quotient, Cauchy–Schwarz making a null vector pair to zero with everything.

The orthogonal complement and projection are defined on the carrier, and the projection is zero outside it. Inside, it is characterized as the subspace vector whose residual is perpendicular to the subspace (`ProjectionCharacterization`), the uniqueness half of the decomposition. Finite dimensionality is the algebraic finite-basis predicate, and does not silently assign a dimension to an infinite space; a closed bounded set in a finite-dimensional submodule is compact, and completeness and closedness follow from it.

## Files

- `norm.go` — normed spaces, their distance and topology.
- `semi_inner.go` — the semidefinite form: its laws, Cauchy–Schwarz, the diagonal seminorm, the inner-product norm.
- `subspace.go`, `product.go` — closed subspaces and products of Hilbert spaces.
- `orthogonal_complement.go`, `orthogonal_decomposition.go`, `orthogonal_projection.go` — the complement, the nearest point and the decomposition, the projection.
- `finite_compactness.go` — finite-dimensional Heine–Borel, kept as its own file: its ten sections (compact boxes and discs, the gap that independence keeps away from zero, the coordinate bound) are one argument a reader follows from top to bottom, about 1,350 lines.
- `finite_dimension.go` — its corollaries: a finite-dimensional normed space is Banach, a finite-dimensional submodule is closed.
- `seminorm_quotient.go`, `semi_inner_quotient.go` — the quotient of a seminorm and of a semidefinite form.

## Members

| Member | Statement or role |
|---|---|
| `NormedSpace` | Definition of `complex_normed_space` |
| `NormDistanceDef` | Definition of `norm_distance` |
| `NormTopologyDef` | Definition of `norm_topology` |
| `BanachSpace` | Definition of `complex_banach_space` |
| `InnerProductSpace` | Definition of `complex_inner_space` |
| `HilbertNormDef` | Definition of `hilbert_norm` |
| `HilbertSpace` | Definition of `complex_hilbert_space` |
| `OrthogonalComplementDef` | Definition of `hilbert_complement` |
| `OrthogonalProjectionDef` | Definition of `hilbert_projection` |
| `ProductInnerDef` | Definition of `direct_sum_inner` |
| `NormMetric` | The norm-induced distance is a metric on the module carrier |
| `NormDistanceZero` | in a complex module the norm distance from a vector to zero is its norm |
| `NormDistanceRestrict` | restricting a complex module to a set keeps its norm distance |
| `SemiInnerAddRight` | A semidefinite inner product is additive in its second argument |
| `SemiInnerSmulRight` | Scaling the second argument scales the form by the conjugate scalar |
| `SemiInnerDiagonal` | The diagonal of a semidefinite inner product is real |
| `SemiInnerDiagonalAddSmul` | The real part of the diagonal at a vector plus a scalar multiple is a quadratic in the scalar |
| `SemiInnerDiagonalSmul` | scaling a vector by c multiplies the diagonal by the squared modulus of c |
| `SemiInnerDiagonalAdd` | the real diagonal of a sum is the sum of the diagonals plus twice the real mixed term |
| `SemiInnerDiagonalQuadratic` | moving x along y by a real multiple of p(x, y) changes the diagonal by a real quadratic |
| `CauchySchwarz` | Cauchy–Schwarz for carrier vectors of a positive semidefinite Hermitian form |
| `InnerSpaceSemiInner` | An inner product satisfies the semidefinite inner-product laws |
| `SemiInnerNormSquare` | The square of the diagonal norm is the real part of the diagonal |
| `SemiInnerSeminorm` | The diagonal norm of a semidefinite form is a seminorm |
| `SemiInnerNormNonneg` | the diagonal norm of a semidefinite form is nonnegative |
| `SemiInnerOrthogonalLimit` | a limit of vectors orthogonal to a fixed vector is orthogonal to it |
| `InnerProductNorm` | The inner-product norm makes the module a complex normed space |
| `ClosedSubspace` | A closed linear subspace of a Hilbert space is Hilbert |
| `SemiInnerParallelogram` | The diagonal seminorm satisfies the parallelogram identity |
| `ClosedSubspaceNearestPoint` | in a Hilbert space every carrier vector has a nearest point in a closed submodule (stated with squared distances) |
| `OrthogonalDecomposition` | Every vector splits into its projection onto a closed subspace and a perpendicular remainder |
| `OrthogonalDecompositionUnique` | A vector has at most one decomposition into a submodule vector and a perpendicular remainder |
| `ProjectionLinearContraction` | Orthogonal projection onto a closed subspace is linear and contractive |
| `ProjectionCharacterization` | the projection is the subspace vector whose residual is perpendicular to the subspace |
| `OrthogonalComplementSubmodule` | the orthogonal complement of a carrier subset is a submodule under the semidefinite laws |
| `OrthogonalComplementClosed` | The orthogonal complement of a carrier subset is a closed submodule |
| `FiniteDimensionalHeineBorel` | A closed bounded set inside a finite dimensional submodule of a normed space is compact |
| `FiniteDimensionalClosed` | A finite dimensional submodule of a normed space is closed |
| `FiniteDimensionalComplete` | A finite dimensional normed space is Banach |
| `ProductHilbert` | The product module with the sum inner product is Hilbert |
| `SeminormDef` | Definition of `complex_seminorm` |
| `SeminormKernelDef` | Definition of `seminorm_kernel` |
| `QuotientNormDef` | Definition of `quotient_norm` |
| `SemiInnerDef` | Definition of `complex_semi_inner` |
| `QuotientInnerDef` | Definition of `quotient_inner` |
| `SeminormQuotientNormed` | for a seminorm v on M, its kernel is a submodule, the quotient by the kernel with the induced norm is a complex normed space, and the norm of a coset is v at any of its representatives |
| `SeminormQuotientComplete` | for a seminorm v on M in which every Cauchy sequence converges in v to a vector of M, the quotient by the kernel is a complex Banach space |
| `SemiInnerQuotient` | for a semidefinite Hermitian form p on M, its diagonal norm is a seminorm, the quotient by that seminorm's kernel with the induced pairing is a complex inner-product space, and the pairing's norm is the quotient norm |
