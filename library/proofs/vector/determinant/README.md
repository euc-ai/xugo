# determinant — finite Leibniz determinants over carrier-aware rings

The determinant of an n × n matrix over a commutative ring carrier is its
Leibniz sum: over the permutations of the points below n, the sign times the
product of the entries P(i, p(i)), the fold `module_sum(c.mul, c.one, …)`
of the ring's multiplicative monoid, so every monoid law of module_sum applies
to it. The empty determinant is one.

The sign reads the [parity of a permutation](../../algebra/group/symmetric_group/README.md#inversions-and-parity).
It is the ring's one for an even permutation and minus one for an odd one.

Each Leibniz term reads every column once, so the determinant is additive and
homogeneous in each column. It vanishes on two equal columns because the even
and the odd permutations pair off term by term under the transposition of
those columns; the argument never divides by two and holds in characteristic
two, where d = −d says nothing. An alternating form is therefore determined
by its value at the identity: expanded over the permutations, two forms that
agree at the identity agree at every permutation matrix, column swap by
column swap (`AlternatingFormUniversal`). Multiplicativity, and with it
invariance under a change of basis, follows. The triangular case is read off
the Leibniz sum directly: only the identity permutation avoids a zero below
the diagonal. Over an integral domain, a matrix P whose columns combine to
zero with weights w, w(j) ≠ 0, has determinant zero
(`DeterminantDependentColumns`): the identity with column j replaced by the
weights is a matrix Q with det Q = w(j), and P·Q has column j zero, so
det(P)·w(j) = det(P·Q) = 0, where w(j) ≠ 0 forces det(P) = 0.

Over a field, det(P) ≠ 0 exactly when the columns of P form a basis and
exactly when P has a two-sided inverse (`DeterminantZeroIffDependent`),
the three conditions proved in a cycle through the column map of P,
which [matrix](../matrix/README.md) shows linear with column j the image
of the indicator of j: a nonzero determinant makes the column map one to
one (`MatrixColumnMapInjective`, over any integral domain) and the
columns a basis, a column basis gives a two-sided inverse through a
linear section of the column map, and a right inverse already makes the
determinant nonzero by multiplicativity
(`RightInverseDeterminantNonzero`, over any integral domain).

The expansion of a multilinear form, from one column through every column
to the universality of alternating forms, has a vocabulary of its own:
maps pinned at k, the reset of a map at k, the index-map matrix whose
column s is the basis vector at f(s).
Along one column the expansion is the free module's: as a function of that
column the form is a linear map out of the free module on the points below
n (`ColumnMultilinearHom`), so it is the sum of the column's entries times
its values at the indicators (`free_module.FreeHomExpand`), and below n the
indicator of m is the basis vector e_m. Every column at once is an induction
on k whose steps reindex finite sums over the maps pinned at k. The
expansion's products read the entries column by column, as P(p(j), j), where
the Leibniz sum reads P(i, p(i)); the two never meet, because universality
compares two expansions of the same kind. The transpose is where they do:
reindexed by p⁻¹, the product of P(p(i), i) is the product of P(i, p⁻¹(i)),
and p⁻¹ has the parity of p, so the Leibniz sum of the transpose is the
Leibniz sum of P reindexed by inversion.

The adjugate is a concrete cofactor matrix: entry (i, j) is the determinant
after replacing column i by the j-th basis vector, with zero padding outside
the active square. Replacing column j of P by a vector v gives a determinant
linear in v, the coordinates of v times the cofactors of column j, summed
(`DeterminantReplaceColumnExpansion`), and this expansion along a column
gives adj(P)P = det(P)I; transposing it gives P adj(P) = det(P)I, both over
every commutative ring. Over a carrier field, `matrix_inverse` scales this
adjugate by the inverse determinant; its inverse law requires det(P) ≠ 0.
`MatrixInverse` reads that law off the adjugate identity: det(P)⁻¹ comes
out of either product with P, leaving det(P)⁻¹·det(P)·I = I. These
formulas let smooth matrix families use polynomial entries and a single
reciprocal.

A ring homomorphism carries a determinant to the determinant of the images
of the entries (`DeterminantRingMap`), its signs and its products term by
term; read at the projection onto the quotient by the ideal of c, it makes
matrices congruent entry by entry modulo c have determinants congruent
modulo c (`DeterminantCongruent`). A derivation L of the ring
differentiates a determinant one column at a time
(`DeterminantDerivation`), and expanding each differentiated column
against its cofactors gives Jacobi's formula: L(det P) is the trace of
adj(P) times the matrix of the derivatives of the entries of P
(`DeterminantDerivativeTrace`).

Over a field the converse of `MatrixColumnMapInjective` holds: a matrix
whose column map has trivial kernel has nonzero determinant
(`ColumnMapKernelNonsingular`). The column map is then one to one, its
image has the full dimension of the coordinate module and so is all of it,
and the columns, the images of the indicators, form a basis. A diagonal
matrix has the sum of its diagonal as trace and their product as
determinant (`DiagonalTraceDeterminant`), and matrices P and D intertwined
by a nonsingular V, P·V = V·D, have one trace and one determinant
(`SimilarTraceDeterminant`): D is V⁻¹·(P·V), the trace of a product does
not see the order of its factors, and a change of basis keeps the
determinant.

Over ℝ the determinant meets the kernel of a matrix whose action is
written with sums below n. A real square matrix with trivial kernel has
nonzero determinant (`MatrixKernelDeterminantNonzero`), the field fact read
at the real field. Any real array,
cut off to zero outside the n × n square (`MatrixOverTruncation`), keeps its
determinant of size n (`DeterminantSquareAgree`), so an array whose first n
rows kill no nonzero vector below n has nonzero determinant
(`TrivialKernelNonsingular`). Conversely a nonzero determinant gives a
two-sided inverse written with sums below n, the cofactor inverse of the cut
(`RealMatrixInverse`), and with it the rows kill no nonzero vector
(`NonsingularTrivialKernel`). An array within R of c times the identity,
entry by entry, with n·R < c, is nonsingular
(`DiagonalDominanceNonsingular`): a vector its rows kill has
|c|·Σ|v(k)| ≤ n·R·Σ|v(k)|, so it vanishes below n.

The statements read [matrix](../matrix/README.md)'s table of
abbreviations — the column map, a scalar multiple c·P of a matrix — and
add two names of their own: the maps pinned at k, and the sign of a
permutation as a member of the ring.

## Members

| Member | Statement |
|---|---|
| `PermutationMatrixDef` | `permutation_matrix`: ring_ops(A) → num → permutation(num) → num → num → A |
| `DeterminantDef` | `determinant`: ring_ops(A) → num → (num → num → A) → A |
| `ColumnMultilinearDef` | `column_multilinear`: ring_ops(A) → num → ((num → num → A) → A) → bool |
| `AlternatingFormDef` | `alternating_form`: ring_ops(A) → num → ((num → num → A) → A) → bool |
| `AdjugateDef` | `matrix_adjugate`: ring_ops(A) → num → (num → num → A) → num → num → A |
| `MatrixInverseDef` | `matrix_inverse`: field_ops(A) → num → (num → num → A) → num → num → A |
| `AdjugateOver` | The adjugate remains a matrix over the carrier ring |
| `DeterminantReplaceColumnExpansion` | Replacing column j of P by a vector v gives a determinant linear in v: the coordinates of v times the cofactors of column j, summed |
| `AdjugateIdentity` | P adj(P) = adj(P) P = det(P) I |
| `MatrixInverse` | For nonzero determinant the cofactor inverse lies over the field and is a two-sided inverse |
| `LeibnizFactorsIn` | Both factors of a Leibniz term of a matrix over c, the sign as ±1 of the ring and the product of the entries P(k, q(k)), lie in c |
| `SignValueAfterTransposition` | The sign's value in the ring, one or minus one, is negated by composing with a transposition |
| `DeterminantColumnMultilinear` | The determinant of a matrix over a commutative ring lies in the ring and is additive and homogeneous in each column |
| `DeterminantInCarrier` | A determinant of a matrix over the ring belongs to the ring carrier |
| `DeterminantRingMap` | Applying a ring homomorphism to a determinant gives the determinant of the entrywise images |
| `DeterminantCongruent` | Matrices congruent entry by entry modulo c have determinants congruent modulo c |
| `DeterminantDerivation` | A derivation of the ring takes a determinant to the sum of the determinants obtained by differentiating one column at a time |
| `DeterminantCofactorDerivative` | Jacobi's formula in cofactor form: a derivation of the ring takes det P to the sum over i and j of the derivative of P(j, i) times the cofactor adj(P)(i, j) |
| `DeterminantDerivativeTrace` | Jacobi's formula: a derivation of the ring takes det P to the trace of adj(P) times the matrix of the derivatives of the entries of P |
| `DeterminantEqualColumns` | A matrix over c with two equal columns has determinant zero, in every characteristic |
| `AlternatingFormScalarMultiple` | A multiple of an alternating form by a member of the ring is alternating |
| `AlternatingFormSwapColumns` | Exchanging two columns of a matrix changes the sign of an alternating form |
| `DeterminantAlternating` | The determinant is an alternating form of the columns, and swapping two columns negates it |
| `ColumnMultilinearHom` | A form multilinear in the columns is linear in each column: with the other columns of P fixed, u ↦ F(P with column j replaced by u) is a module homomorphism from the free module on the points below n to the ring |
| `MultilinearColumnExpansion` | A form multilinear in the columns expands along any column j below n in the standard basis: F(P) is the sum over m < n of P(m, j) times F at P with column j replaced by the basis vector e_m |
| `PinnedMapsExtension` | The maps sending the points below k + 1 below n and fixing every point from k + 1 on are the maps that do so for k with their value at k reset to a point below n: the reset is one to one on the pairs (f, m), and its image is the larger set |
| `PinnedMapsFinite` | Finitely many maps send the points below k below n and fix every point from k on |
| `MultilinearMapExpansion` | A form multilinear in the columns, at a matrix P over c, is the sum over the maps f of the points below n into themselves, fixed from n on, of the product of the entries P(f(j), j) times the form at the matrix whose column j is the basis vector at f(j) |
| `AlternatingFormPermutationExpansion` | An alternating form at a matrix is the sum over the permutations of the products of the entries P(p(j), j) times the form at the permutation matrix |
| `AlternatingFormUniversal` | An alternating form is its value at the identity times the determinant: `F(P) = F(matrix_identity(c, n)) * determinant(c, n, P)` |
| `DeterminantMultiplicative` | The determinant of a product of two matrices over c is the product of their determinants |
| `DeterminantChangeBasis` | Conjugating a matrix by two matrices whose product is the identity leaves its determinant unchanged: det(Q·(P·U)) = det(P) when Q·U = I |
| `DeterminantTriangular` | A matrix over c that vanishes below the diagonal has the product of its diagonal entries as determinant: `determinant(c, n, P) = module_sum(c.mul, c.one, {i:num \| i < n}, λi:num. P(i, i))` |
| `DeterminantIdentity` | The identity matrix has determinant one |
| `DeterminantScale` | For c in the ring and P a d by d matrix over it, c·P is a matrix over the ring and its determinant is c^d times det(P) |
| `DeterminantTranspose` | A matrix over c and its transpose have the same determinant |
| `DeterminantDependentColumns` | Over an integral domain, a matrix whose columns combine to zero with weights not all zero has determinant zero |
| `RightInverseDeterminantNonzero` | Over an integral domain, a square matrix with a right inverse has nonzero determinant |
| `MatrixColumnMapInjective` | Over an integral domain a matrix with nonzero determinant acts injectively on finite coordinate vectors |
| `DeterminantZeroIffDependent` | Over a field, a matrix has nonzero determinant exactly when its columns form a basis, and exactly when it has a two-sided inverse |
| `ColumnMapKernelNonsingular` | Over a field, a square matrix whose column map has trivial kernel has nonzero determinant |
| `DiagonalTraceDeterminant` | A diagonal matrix with its diagonal values in a commutative ring is a matrix over the ring, with the sum of the values as trace and their product as determinant |
| `SimilarTraceDeterminant` | Over a field, square matrices P and D with P·V = V·D for a nonsingular V have the same trace and the same determinant |
| `MatrixRightInverseOnto` | Over a field on the whole type, P acts onto when P·Q has nonzero determinant for some Q |
| `IntegerMatrixNonsingularLift` | Every square integer matrix is congruent entry by entry, modulo a positive integer, to a matrix with nonzero determinant |
| `DeterminantRestrictRing` | Restricting a ring to a set leaves every determinant unchanged |
| `DeterminantSquareAgree` | Two matrices with the same entries on the n × n square have the same determinant of size n |
| `DeterminantRowAddition` | Adding a multiple of another row keeps the determinant |
| `DeterminantRowScale` | Scaling a row by t scales the determinant by t |
| `DeterminantRowPair` | Rows x + s·y and x + t·y in place of x and y multiply the determinant by t − s |
| `MatrixOverTruncation` | An array cut off outside the n × n block is a matrix over R |
| `MatrixKernelDeterminantNonzero` | A square real matrix with trivial kernel has nonzero determinant |
| `DiagonalDominanceNonsingular` | A real n × n matrix within R of c times the identity, entry by entry, with n·R < c, has nonzero determinant |
| `TrivialKernelNonsingular` | A real n × n matrix whose rows kill no nonzero vector has nonzero determinant |
| `RealMatrixInverse` | A real n × n matrix of nonzero determinant has a two-sided inverse, written with sums below n |
| `NonsingularTrivialKernel` | The rows of a real n × n matrix of nonzero determinant kill no nonzero vector |
| `LeftInverseRecoversVector` | A left inverse of a real square matrix recovers a vector from its image. |
| `DualColumns` | A real n × n matrix of nonzero determinant whose rows are dual to the rows of N has its columns dual to those of N, written with sums below n |
| `CommonPerpendicular` | [Proof](plane.go) Plane vectors any two of which are dependent share a nonzero perpendicular direction. |
| `PlaneCramer` | Cramer's rule for two linear equations in two unknowns whose coefficients have a nonzero determinant. |
