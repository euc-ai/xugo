# int_lattice — the integers as scalars, triangular bases and finite index, modules over the integers, and combinations of degree zero

Coordinate projection and positive pivots give triangular bases for subgroups of finite-rank integer lattices. Remainder boxes then count finite quotients without requiring a full normal-form algorithm: a submodule of full rank has a triangular basis pivoted on the diagonal, and its index is the product of the pivots. The columns of a square integer matrix with nonzero determinant span such a submodule, and its index is the absolute value of the determinant.

Three sections follow the members table: the integer scalar rings inside a field of characteristic zero, modules over the integers (natural multiples as sums of copies, homomorphisms of the additive group, additive subgroups as submodules), and the integer combinations of degree zero on a set of points. The discrete subgroups of ℝʳ and their integer bases are the `real_discrete_subgroup` chapter.

## Members

| Member | Statement |
|---|---|
| `IntegerLatticeDef` | `integer_lattice`: ring_ops(A) → set(A) → bool |
| `FullIntegerLatticeDef` | `full_integer_lattice`: field_ops(A) → set(A) → bool |
| `IntegerRationalIndependence` | A finite set is independent over the integer image exactly when it is independent over the rational image. |
| `IntegerBasisRationalSpan` | A finite integer basis is a rational basis of the rational span, whose dimension is the basis size. |
| `FullLatticeBasisRational` | An integer basis of a full integer lattice is a rational basis of the field, and on the lattice its rational coordinates are its integer ones |
| `IntegerTriangularBasisDef` | `integer_triangular_basis`: num → set(num → int) → num → (num → num → int) → (num → num) → bool |
| `SubmoduleFreeTriangular` | Every submodule of the integer vectors supported below n has a basis of at most n vectors with positive last pivots in increasing order. |
| `FullRankTriangularBasis` | A submodule of the integer vectors supported below n with a finite basis of n vectors has a triangular basis of n rows whose pivots are the diagonal coordinates. |
| `LinearCombinationCoordinate` | A coordinate of an integer combination of integer vectors is the same combination of their coordinates. |
| `TriangularQuotientRepresentatives` | Every coset has a unique representative whose coordinates lie between zero and the positive diagonal pivots. |
| `TriangularIndexProduct` | A submodule with a triangular basis of n rows pivoted on the diagonal has finite index, the product of the diagonal entries. |
| `ScaledLatticeMembership` | A vector of ℤⁿ lies in m·ℤⁿ exactly when m divides each of its coordinates. |
| `FiniteModuleOrderAnnihilates` | A finite integer module is annihilated by its order: card(M)·x = 0 for every vector x. |
| `IndexAnnihilatesQuotient` | Multiplying by the index of a finite-index submodule sends the whole module into the submodule. |
| `FiniteIndexPositive` | A submodule of an integer module with finitely many cosets has positive index. |
| `IntegerBasisSizeUnique` | Two finite bases of an integer module have the same size. |
| `NonzeroScalarInjective` | Multiplication by a nonzero integer is one-to-one on an integer module with a finite basis. |
| `IndexedBasisIsomorphism` | An indexed basis of n vectors identifies an integer module with the integer vectors supported below n. |
| `FullRankIffFiniteIndex` | A submodule has finite index exactly when it has a finite basis of the ambient rank. |
| `IntegerMatrixImageIndex` | The image of a nonsingular square integer matrix has finite index equal to the absolute value of its determinant. |
| `BoundedIndexSubmodulesFinite` | An integer module with a finite basis has only finitely many submodules of finite index at most n. |
| `IntegerHomomorphismsAgree` | Two homomorphisms of a group into the integers that take the same values agree once the second is nonnegative wherever the first is at least some N. |

## Integer scalar rings

The native integer ring is a principal ideal domain: every ideal is an
additive subgroup of the integers and its nonnegative additive generator
generates the ideal. The integer image of a field of characteristic zero
is a principal ideal domain whose fraction field is the rational image;
the ambient field is a module over each image. Restriction of scalars along
the integer map preserves submodules, spans and finite generation. In
characteristic zero the map is injective, so it also preserves independence
and bases.

| Member | Statement |
|---|---|
| `IntegerRingPrincipalIdealDomain` | The native integer ring is a principal ideal domain |
| `IntegerScalarRestriction` | In characteristic zero, restriction along the integer map preserves submodules, spans, bases and finite generation |
| `IntegerRationalImagesStructure` | The integer image is a principal ideal domain inside the rational image, whose fraction carrier it is |
| `IntegerRationalImageModules` | A field of characteristic zero is a module over its integer image and over its rational image |

## Modules over the integers

The multiple of a vector by n + 1 is the vector plus its multiple by n,
so the multiple by a natural number n is the sum of n copies of the
vector. A homomorphism of the additive group therefore carries the
multiple by n to the n-th power, and an additive subgroup, holding the
sums of copies of its members and their negatives, is a submodule.

| Member | Statement |
|---|---|
| `IntSmulSuc` | over the integers, `int_of_num(suc(n)) • x = x + int_of_num(n) • x` |
| `ConstantSumCardinalityMultiple` | In an integer module, summing one vector over a finite index set gives the vector times the number of indices. |
| `NaturalScalarIteratedSum` | In an integer module, a natural number m acting on x is the sum of m copies of x. |
| `IntSmulToPower` | a homomorphism from the additive group of a module over the integers carries the multiple of x by n to the n-th power of the image of x |
| `IntegerLinearFromAdditive` | over the integers a homomorphism between the additive groups of two modules is linear |
| `IntSubgroupSubmodule` | over the integers every additive subgroup of a module is a submodule |

## Combinations of degree zero

| Member | Statement |
|---|---|
| `degreeZeroExpansion` | an integer combination of points of T whose coefficients sum to zero is the sum, over its support, of its coefficients times the differences δ_q − δ_b from any base point b |
| `exceptionalDifference` | under a submodule N holding the differences at the ordinary points, the difference at p lies in N once N holds l times it and a relation of degree zero with coefficient −(l·k + 1) at p that vanishes at the other exceptional points |
| `DegreeZeroSubmodule` | a submodule of the free ℤ-module on T holds every combination of degree zero once it holds δ_p − δ_b at every ordinary point and, at each exceptional point p, l·(δ_p − δ_b) and a degree-zero relation with coefficient −(l·k + 1) at p that vanishes at the other exceptional points |
| `DegreeZeroCombinationsSubmodule` | the integer combinations of degree zero on T form a submodule of the free ℤ-module on T. |
| `PointDifferenceDegreeZero` | δ_p − δ_b for two points of T is a combination of degree zero on T. |
