# number_field_lattice — trace duality, discriminants and embedded ideal lattices

The chapter works in a number field K placed inside ℂ (`nf_host`), with 𝒪 its ring of integers and d_K its discriminant. Trace duality comes first: the trace dual of an invertible fractional ideal I is the codifferent 𝒪* times I⁻¹, the integral trace matrix is nonsingular, the index [𝒪*:𝒪] is ∣d_K∣, and the codifferent has norm 1/∣d_K∣. The discriminant then controls ramification: a rational prime p with p ∈ P² for a prime P above it divides d_K, so all but finitely many primes are unramified.

The Minkowski embedding lists the archimedean places, the real ones first and the complex ones after, and reads K in real coordinates: an invertible ideal is a full lattice whose covolume √∣d_K∣·N(I) is the absolute value of its embedding determinant, and its trace dual has the reciprocal covolume. The convex-body theorem closes the chapter: Minkowski's theorem of `geometry_of_numbers`, read in the real coordinates of K, gives a nonzero element of an ideal in a large enough box, each complex place counting as two real dimensions.

## Definitions

| Member | Statement |
|---|---|
| `NfDiscriminantDef` | `nf_discriminant`: field_ops(complex) → real |
| `NfArchDef` | `nf_arch`: field_ops(complex) → set(complex → complex) |
| `NfMultDef` | `nf_mult`: (complex → complex) → num |
| `NfRealPlacesDef` | `nf_real_places`: field_ops(complex) → set(complex → complex) |
| `NfVolumeDef` | `nf_volume`: field_ops(complex) → set(complex) → real |
| `NfElementDiscriminantDef` | `nf_element_discriminant`: field_ops(complex) → complex → real |

## Members

### Trace duality and the codifferent

| Member | Statement |
|---|---|
| `TraceIdealDual` | For each invertible fractional ideal I, its trace dual is invertible and equals 𝒪_K* I⁻¹. Trace duality induces an involution on ideal classes. |
| `TraceDeterminant` | The integral trace matrix is nonsingular with basis-independent determinant, and [𝒪_K*:𝒪_K] equals the absolute discriminant. |
| `IdealDualBasis` | The trace-dual basis of an integer basis of a fractional ideal, inside its trace dual. |

### Ramification

| Member | Statement |
|---|---|
| `BelowPrime` | A prime above the rational prime p lies over p alone. |
| `UnramifiedUnlessSquare` | A prime P above p with p ∉ P² has ramification index 1. |
| `DiscriminantRamification` | Every rational prime outside the integral discriminant is unramified. The exceptional primes form a finite set. |

### Ideal lattices and their discriminants

| Member | Statement |
|---|---|
| `ScaledBasisDiscriminant` | Scaling a family by a rational c multiplies its discriminant by c²ⁿ |
| `EmbeddingDeterminant` | For elements b of the host field and a list u of its n embeddings, the squared determinant of the embedding matrix (u_i(b_j)) is the discriminant of b |
| `IntegerDenominator` | An invertible fractional ideal has a positive integer multiple that is a nonzero ideal of 𝒪_K. |
| `IntegralIdealLattice` | A nonzero ideal of 𝒪_K is a full integer lattice with an integer basis of [K:ℚ] elements. |
| `ScaledIndexedBasis` | Multiplying an integer submodule by a nonzero c carries an integer basis to an integer basis of the scaled module. |
| `IdealIntegerBasis` | An invertible fractional ideal has an integer basis of [K:ℚ] elements, all in K. |
| `IdealBasisDiscriminant` | The discriminant of an integer basis of an invertible fractional ideal I has absolute value N(I)²·∣d_K∣. |
| `IdealCombination` | For elements b(j) of an invertible fractional ideal and integers k(j), some element x of the ideal has, at every embedding u, real and imaginary parts Σ k(j)·re(u(b(j))) and Σ k(j)·im(u(b(j))). |

### Embeddings and places

| Member | Statement |
|---|---|
| `ArchPlaces` | The archimedean places are embeddings, one from each conjugate pair; a place whose conjugate is also a place is real. |
| `ArchPlacesFiniteNonempty` | A number field inside ℂ has finitely many archimedean places, at least one, and positive degree. |
| `NfMultBounds` | The weight of a place lies between 1 and 2. |
| `ArchSum` | A function blind to conjugation sums over the embeddings as its nf_mult-weighted sum over the places. |
| `PlacesEnumerated` | The places listed real first, then complex, with [K:ℚ] = s + 2t and products split along the list. |
| `TraceArchSum` | The trace over ℚ as the weighted sum of real parts at the places. |

### Interleaved lists

| Member | Statement |
|---|---|
| `InterleavedList` | A list from f below s, then g and h at s + 2l and s + 2l + 1. |
| `PairIndex` | An index in [s, s + 2t) is s + 2l or s + 2l + 1 with l < t. |
| `SumAlongListing` | A listing that splits every product also splits every sum. |

### The Minkowski embedding and coordinates

| Member | Statement |
|---|---|
| `ConjugatePairsDeterminant` | ∣det∣ of a complex matrix with real rows and conjugate row pairs is 2^t·∣det∣ of its real-and-imaginary-part matrix. |
| `MinkowskiEmbedding` | A fractional ideal in the real coordinates of the places: real places first, then complex, a real matrix M with 2^t∣det M∣ the covolume, and each integer vector gives a point of the ideal whose moduli at the places are read off the rows of M. |
| `RealCoordinatesDeterminant` | The embedding determinant is 2^t times the determinant of the real coordinates of a place listing. |
| `MinkowskiCoordinates` | Real coordinates φ, ψ on K in which the trace form, the weighted moduli and the embedding determinant are Euclidean. |
| `VolumeReciprocal` | An invertible ideal has positive covolume, and the covolumes of I and of its trace dual multiply to 1. |
| `MinkowskiLattice` | An invertible fractional ideal I has positive covolume nf_volume(K, I), its trace dual has the reciprocal covolume, and I has an integer basis b with ∣det(u_i(b_j))∣ = nf_volume(K, I) over the complex embedding matrix, for every listing u of the embeddings. |

### The convex body

| Member | Statement |
|---|---|
| `ConvexBody` | A centrally symmetric convex body of volume greater than 2^d times the lattice covolume contains a nonzero lattice point. In particular, embedding boxes give simultaneous size bounds. |
