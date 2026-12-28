# spectral_comparison — the compact normalized tensor spectrum and comparison at its points

A spectral point is a nonnegative function on the tensors on the sites that is one at the unit tensor, can only decrease under restriction, multiplies over tensor products and adds over direct sums (`asymptotic_spectrum`). The normalized spectrum, `compact_spectrum`, holds the spectral points that vanish off the tensors on the sites, with the topology of pointwise convergence. The chapter proves that the normalized spectrum is compact (`NormalizedSpectrumCompact`), and that comparison at its points is restriction of large tensor powers up to subexponentially many copies, and strict comparison restriction with none (`SpectralComparison`).

`SpectralComparison` reads the tensors on the sites, up to restriction both ways, as a semiring ordered by restriction, a Strassen preorder whose characters are points of the normalized spectrum. Strassen's theorem then turns comparison at every point into restriction of the powers up to subexponentially many copies, and `SubexponentialRestrictionMonotone` gives the converse. Under strict comparison the gap is uniform on the compact spectrum, so a block of source factors is priced below a block of target factors one shorter, and a single copy count serves every repetition of the blocks. A power of the target priced above the binary diagonal at every point does not factor across any cut, so each cut is crossed by a binary diagonal (`cut_rank.RankTwoAcrossCut`), and these join into the binary diagonal on all the sites in a further power (`cut_rank.BinaryDiagonalFromCrossingPairs`); spare target factors then absorb the copies.

It reads the restriction laws and tensor powers of `vector/tensor/tensor_spectrum/tensor_restriction`, the cut ranks and diagonals of `vector/tensor/tensor_spectrum/cut_rank`, whose table it reads (it carries tensor_restriction's), Strassen's theorem of `vector/tensor/strassen_preorder` and the compactness of `topology/`. Its table names the restriction classes, their sum, product, order, zero, unit, numerals and powers, the Strassen order they make, and the topology of pointwise convergence. `vector/tensor/tensor_spectrum/tensor_scalar_extension` reads it.

In [the rank-one cut argument](strict_binary_growth.go), a product word
selects a label even off the active sites. Its even and odd coordinates
select labels of the two factors, and the coefficient splits along those
same coordinates.

In [TensorClassProductMonoid](tensor_classes.go), commuting or regrouping
factors gives restrictions in both directions. These pass through
`TensorClassEquality` before multiplication is read on the quotient.
The label encodings of the two products may differ.

## Definitions

| Member | Statement |
|---|---|
| `CompactSpectrumDef` | `compact_spectrum`: ring_ops(A) → set(B) → set(site_tensor(A, B) → real) |
| `SpectrumTopologyDef` | `spectrum_topology`: ring_ops(A) → set(B) → set(set(site_tensor(A, B) → real)) |
| `PowerCopiesDef` | `power_copies`: ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → num → num → bool |

## Members

### Spectral comparison

| Member | Statement |
|---|---|
| `SpectralComparison` | [Proof](spectral_comparison_main.go) Over a field, on a finite set of at least two sites, the normalized tensor spectrum is compact and nonempty. Spectral comparison is equivalent to restriction of powers with subexponentially many copies. Strict comparison eventually gives restriction without extra copies. |
| `SubexponentialRestrictionMonotone` | [Proof](subexponential_restriction.go) On a finite nonempty set of sites, when the powers of T are restrictions of subexponentially many copies of the powers of U, every spectral point is at most as large at T as at U. |
| `NonzeroTensorPriceBounds` | [Proof](word_diagonal.go) Over a field, on a nonempty set of sites, a point of the normalized spectrum prices a nonzero tensor on the sites between one and the number of its words. |

### Restriction classes

| Member | Statement |
|---|---|
| `TensorClassRepresentative` | [Proof](tensor_classes.go) The representative chosen in the restriction class of a tensor on the sites lies on the sites and restricts both ways with the tensor. |
| `TensorClassInQuotient` | The restriction class of a tensor on the sites is one of the restriction classes. |
| `TensorClassEquality` | Two tensors on the sites have the same restriction class exactly when each is a restriction of the other. |
| `TensorClassOrder` | The restriction class of one tensor on the sites lies below that of another exactly when the first tensor is a restriction of the second. |
| `TensorClassProduct` | Over a commutative ring, the product of the restriction classes of two tensors on the sites is the class of their tensor product. |
| `TensorClassSum` | Over a commutative ring, on a nonempty set of sites, the sum of the restriction classes of two tensors on the sites is the class of their direct sum. |
| `TensorClassProductMonoid` | Over a commutative ring, on a finite set of sites, the restriction classes form a commutative monoid under the product, with the class of the unit tensor as unit. |
| `TensorNumeralClassDiagonal` | Over a commutative ring, on a finite nonempty set of sites, the n-th numeral class is the class of the diagonal with n labels. |
| `TensorClassesStrassenOrder` | Over a field, on a finite set of at least two sites, the restriction classes, ordered by restriction, are a Strassen preorder. |
| `TensorClassCharacterSpectrumPoint` | Over a commutative ring, on a finite nonempty set of sites, a character of the Strassen order of the restriction classes, read at the class of each tensor on the sites and as zero off them, is a point of the normalized spectrum. |

### The spectrum's topology

| Member | Statement |
|---|---|
| `NormalizedSpectrumCompact` | [Proof](spectrum_compact.go) On a finite nonempty set of sites, the normalized tensor spectrum is compact in the topology of pointwise convergence. |
| `NormalizedSpectrumSpace` | On a finite nonempty set of sites, the normalized spectrum is a compact Hausdorff space on which evaluation at each tensor on the sites is continuous. |
| `ZeroPaddedSpectrum` | On a finite set of sites, padding a spectral point by zero off the tensors on the sites gives a point of the normalized spectrum. |
