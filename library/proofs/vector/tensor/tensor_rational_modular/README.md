# tensor_rational_modular — comparison between rational and modular tensor formats

The chapter proves the cut-rank theorem `TwoErrorCutRank` over the modular base of `vector/tensor/modular_base`, whose windows, powers of site tensors and integers of ℂ it reads, on a layer of its own: the kernel rows of a factored matrix, words split across a cut and the ranks of tensors across it, the binary-word pigeonhole with its signed kernel vector, and integer rounding and parity. The comparison at modular spectral points (`RationalTwoErrors`), the tree crossing rule and the insertion of midpoints are stated as cards.

`TwoErrorCutRank` says that rational two-error approximation does not raise the rank across a cut. Were the rank a of X across the cut above r, an a × a minor of actual rows and columns, approximated at a high power from the powers of Y, would make bounded integer row measurements identify two binary words. Their difference, a nonzero vector with entries −1, 0 and 1 (`SignedKernelVector`), annihilates the rounded rows (`RoundedRowKernel`), and the scaled integral inverse of the minor (`modular_base.ClearedMatrixInverse`, `modular_base.PoweredInverse`) forces it to vanish by parity (`SignParity`).

Write each row as the rounded row G plus d times the digit row H. Applied to a vector v in the kernel of G, the row gives d times the action of H. The sum splits term by term and d is independent of the column.

Prescribe the two wire values to a new leg. If the constraints fail, separate them, eliminate that leg and track both errors in the unblocked preorder. Insert midpoints first and use dyadic density for general ratios.

## Members

| Member | Statement |
|---|---|
| `TwoErrorCutRank` | [Proof](two_error_cut_rank.go) Rational two-error approximation does not raise the rank across a cut: if Y splits across the cut U into r separated terms and X lies below Y in the rational two-error preorder, X splits there into r terms too. |
| `RationalTwoErrors` | The rational two-error preorder on at least two sites is characterized by comparison at every modular spectral point. — card |
| `TreeCrossingRule` | If all rational modular wire distances satisfy the tree four-point condition, crossings of width w admit at most 2^(w/D) planar terms of accuracy Aw and height C(A,D)w for every positive A,D and sufficiently large w. The two side widths sum to at most w. — card |
| `RationalMidpoints` | Rational modular wire distances are closed under pullback, positive rescaling and limits. Intermediate points can be inserted at any ratio while preserving all old distances. — card |

### Kernel rows of a factored matrix

| Member | Statement |
|---|---|
| `FactoredKernelRows` | [Proof](coordinate_modules.go) A complex matrix that factors through a finite set K, its entry (i, j) the sum over k ∈ K of F(i, k) · G(j, k), has a set of rows, no more of them than K has members, whose common kernel is the kernel of the whole matrix. |

### Words split across a cut

| Member | Statement |
|---|---|
| `CutRestriction` | [Proof](cut_words.go) Restricting a word on S to a part U of S, padding off U, gives a word on U. |
| `CutJoin` | A word on U and a word on S ∖ U join, by reading the first on U and the second off U, into a word on S. |
| `CutRecombine` | A word on S is the join of its restrictions to U and to S ∖ U. |
| `CutComplement` | Padding a word on S over U is restricting it to S ∖ U. |
| `CutJoinRestrictions` | Restricting the join of a word p on U and a word q on S ∖ U to U gives back p, and to S ∖ U gives back q. |
| `CutJoinBijection` | [Proof](cut_factors.go) Joining a word on U with a word on S ∖ U maps the pairs of such words one-to-one onto the words on S. |

### Ranks across a cut

| Member | Statement |
|---|---|
| `UnitCutRank` | [Proof](cut_rank.go) The unit tensor splits across every cut into one separated term. |
| `ProductCutRank` | Cut ranks multiply under the tensor product: if V splits across the cut U into r separated terms and W into t, their product splits there into r · t. |
| `PowerCutRank` | If Y splits across the cut U into r separated terms, its n-th power splits there into rⁿ. |
| `CutProductSplit` | A product over the sites S of local factors, each reading x and the join of u on the cut U with v off it, is the product over U of the factors reading x restricted to U and u, times the product over S ∖ U of those reading x restricted off U and v. |
| `ModularTermCutFactors` | [Proof](cut_factors.go) A modular term of a site tensor that splits across the cut U into r separated terms splits there into r separated terms too. |
| `MixtureCutFactors` | A weighted sum of m modular terms of a site tensor that splits across the cut U into r separated terms splits there into m · r separated terms. |

### Binary words and integer rounding

| Member | Statement |
|---|---|
| `BinaryWordCollision` | [Proof](binary_collision.go) A coding of the binary words on a finite set J by words on a finite set I over N letters, with N^card(I) < 2^card(J), codes two different words alike. |
| `SignedKernelVector` | Integer rows indexed by a finite set I, on a finite set J of columns, with entries at most H in absolute value and (2 card(J) H + 1)^card(I) < 2^card(J), annihilate a nonzero vector on J with entries −1, 0 and 1. |
| `VanishingIntegerSum` | [Proof](integer_rounding.go) A finite sum of integers vanishes when its terms lie within e of real numbers whose sum vanishes and e times the number of terms is below one. |
| `RoundedRowKernel` | An integer row that rounds a real multiple of an integer row P, each entry within e, annihilates every vector with entries −1, 0 and 1 that P annihilates, once e times the length of the row is below one. |
| `SignParity` | An odd multiple of −1, 0 or 1 is even only for 0. |
