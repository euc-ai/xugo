# tensor_rational_modular — comparison between rational and modular tensor formats

The chapter proves the cut-rank theorem `TwoErrorCutRank` on its base layer: the modular base and its windows, the indices and powers of site tensors, the integers of ℂ, the kernel rows of a factored matrix, words split across a cut and the ranks of tensors across it, the binary-word pigeonhole with its signed kernel vector, and integer rounding and parity. The comparison at modular spectral points (`RationalTwoErrors`), the tree crossing rule and the insertion of midpoints are stated as cards.

`TwoErrorCutRank` says that rational two-error approximation does not raise the rank across a cut. Were the rank a of X across the cut above r, an a × a minor of actual rows and columns, approximated at a high power from the powers of Y, would make bounded integer row measurements identify two binary words. Their difference, a nonzero vector with entries −1, 0 and 1 (`SignedKernelVector`), annihilates the rounded rows (`RoundedRowKernel`), and the scaled integral inverse of the minor (`ClearedMatrixInverse`, `PoweredInverse`) forces it to vanish by parity (`SignParity`).

Prescribe the two wire values to a new leg. If the constraints fail, separate them, eliminate that leg and track both errors in the unblocked preorder. Insert midpoints first and use dyadic density for general ratios.

## Definitions

| Member | Statement |
|---|---|
| `ModularBaseDef` | `modular_base`: field_ops(complex) |
| `ModularPowerDef` | `modular_power`: site_tensor(complex, B) → num → site_tensor(complex, B) |
| `ModularDigitDef` | `modular_digit`: (num → num) → num → num → num |
| `ModularWindowDef` | `modular_window`: field_ops(complex) → num → complex → bool |
| `ModularErrorDef` | `modular_error`: field_ops(complex) → num → complex → bool |
| `ModularTermDef` | `modular_term`: set(B) → site_tensor(complex, B) → (B → (num → num) → (num → num) → complex) → (B → num → num) → complex |
| `ModularMapsDef` | `modular_maps`: field_ops(complex) → set(B) → num → (B → (num → num) → (num → num) → complex) → bool |
| `ModularApproxDef` | `modular_approx`: field_ops(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → num → num → num → real → ((B → (num → num) → (num → num) → complex) → bool) → bool |
| `ModularRationalDef` | `modular_rational`: set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool |
| `ModularCutDef` | `modular_cut`: set(B) → set(B) → site_tensor(complex, B) → num → bool |
| `ModularPointDef` | `modular_point`: set(B) → (site_tensor(complex, B) → real) → bool |
| `ModularLengthDef` | `modular_length`: (site_tensor(complex, B) → real) → B → B → real |

## Members

| Member | Statement |
|---|---|
| `TwoErrorCutRank` | [Proof](two_error_cut_rank.go) Rational two-error approximation does not raise the rank across a cut: if Y splits across the cut U into r separated terms and X lies below Y in the rational two-error preorder, X splits there into r terms too. |
| `RationalTwoErrors` | The rational two-error preorder on at least two sites is characterized by comparison at every modular spectral point. — card |
| `TreeCrossingRule` | If all rational modular wire distances satisfy the tree four-point condition, crossings of width w admit at most 2^(w/D) planar terms of accuracy Aw and height C(A,D)w for every positive A,D and sufficiently large w. The two side widths sum to at most w. — card |
| `RationalMidpoints` | Rational modular wire distances are closed under pullback, positive rescaling and limits. Intermediate points can be inserted at any ratio while preserving all old distances. — card |

### The modular base and its windows

| Member | Statement |
|---|---|
| `ModularBaseRing` | [Proof](modular_base.go) The scalar ring of the modular base is the ring of ℂ restricted to the rational numbers. |
| `ModularBaseField` | The modular base is a field of characteristic zero whose ring and field share one carrier, whose integers are those of ℂ and whose inverse is that of ℂ. |
| `ModularBaseEmbedding` | The carrier of the modular base is the rational image of ℂ, and the inclusion into ℂ, padded by zero off the carrier, is an embedding of the modular base. |
| `ModularBaseRational` | The modular base is its own field of rational numbers. |
| `ModularBaseIntegers` | The algebraic integers of the modular base are rational integers. |
| `ModularBaseNaturals` | Every natural number lies in the modular base. |
| `ModularPowerOn` | The powers of a site tensor over the modular base are site tensors over it. |
| `ModularPowerSucc` | The (n + 1)-st power of a site tensor is the tensor times its n-th power. |
| `WindowBound` | [Proof](modular_window.go) A scalar in a window of height h lies in the modular base and has absolute value at most 2ʰ. |
| `WindowDyadic` | A scalar in a window of height h becomes a rational integer when multiplied by 2ʰ. |
| `ScaledWindow` | Multiplied by 2ʰ, a scalar in a window of height h is a rational integer of absolute value at most 2ʰ · 2ʰ. |
| `ErrorDigit` | A scalar of the modular base within the error of height h is within 1/2ʰ of 2ʰ · t for a rational integer t, its high digit. |
| `CommonDenominator` | A finite set of scalars of the modular base has a common denominator: a positive natural number d with d · x a rational integer for each x of the set. |
| `ModularTermRational` | [Proof](rational_scalars.go) A modular term of a site tensor over the modular base, under local maps whose values lie in a window, is a scalar of the modular base. |
| `MatrixCommonDenominator` | A finite matrix of scalars of the modular base has a common denominator: a positive natural number d and an integer matrix B with d · F(i, j) = B(i, j) at every entry. |
| `ClearedMatrixInverse` | A matrix M with an inverse N, both with entries in the modular base, clears to integers: for a positive natural number d the matrix d · M is an integer matrix B₀, and an integer matrix B₁ inverts B₀ up to a positive natural number q. |

### Indices and powers of site tensors

| Member | Statement |
|---|---|
| `ProductLabelCoefficient` | [Proof](site_labels.go) A word labelled by the product of two site tensors splits, site by site, into its even coordinates, labelled by the first factor, and its odd coordinates, labelled by the second; its coefficient in the product is the product of their coefficients. |
| `PowerWordEncoding` | [Proof](modular_powers.go) n indices of a site tensor X, one for each factor of its n-th power, encode site by site an index of the power whose coefficient is the product of their coefficients. |
| `PowerIndexSplit` | An index of the (n + 1)-st power of Y splits into its even coordinates, an index of Y, and its odd coordinates, an index of the n-th power, and its coefficient is the product of theirs. |
| `PowerIndexCount` | The n-th power of a site tensor over the modular base has finitely many indices, at most Nⁿ of them for N the number of indices of the tensor. |
| `ScaledPowerCoefficients` | A scalar d that clears the coefficients of Y to integers of ℂ of absolute value at most h clears those of its n-th power: dⁿ times each is an integer of ℂ of absolute value at most hⁿ. |
| `PoweredInverse` | Matrices F and G inverse to each other up to a scalar q on the letters E are, read on the words over a finite set of k positions, inverse to each other up to qᵏ. |

### Integers in ℂ

| Member | Statement |
|---|---|
| `ComplexIntegerMap` | [Proof](complex_integers.go) The integer map of ℂ sends each integer z to the complex number z. |
| `ComplexNaturalPower` | In ℂ the n-th power of a natural number a is the natural number aⁿ. |
| `ComplexIntegerImage` | The integers of ℂ are the complex numbers k for an integer k. |
| `IntegerImageFolds` | Finite sums and finite products of integers of ℂ are integers of ℂ. |
| `IntegerProductBound` | A product of two integers of ℂ bounded by u and v in absolute value is an integer of ℂ bounded by u · v. |
| `ProductAbsBound` | A finite product of k complex numbers, each at most h in absolute value, is at most hᵏ in absolute value. |
| `IntegerFoldBounds` | For k integers of ℂ, each at most h in absolute value, their sum is an integer of ℂ at most k · h and their product one at most hᵏ in absolute value. |
| `ConstantFactorProduct` | A constant factor d comes out of a finite product of k complex numbers as dᵏ. |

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
| `BinaryWordCollision` | [Proof](binary_collision.go) A coding of the binary words of length M by words of length K over N letters, with N^K < 2^M, codes two different words alike. |
| `SignedKernelVector` | Integer rows of length M with entries at most H in absolute value, k of them with (2MH + 1)ᵏ < 2^M, annihilate a nonzero vector with entries −1, 0 and 1. |
| `VanishingIntegerSum` | [Proof](integer_rounding.go) A finite sum of integers vanishes when its terms lie within e of real numbers whose sum vanishes and e times the number of terms is below one. |
| `RoundedRowKernel` | An integer row that rounds a real multiple of an integer row P, each entry within e, annihilates every vector with entries −1, 0 and 1 that P annihilates, once e times the length of the row is below one. |
| `SignParity` | An odd multiple of −1, 0 or 1 is even only for 0. |
