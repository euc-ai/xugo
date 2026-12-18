# tensor_spectrum_geometry — the spectrum of a tensor format and its geometry

A tensor on a set of sites has a set of labels at each site and a coefficient at each word, a choice of one label at every site (`site_tensor`); T is a restriction of U when finitely many linear maps at single sites carry U to T. A spectral point is a nonnegative function on the tensors on the sites that is one at the unit tensor, can only decrease under restriction, multiplies over tensor products and adds over direct sums (`asymptotic_spectrum`). The normalized spectrum, `compact_spectrum`, holds the spectral points that vanish off the tensors on the sites, with the topology of pointwise convergence. The chapter proves that the normalized spectrum is compact (`NormalizedSpectrumCompact`); that comparison at its points is restriction of large tensor powers up to subexponentially many copies, and strict comparison restriction with none (`SpectralComparison`); that a spectral point of a field extends along an embedding into an algebraically closed field (`ScalarExtension`); and that a spectral point bounds the tensors in the Zariski closure of the restrictions of a tensor as it bounds those restrictions (`Degeneration`). The members tables group by subject what these rest on: the laws of restriction under products and direct sums, the labels and words of products and direct sums, tensor powers and spectral values, the topology of the spectrum, the lift of coefficients along a ring homomorphism, restriction matrices and their descent, and the cut ranks and diagonals of a tensor; lemmas of general algebra and growth come last.

`SpectralComparison` reads the tensors on the sites, up to restriction both ways, as a semiring ordered by restriction, a Strassen preorder whose characters are points of the normalized spectrum. Strassen's theorem then turns comparison at every point into restriction of the powers up to subexponentially many copies, and `SubexponentialRestrictionMonotone` gives the converse. Under strict comparison the gap is uniform on the compact spectrum, so a block of source factors is priced below a block of target factors one shorter, and a single copy count serves every repetition of the blocks. A power of the target priced above the binary diagonal at every point does not factor across any cut, so each cut is crossed by a binary diagonal (`RankTwoAcrossCut`), and these join into the binary diagonal on all the sites in a further power (`BinaryDiagonalFromCrossingPairs`); spare target factors then absorb the copies.

`ScalarExtension` pulls the normalized spectrum of the algebraically closed field back along the embedding. The pullback is continuous (`ScalarPullbackContinuous`), so its image is compact, and a point outside the image is separated from it by two tensors (`TensorPairSeparatesCompact`). Their lifts compare strictly over the big field, so large powers of one are restrictions of the same powers of the other (`SpectralComparison`). Over the image of the base field, where the transported point prices tensors as the base field does, that restriction descends to a finite extension (`FiniteRestrictionDescent`), whose degree costs a constant factor at every power (`ScalarRestrictionDegreeBound`); large powers outgrow the factor (`real_exp_log.PowersOutgrowConstant`), and the separation is contradicted.

`Degeneration` works with the n-th powers. Their coefficients are monomials of degree at most n in the coefficients of the tensor, the same monomials for every tensor with its labels (`PowerCoefficientsAreMonomials`). The closure puts the table of these monomials at T in the span of their tables at the restrictions of U, so the n-th power of T is a combination of at most (n + 1)ᵐ n-th powers of restrictions of U, m the number of words (`module_dimension.PairingInterpolation`). Each scaled term is a restriction of the n-th power of U (`ScalarMultipleRestricts`), and their sum costs at most one copy of it more than their number (`FiniteSumPriceBound`): f(T)ⁿ ≤ k·f(U)ⁿ with k polynomial in n, whence f(T) ≤ f(U) (`real_exp_log.PolynomialFactorsKeepOrder`).

`JointMotion` moves the legs one at a time. Each move changes the price by at most that leg's displacement weighted by the log of its dimension, and the moves telescope to the displacement bound, read in both directions. For a common interpolation fraction t, joint convexity of the placement price over the corners of the moved legs, with weight 1 − t on the corner that moves no leg and t on the corner that moves all of them, bounds the intermediate price by the weighted mean of the two endpoint prices.

## Definitions

| Member | Statement |
|---|---|
| `CompactSpectrumDef` | `compact_spectrum`: ring_ops(A) → set(B) → set(site_tensor(A, B) → real) |
| `SpectrumTopologyDef` | `spectrum_topology`: ring_ops(A) → set(B) → set(set(site_tensor(A, B) → real)) |
| `SitePowerDef` | `site_power`: ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B) |
| `PowerCopiesDef` | `power_copies`: ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → num → num → bool |

## Members

### Restriction laws

| Member | Statement |
|---|---|
| `MutualRestrictionEquivalence` | [Proof](restriction_laws.go) Being restrictions of each other is an equivalence on the tensors on a set of sites. |
| `ProductCommutativeUpToRestriction` | Over a commutative ring, the tensor product of two tensors is a restriction of the product in the other order. |
| `ProductAssociativeUpToRestriction` | Over a commutative ring, the two bracketings of a triple tensor product are restrictions of each other. |
| `DirectSumCommutativeUpToRestriction` | Over a commutative ring, on a nonempty set of sites, the direct sums of two tensors in the two orders are restrictions of each other. |
| `LeftSummandRestricts` | Over a commutative ring, a tensor is a restriction of its direct sum with another. |
| `DirectSumWithEmptyDiagonal` | Over a commutative ring, a tensor and its direct sum with the empty diagonal are restrictions of each other. |
| `EmptyDiagonalRestricts` | Over a commutative ring, the empty diagonal on a nonempty set of sites is a restriction of every tensor there. |
| `ZeroTensorPowersRestrict` | Over a commutative ring, on a nonempty set of sites, every positive power of a zero tensor is a restriction of the same power of any tensor. |
| `ProductUnitUpToRestriction` | [Proof](product_labels.go) Over a commutative ring, a tensor and its product with the unit tensor are restrictions of each other. |
| `ProductPreservesBothRestrictions` | [Proof](product_restriction.go) Over a commutative ring, restrictions of both factors give a restriction of their tensor products. |
| `DirectSumPreservesBothRestrictions` | [Proof](direct_sum_restriction.go) Over a commutative ring, on a nonempty set of sites, restrictions of both summands give a restriction of their direct sums. |
| `DirectSumAssociativityUpToRestriction` | [Proof](direct_sum_associativity.go) Over a commutative ring, on a nonempty set of sites, the two bracketings of a direct sum of three tensors are restrictions of each other. |
| `TensorDistributivityUpToRestriction` | [Proof](tensor_distributivity.go) Over a commutative ring, the product of a tensor with a direct sum and the direct sum of the two products are restrictions of each other. |

### Labels, words and direct-sum tags

A label of a tensor product pairs a label of each factor, the first at its even places and the second at its odd places. A label of a direct sum pairs a tag, at its even places, naming the summand, with a payload, at its odd places, a label of that summand. A word of a tensor on a set of sites picks a label at every site of the set and is the default label off it.

| Member | Statement |
|---|---|
| `SummandTagsDistinct` | [Proof](direct_sum_tags.go) The tags of the two summands of a direct sum are different labels. |
| `DirectSumLabels` | At an active site, a label of a direct sum is the first tag paired with a label of the first summand or the second tag paired with a label of the second, and the label it pairs is its payload. |
| `DirectSumLabelTags` | At an active site, a label of a direct sum lies in the block of the first summand exactly when its tag is the first tag, and in the block of the second exactly when its tag is the second. |
| `UniformTagsExclusive` | On a nonempty set of sites, no word carries the first tag at every site of the set and the second tag at every site of the set. |
| `DirectSumCoefficientByTags` | The coefficient of a word of a direct sum is the first summand's coefficient at its payloads when it carries the first tag at every active site, the second summand's when it carries the second tag at every active site, and zero otherwise. |
| `FirstSummandPayloads` | A word of a direct sum that carries the first tag at every active site has a label of the first summand as its payload at every site. |
| `SecondSummandPayloads` | A word of a direct sum that carries the second tag at every active site has a label of the second summand as its payload at every site. |
| `LabelledWordOnSites` | A choice of a label of a tensor on a set of sites at every site is a word of the tensor. |
| `ProductLabelHalves` | [Proof](product_labels.go) A label of a tensor product at a site is exactly a pairing of a label of the first factor, read at its even places, with a label of the second, read at its odd places. |
| `WordLabelAtSite` | A word of a tensor on a set of sites reads a label of the tensor at every site. |
| `ProductWordComponents` | [Proof](restriction_laws.go) A word of a tensor product splits site by site into words of the two factors, and its coefficient is the product of theirs. |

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

### Tensor powers and spectral values

| Member | Statement |
|---|---|
| `SpectralComparison` | [Proof](spectral_comparison_main.go) Over a field, on a finite set of at least two sites, the normalized tensor spectrum is compact and nonempty. Spectral comparison is equivalent to restriction of powers with subexponentially many copies. Strict comparison eventually gives restriction without extra copies. |
| `SubexponentialRestrictionMonotone` | [Proof](subexponential_restriction.go) On a finite nonempty set of sites, when the powers of T are restrictions of subexponentially many copies of the powers of U, every spectral point is at most as large at T as at U. |
| `Degeneration` | [Proof](degeneration.go) Over a field, on a nonempty set of sites, a tensor T in the Zariski closure of the restrictions of U with its labels (every polynomial in the coefficients that vanishes at those restrictions vanishes at T) has f(T) ≤ f(U) at every spectral point f. |
| `PolynomialCurve` | [Proof](polynomial_curve.go) Over an infinite field, a tensor that starts a polynomial curve whose value at every nonzero parameter restricts from U is priced at most as U by every spectral point. |
| `JointMotion` | [Proof](joint_motion.go) Moving the legs of a nonzero tensor changes its price by at most the sum of displacements weighted by log dimensions, in consistent units. Motion with a common interpolation parameter is jointly convex. |
| `SitePowerClauses` | [Proof](site_power.go) The zeroth tensor power is the unit and each further power multiplies by the tensor. |
| `SitePowerRestrictRing` | Restricting the scalar ring to a subset leaves tensor powers unchanged. |
| `SpectralPowerValue` | At the n-th power of a tensor on the sites, a spectral point takes the n-th power of its value at the tensor. |
| `PowerPreservesRestriction` | On a finite set of sites, the n-th power of a restriction of U is a restriction of the n-th power of U. |
| `PowerLabelsAgree` | [Proof](power_coefficients.go) Two tensors with the same labels have n-th powers with the same labels. |
| `PowerCoefficientsAreMonomials` | Each coefficient of the n-th power of a tensor is a monomial in its coefficients, each word's coefficient raised to at most the n-th power, and the same monomial for every tensor with its labels. |
| `ScalarMultipleRestricts` | [Proof](combination_price.go) On a nonempty set of sites, the multiple of a tensor by any scalar, with the tensor's labels, is a restriction of the tensor. |
| `FiniteSumPriceBound` | On a nonempty set of sites, the coefficientwise sum of finitely many tensors X(i), i ∈ E, with the labels of V, each priced at most f(U) by a spectral point f, is a tensor priced at most (card(E) + 1)·f(U). |
| `NonzeroTensorPriceBounds` | [Proof](word_diagonal.go) Over a field, on a nonempty set of sites, a point of the normalized spectrum prices a nonzero tensor on the sites between one and the number of its words. |

### The spectrum's topology

| Member | Statement |
|---|---|
| `NormalizedSpectrumCompact` | [Proof](spectrum_compact.go) On a finite nonempty set of sites, the normalized tensor spectrum is compact in the topology of pointwise convergence. |
| `NormalizedSpectrumSpace` | On a finite nonempty set of sites, the normalized spectrum is a compact Hausdorff space on which evaluation at each tensor on the sites is continuous. |
| `ZeroPaddedSpectrum` | On a finite set of sites, padding a spectral point by zero off the tensors on the sites gives a point of the normalized spectrum. |
| `TensorPairSeparatesCompact` | [Proof](spectrum_separation.go) On a finite nonempty set of sites, a point of the normalized spectrum outside a compact set of it is separated from the set by two tensors positive on the whole normalized spectrum: the point is larger at the first, every point of the set at the second. |

### Scalar extension and pullback

| Member | Statement |
|---|---|
| `ScalarExtension` | [Proof](scalar_extension.go) Every spectral point of a field on a finite set of at least two sites extends along a field embedding into an algebraically closed field, keeping the price of every tensor whose coefficients are carried across. |
| `ScalarPullbackSpectrum` | [Proof](scalar_lift.go) A spectral point of the target ring read through the coefficient lift is a spectral point of the source ring. |
| `ScalarPullbackContinuous` | On a finite nonempty set of sites, the normalized pullback along a ring homomorphism maps the normalized spectrum of the target ring continuously into that of the source ring. |

### Matrices and descent

| Member | Statement |
|---|---|
| `RestrictionMatrices` | [Proof](restriction_matrices.go) Over a commutative ring, a restriction is witnessed by simultaneous matrices, one at each site, with entries in the ring. |
| `SiteMapCoefficient` | [Proof](standard_diagonal_order.go) The coefficient of a one-site map of a tensor at a word applies the matrix row at the word's label there to the tensor's coefficients at the words that put each label of the site in its place, and each of those words is a word of the tensor. |
| `FiniteRestrictionDescent` | [Proof](restriction_descent.go) A restriction over an algebraically closed field between tensors defined over a subfield already holds over a finite extension of the subfield. |
| `ScalarRestrictionDegreeBound` | [Proof](scalar_extension_degree.go) When matrices with entries in a finite extension E of K carry a tensor U over K to a tensor T over K, a spectral point over K takes at T at most the degree of E over K, raised to the number of sites, times its value at U. |

### Cut ranks and diagonals

| Member | Statement |
|---|---|
| `RankTwoAcrossCut` | [Proof](rank_two_across_cut.go) Over a field, a tensor that does not factor through a single index across a cut with sites on both sides has as a restriction the binary diagonal on a site of each side. |
| `CutMinorRestrictsDiagonal` | Over a field, a tensor with a nonzero two-by-two minor across a cut with sites on both sides has as a restriction the binary diagonal on a site of each side. |
| `CutFactorizationSingleton` | A tensor factors across a cut through a single index exactly when its coefficient at each word is one product, of a function of the word on the cut and a function of the word off it. |
| `VanishingCutMinorsFactor` | Over a field, a tensor all of whose two-by-two minors across a set of sites vanish factors across it through one index, as a function of the word on the set times a function of the word off it. |
| `PairMinorRestrictsDiagonal` | [Proof](pair_minor_diagonal.go) Over a field, a two-site tensor with a nonsingular two-by-two minor has the binary diagonal as a restriction. |
| `UnitRestrictsFromNonzero` | Over a field, on a nonempty set of sites, the unit tensor is a restriction of every nonzero tensor. |
| `StandardDiagonalOrder` | [Proof](standard_diagonal_order.go) Over a field, on a finite set of at least two sites, the diagonal on m labels is a restriction of the diagonal on n labels exactly when m ≤ n. |
| `DiagonalFactorsAcrossCut` | Across any cut of a nonempty set of sites, the diagonal on a finite label set K factors through K: its coefficient is a sum over K of products of a function of the word on the cut and a function of the word off it. |
| `RestrictionPreservesCutFactorization` | Across a cut of the sites, a restriction of a tensor that factors through a finite K factors through K. |
| `CutFactorizationBoundsDiagonal` | Over a field, if the diagonal on a finite label set L factors through a finite K across a cut with sites on both sides, then card(L) ≤ card(K). |
| `BinaryDiagonalFromCrossingPairs` | [Proof](binary_diagonal.go) On a finite set of at least two sites, if every cut is crossed by a pair of sites, one on each side, whose binary diagonal is a restriction of U, then the binary diagonal on all the sites is a restriction of a positive power of U. |
| `OverlappingDiagonalsJoin` | The diagonal on the union of two overlapping sets of sites is a restriction of the product of the diagonals on the two sets with the same labels. |

### General algebra and growth lemmas

| Member | Statement |
|---|---|
| `IndicatorProduct` | [Proof](algebra_laws.go) In a commutative ring, the product of the indicators of two conditions is the indicator of their conjunction. |
| `IndicatorSumAtMostOne` | In a commutative ring, the sum of the indicator of a condition over a finite set on which it holds at most once is the indicator that it holds somewhere there. |
| `InjectiveFreeModuleMapBound` | Over a field, an injective linear map from the free module on a finite set X to the free module on a finite set Y gives card(X) ≤ card(Y). |
| `IdentityMatrixFactorBound` | Over a field, if an X × Y matrix times a Y × X matrix is the identity on X, for finite sets X and Y, then card(X) ≤ card(Y). |
| `ExtensibleFamilyContainsWhole` | [Proof](binary_diagonal.go) A nonempty family of subsets of a finite set J in which every member other than J lies strictly inside another member contains J. |
| `ForallInQuotientOnTriple` | [Proof](general_laws.go) A property holds of every three classes of a quotient exactly when it holds of the classes of every three points. |
| `ReflexiveTransitiveClosureReflects` | A property passing back along each step of a relation passes back along its reflexive-transitive closure. |
| `PolynomialVanishingOffPointIsZero` | [Proof](polynomial_vanishing.go) A polynomial over an infinite integral domain that vanishes at every point but one is zero. |
