# tensor_scalar_extension — spectral points along an extension of scalars and through degenerations

The chapter proves that a spectral point of a field on a finite set of at least two sites extends along an embedding into an algebraically closed field, keeping the price of every tensor whose coefficients are carried across (`ScalarExtension`), and that a spectral point bounds the tensors in the Zariski closure of the restrictions of a tensor as it bounds those restrictions (`Degeneration`; along a polynomial curve, `PolynomialCurve`).

`ScalarExtension` pulls the normalized spectrum of the algebraically closed field back along the embedding. The pullback is continuous (`ScalarPullbackContinuous`), so its image is compact, and a point outside the image is separated from it by two tensors (`TensorPairSeparatesCompact`). Their lifts compare strictly over the big field, so large powers of one are restrictions of the same powers of the other (`spectral_comparison.SpectralComparison`). Over the image of the base field, where the transported point prices tensors as the base field does, that restriction descends to a finite extension (`FiniteRestrictionDescent`), whose degree costs a constant factor at every power (`ScalarRestrictionDegreeBound`); large powers outgrow the factor (`real_exp_log.PowersOutgrowConstant`), and the separation is contradicted.

`Degeneration` works with the n-th powers. Their coefficients are monomials of degree at most n in the coefficients of the tensor, the same monomials for every tensor with its labels (`PowerCoefficientsAreMonomials`). The closure puts the table of these monomials at T in the span of their tables at the restrictions of U, so the n-th power of T is a combination of at most (n + 1)ᵐ n-th powers of restrictions of U, m the number of words (`module_dimension.PairingInterpolation`). Each scaled term is a restriction of the n-th power of U (`ScalarMultipleRestricts`), and their sum costs at most one copy of it more than their number (`FiniteSumPriceBound`): f(T)ⁿ ≤ k·f(U)ⁿ with k polynomial in n, whence f(T) ≤ f(U) (`real_exp_log.PolynomialFactorsKeepOrder`).

It reads the restriction laws, words and tensor powers of `vector/tensor/tensor_spectrum/tensor_restriction`, the normalized spectrum, its topology of pointwise convergence and `SpectralComparison` of `vector/tensor/tensor_spectrum/spectral_comparison`, whose table it reads (it carries tensor_restriction's), the algebraic closure and the descent of polynomial systems of `algebra/field`, and the polynomial algebra of `algebra/ring/polynomial`. Its table names the weight of matrices from one word to another and the coefficient they carry (`«Weight»`, `«MatrixCoeff»`), the tables of counts of words (`«Counts»`), and the lift of a tensor along a map of scalars with the pullback of a price (`«Lift»`, `«Pull»`).

## Members

### Scalar extension and pullback

| Member | Statement |
|---|---|
| `ScalarExtension` | [Proof](scalar_extension.go) Every spectral point of a field on a finite set of at least two sites extends along a field embedding into an algebraically closed field, keeping the price of every tensor whose coefficients are carried across. |
| `ScalarPullbackSpectrum` | [Proof](scalar_lift.go) A spectral point of the target ring read through the coefficient lift is a spectral point of the source ring. |
| `ScalarPullbackContinuous` | On a finite nonempty set of sites, the normalized pullback along a ring homomorphism maps the normalized spectrum of the target ring continuously into that of the source ring. |
| `TensorPairSeparatesCompact` | [Proof](spectrum_separation.go) On a finite nonempty set of sites, a point of the normalized spectrum outside a compact set of it is separated from the set by two tensors positive on the whole normalized spectrum: the point is larger at the first, every point of the set at the second. |

### Matrices and descent

| Member | Statement |
|---|---|
| `RestrictionMatrices` | [Proof](restriction_matrices.go) Over a commutative ring, a restriction is witnessed by simultaneous matrices, one at each site, with entries in the ring. |
| `FiniteRestrictionDescent` | [Proof](restriction_descent.go) A restriction over an algebraically closed field between tensors defined over a subfield already holds over a finite extension of the subfield. |
| `ScalarRestrictionDegreeBound` | [Proof](scalar_extension_degree.go) When matrices with entries in a finite extension E of K carry a tensor U over K to a tensor T over K, a spectral point over K takes at T at most the degree of E over K, raised to the number of sites, times its value at U. |

### Degeneration

| Member | Statement |
|---|---|
| `Degeneration` | [Proof](degeneration.go) Over a field, on a nonempty set of sites, a tensor T in the Zariski closure of the restrictions of U with its labels (every polynomial in the coefficients that vanishes at those restrictions vanishes at T) has f(T) ≤ f(U) at every spectral point f. |
| `PolynomialCurve` | [Proof](polynomial_curve.go) Over an infinite field, a tensor that starts a polynomial curve whose value at every nonzero parameter restricts from U is priced at most as U by every spectral point. |
| `PowerLabelsAgree` | [Proof](power_coefficients.go) Two tensors with the same labels have n-th powers with the same labels. |
| `PowerCoefficientsAreMonomials` | Each coefficient of the n-th power of a tensor is a monomial in its coefficients, each word's coefficient raised to at most the n-th power, and the same monomial for every tensor with its labels. |
| `ScalarMultipleRestricts` | [Proof](combination_price.go) On a nonempty set of sites, the multiple of a tensor by any scalar, with the tensor's labels, is a restriction of the tensor. |
| `FiniteSumPriceBound` | On a nonempty set of sites, the coefficientwise sum of finitely many tensors X(i), i ∈ E, with the labels of V, each priced at most f(U) by a spectral point f, is a tensor priced at most (card(E) + 1)·f(U). |
