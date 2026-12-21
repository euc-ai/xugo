# euclidean_integral — integrals over ℝⁿ: fundamental domains, changes of variables and radial coordinates

The chapter integrates over ℝⁿ under the product Lebesgue measure of `measure/product_coordinates`, with the complex integral of `measure/complex_measure_integral`. Over a countable measurable partition the integrals of the pieces add up to the whole, so two fundamental domains for countably many translations carry the same integral of a periodic function, a periodic function is measurable once its cut to a Borel set meeting every orbit is, and a Borel set of finite measure whose translates cover ℝᵏ has positive measure. Coordinatewise affine maps, translations, coordinate permutations and affine forms are Borel measurable; an orthogonal affine change of variables preserves complex integrability and the integral, and so do signed coordinate permutations and the reflection x ↦ −x; the Gaussian exp(−π∣x∣²) is integrable. The matrix with first row m and identity rows below has determinant m(0) and splits ℝ^{k+1} into a radial and k transverse coordinates, so a product integrand integrates to the product of the two integrals over the total weight. The last group keeps complex measurability under composition with measurable maps, under cuts to events and across countable measurable covers. The determinants and matrices are those of `vector/determinant` and `vector/matrix`.

## Integrals over ℝⁿ ([euclidean_integrals.go](euclidean_integrals.go), [radial_coordinates.go](radial_coordinates.go), [complex_measurable.go](complex_measurable.go))

| Member | Statement |
|---|---|
| `CountablePartitionIntegral` | Over a countable measurable partition of where an integrable h is nonzero, the pieces' integrals sum to the integral of h. |
| `TranslatedFundamentalDomainIntegral` | Two fundamental domains of ℝⁿ for countably many translations carry the same integral of a periodic function. |
| `PeriodicMeasurableFromDomain` | A function on ℝⁿ periodic under countably many translations is measurable once its cut to a Borel set meeting every orbit is. |
| `AffinePreimageBorel` | The coordinatewise affine map x ↦ k·x + a pulls Borel sets of ℝⁿ back to Borel sets. |
| `PermutedAffineMeasurable` | Permuting the coordinates of ℝⁿ, scaling them and translating by a padded vector is a Borel measurable map of ℝⁿ. |
| `TranslatePreimagesBorel` | Translating ℝⁿ by a padded vector, either way, pulls Borel sets back to Borel sets. |
| `AffineFormMeasurable` | An affine form b + Σ m(j)·x(j) on ℝⁿ is Borel measurable, and the region where it is nonnegative is a Borel set. |
| `GaussianIntegrableEuclidean` | The Gaussian exp(−π∣x∣²) is integrable on ℝⁿ. |
| `OrthogonalChangeOfVariables` | An orthogonal affine change of variables of ℝⁿ preserves complex integrability and the integral. |
| `SignedPermutationOrthogonal` | The matrix with entry k at (p(j), j), for p one-to-one from the first n indices into themselves and k² = 1, is orthogonal. |
| `SignedPermutationChangeOfVariables` | A signed coordinate permutation followed by a translation preserves complex integrability and the integral on ℝⁿ. |
| `NegationChangeOfVariables` | The reflection x ↦ −x of ℝⁿ preserves complex integrability and the integral. |
| `CoveringTranslatesPositiveMeasure` | A Borel set of finite measure whose countably many translates cover ℝᵏ has positive measure. |
| `FirstRowMatrixDeterminant` | The matrix with first row m and identity rows below, and its transpose, have determinant m(0). |
| `FirstRowMatrixAction` | That matrix sends x to the weighted sum in coordinate 0 and keeps the other coordinates; its transpose spreads x(0) by the weights. |
| `RadialProductIntegral` | Integrating g at the radial coordinate times h at the transverse coordinates over ℝ^{k+1} gives ∫g·∫h over the total weight. |
| `ComplexMeasurableRealCompose` | A Borel measurable complex function of the line composed with a real measurable function is complex measurable. |
| `ComplexMeasurableAfterMap` | A complex measurable function after a measurable map is complex measurable. |
| `ComplexMeasurableExponentialOfReal` | A real measurable r is complex measurable, and so is exp(r·s) for every complex s. |
| `ComplexMeasurableOnEvent` | Cutting a complex measurable function down to a measurable set, zero off it, keeps it measurable. |
| `CountableCoverMeasurable` | A map agreeing with a measurable map on each set of a countable measurable cover is measurable. |
| `ComplexMeasurableCoverPullback` | A function equal on each set of a countable measurable cover to a complex measurable function read through a measurable map is complex measurable. |
