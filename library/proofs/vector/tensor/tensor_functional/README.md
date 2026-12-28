# tensor_functional — tensor functionals of a valued field: geometric and local prices, integral elements and scaling, soft bounds, motion, and the functional at placed tensors on numbered legs

A tensor functional of a field with a real valuation assigns a real number to each nonzero tensor placed at sites of the plane: it adds on tensor products, is the negative of the valuation on scalars, does not increase under linear maps at single sites whose entries are integral, and at a direct sum on a set of sites is the soft maximum at the mean width of the set. `tensor_functional(K, ν, p)` says so for the field K, the function ν that is the negative of the valuation, and the functional p; it is a structure whose named axioms are these clauses, the first of them `TensorFunctionalValuation`: ν is the logarithm of a non-archimedean absolute value on K (`ultrametric_log_abs`), so the facts about the integral elements need that alone. The geometric prices are tensor functionals (`GeomPriceFunctional`), and so are the local prices at the finite places of a number field (`LocalPriceFunctional`), and the chapter is stated for any tensor functional, so one cone value serves them all. `TensorFunctionalMotion` says the value at a fixed tensor is jointly convex in the sites of the legs and does not change when all legs are translated together. Read at a local price, that convexity is `LocalJointMotion`, and the card `ResidueSlope` passes from a local price to a price on the tensors over the residue field.

In [IntegralScaling](integral_scaling.go), grouping commutes with
scaling. The grouped multiple still has integral coefficients.
`ScaledTensorValue` uses this format to read the shift by ν(c).

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `TensorFunctional` | `tensor_functional`: field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → bool — a structure; axioms TensorFunctionalValuation, TensorFunctionalScalar, TensorFunctionalProduct, TensorFunctionalRestriction, TensorFunctionalDirectSum |
| `TensorFunctionalValuation` | Under a tensor functional, ν is the logarithm of a non-archimedean absolute value on the field. |
| `TensorFunctionalScalar` | At a nonzero scalar c a tensor functional is ν(c). |
| `TensorFunctionalProduct` | On nonzero tensors over the field on a finite nonempty set of sites of the plane a tensor functional adds on tensor products. |
| `TensorFunctionalRestriction` | On nonzero tensors over the field on a finite nonempty set of sites of the plane a tensor functional does not increase under an integral restriction. |
| `TensorFunctionalDirectSum` | On nonzero tensors over the field on a finite nonempty set S of sites of the plane a tensor functional at a direct sum on S is the soft maximum at the width of S. |

## Members

### Geometric prices ([geom_price.go](geom_price.go))

| Member | Statement |
|---|---|
| `GeomPriceFunctional` | A geometric price over a field is a tensor functional of the field with the trivial valuation. |

### Local prices ([local_price.go](local_price.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionAtPlace` | At a finite place of a number field and a positive scale t, an integral restriction for the valuation whose negative is t times the logarithm of the absolute value at the place is an integral restriction at the place. |
| `LocalPriceFunctional` | A local price at a finite place of a number field, at a positive scale t, is a tensor functional of the field: the negative of its valuation is t times the logarithm of the absolute value at the place. |
| `LocalJointMotion` | A local price at a finite place is jointly convex under motion: moving every leg of a nonzero tensor the same fraction of the way between two placements in the plane does not raise the price above the interpolation of the two prices. |

### Integral elements and their prices ([integral_prices.go](integral_prices.go))

| Member | Statement |
|---|---|
| `IntegralSiteOperations` | Over the integral elements of a tensor functional the unit, the product, the direct sum, the diagonals and the nonzero test are those over the field, and a tensor on J over the integral elements is one over the field. |
| `IntegralRestrictionSimultaneous` | A restriction over the integral elements of a tensor functional is an integral restriction. |
| `MutualRestrictionValue` | A tensor functional takes one value at two tensors on a nonempty set of sites of the plane that restrict each other over the integral elements, one of them nonzero. |
| `TensorFunctionalDiagonal` | A tensor functional prices the unit at zero and the two-label diagonal on a finite nonempty set S of the plane at the width of S times log 2. |
| `WidthDominatesPair` | Under a tensor functional, the width of a finite set of the plane is at least the distance of any two of its points. |
| `PlaneWidthNonneg` | Under a tensor functional, a finite nonempty set of the plane has nonnegative width. |
| `IntegralPriceSpectrum` | On a finite set of at least two sites, 2 to the power of a tensor functional over the diversity is a spectral point over the integral elements. |
| `IntegralSpectralPrices` | On its integral elements a tensor functional is a spectral price whose price distance is the distance of the plane times log 2. |
| `RelabeledValue` | A tensor functional takes one value at a nonzero tensor T on a finite nonempty set of sites of the plane and at a tensor U on the same sites that a map φ relabels T onto (`site_relabeling(φ, T, U)`: at each site φ sends the labels of T onto those of U, and U reads T's coefficients at the relabeled choices). |
| `RelabeledPlacedValue` | A tensor functional takes one value at a nonzero tensor on a finite nonempty set of the plane and at a tensor on numbered legs grouped at sites in that set that a map of labels relabels the first onto. |
| `SameCoefficientsValue` | A tensor functional takes one value at two tensors on the same nonempty set of sites of the plane with the same coefficients, the first nonzero and the second a tensor over the integral elements. |
| `DiagonalLettersValue` | A tensor functional prices the diagonal with q labels on a finite nonempty set S of the plane at the width of S times log q. |

### Integral scaling ([integral_scaling.go](integral_scaling.go))

| Member | Statement |
|---|---|
| `ScaledIntegralOn` | A tensor over the field on S, scaled by c, is a tensor over the integral elements when c times each of its nonzero coefficients is integral. |
| `ScaledTensorValue` | Scaling a nonzero tensor by a nonzero c into a tensor with integral coefficients shifts the functional by ν(c). |
| `IntegralScaling` | A nonzero tensor over the field has a nonzero scalar c making its coefficients integral, and scaling by c shifts the functional by ν(c) at every placement of the legs in the plane. |
| `CommonMultipleRestrictionBound` | For nonzero tensors V and W over K on a nonempty set of legs placed in the plane and a nonzero c making c·V and c·W integral, if the placed c·V is a restriction over the integral elements of the placed c·W, the functional at the placed V is at most that at the placed W. |

### Soft bounds ([soft_bound.go](soft_bound.go))

| Member | Statement |
|---|---|
| `IntegralTensorSoftBound` | At a nonzero tensor with integral coefficients on a nonempty set of sites of the plane, a tensor functional is at most the soft maximum, at the width of the set, of ν at its nonzero coefficients. |
| `FunctionalSoftBound` | At a nonzero tensor over the field on a nonempty set of sites of the plane, a tensor functional is at most M plus the width of the set times the log of the soft sum of exp((ν − M)/width) over the nonzero coefficients, for any M above ν there. |
| `IntegralPlacedSoftBound` | A nonzero tensor with integral coefficients, its legs placed in a finite nonempty set of sites of the plane, is priced by a tensor functional at most the width of the set times the log of the sum, over its nonzero coefficients, of exp of ν over the width. |
| `FunctionalSumBound` | At the sum of two nonzero tensors of one format on a set S of sites of the plane, the sum nonzero, a tensor functional is at most the larger of its two values plus the width of S times log 2. |

### Motion ([motion.go](motion.go))

| Member | Statement |
|---|---|
| `TensorFunctionalConvexity` | The value of a tensor functional at a fixed nonzero tensor is jointly convex in the sites of its legs: moving every leg the same fraction a of the way from x(i) to y(i) puts the value at most at the combination of the endpoint values with weights 1 − a and a. |
| `TranslationBounded` | Translating all legs of a fixed nonzero tensor by one vector of the plane keeps the value of a tensor functional bounded above, by one bound for every translation. |
| `TensorFunctionalMotion` | The value of a tensor functional at a fixed nonzero tensor is jointly convex in the sites of its legs, and does not change when all legs are translated by one vector. |

### An index read off its site, and a copied index ([index_read.go](index_read.go))

Here U is a nonzero tensor on numbered indices with the empty label alone at an index m, and V has U's labels off m. The indices are placed at points of the plane and the functional is read at the tensors grouped at those points.

| Member | Statement |
|---|---|
| `ReadIndexAtSiteBound` | Let V read U's coefficient, the label at m dropped, where the label at m is one read off the labels at the other indices placed at the site of m, and zero elsewhere. Then the functional at V is at most its value at U. |
| `CopiedIndexAtSiteBound` | Let V read U's coefficient, the label at m dropped, where the labels at m and at another index l agree, and zero where they do not, whatever labels V carries at m. Placed with m at the site of l, V is at most U under the functional. |
| `CopiedIndexForget` | Let the index m of V copy the index l of U (`index_copy`: V carries l's labels at m and reads U's coefficient, the label at m dropped, where the labels at m and l agree, and zero where they do not). Then V is nonzero, and at every placement of the indices in the plane the functional at U is at most its value at V. |
| `CopiedIndexAtSite` | With the index m of V copying the index l of U, and m placed at the site of l, the functional takes one value at the two placed tensors. |

### Values at placed tensors ([placed_values.go](placed_values.go))

| Member | Statement |
|---|---|
| `GroupedDiagonalValue` | A tensor functional prices the diagonal with q labels on a finite nonempty set of numbered legs, placed in the plane, at the width of the sites of the legs times log q. |
| `JuxtaposedPlacedValue` | At two nonzero tensors on numbered legs set side by side, each placed in the plane, a tensor functional takes the sum of its values at the two placed tensors. |
| `LegRelabeledValue` | A tensor functional takes one value at two numbered tensors with the same labels, placed alike in the plane, the one a nonzero tensor on a set of legs and the other with its coefficients in K, when a leg m carries the q letters and the first reads the second's coefficient with the letter at m moved by a map of the letters below q onto themselves that depends on the letter of another leg standing at the site of m. |
| `PermutedLegsValue` | A nonzero tensor on numbered legs and the tensor with its legs renumbered by a bijection, each leg keeping its labels and its site, have one value grouped at their sites. |

### Cards ([cards.go](cards.go))

| Member | Statement |
|---|---|
| `ResidueSlope` | A local price with the integral, scalar, product, origin, folding, motion and exact width-dependent direct-sum laws induces a residue-field price Jᵥ with Jᵥ(T̄) ≤ Pᵥ(T) for every integral lift of a nonzero reduction. — card |
