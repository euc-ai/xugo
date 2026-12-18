# local_field_extension — the completion at a prime above, over the completion below

The completion of an extension E of a number field F at a prime W above a prime P, over the completion of F at P. It opens with the lift: the completion at P maps into the completion at W by a ring homomorphism extending F → E and multiplying orders by the ramification index e, built as limits of sequences of F, and the chosen lift is one. The residue degree comes next: the residue field at P is finite with N(P) elements, the residue field at W has degree f over it, and f integers of E lift a basis of the one over the other. The lifted residue representatives times the powers of a uniformizer then form a basis, every element of the completion at W being a unique series in them with coefficients in the completion at P, so the completion at W has degree e·f over the lift, and its valuation is the only one extending e times the order at P.

The local norm of an integral element is integral because its multiplication matrix in the digit basis has integral entries. Applying this also to the inverse of a unit shows that the norm of a unit has order zero. For a nonzero x, compare xᵉ with the lift of a base element whose order is the order of x. Their quotient is a unit, and the norm of the lifted scalar is its (e·f)-th power. Taking orders and cancelling e gives ord(N(x)) = f·ord(x).

The residue-digit basis of each upper completion is made from images of global elements, so the images of any global basis span that completion (`GlobalBasisSpansCompletion`), and a global element's coordinates serve in every completion above P (`GlobalElementCoordinates`). Distinct upper primes are told apart: a global integer in just one of them gives different local norm orders, so no compatible identification of the two completions exists (`CompatibleCompletionsSamePrime`). Tuples over finitely many fields that are closed under the ring operations, project onto each field and separate every two indices realize every tuple (`SeparatingTuplesRealizeAll`), which gives simultaneous coordinates over the lower completion (`SimultaneousCompletionCoordinates`). The relative degree sum then shows that the padded images of a global basis form a basis of the product of the completions (`CompletionProductBasis`). [Coordinates](completion_coordinates.go), [Products](completion_product.go)

In this basis multiplication by a global element acts coordinatewise (`CompletionProductMultiplication`). Its trace is the image of the global trace and its determinant the image of the global norm (`GlobalTraceInProduct`, `GlobalNormInProduct`). A coordinatewise map has the sum of its factors' traces as trace; its determinant is read off the reciprocal polynomial of one minus the map, whose recurrence is that of the traces of its powers (`ReciprocalPolynomialOfShift`), and the recurrences add across the factors (`RecurrenceFiniteProduct`), so in characteristic zero the determinant is the product of the factors' determinants (`DeterminantIndexedMap`). On each factor these are the local trace and norm (`AdicTraceModuleTrace`, `AdicNormModuleDeterminant`), and `LocalGlobalDecomposition` assembles the three statements. [The decomposition](local_global_decomposition.go), [Trace and norm in the product](global_trace_norm.go), [Coordinatewise maps](indexed_maps.go)

A global automorphism stabilizing W preserves its valuation (`StabilizerPreservesOrder`). Paired limits of an approximating sequence from the global field and its images give an automorphism of the completion at W, and the extension fixes the lifted base (`AdicStabilizerExtension`). An element of the local Galois group is linear over the lifted base, and the images of a global basis span the completion, so two that agree on E are equal (`AdicExtensionUnique`). The stabilizer has order e·f, the local degree, and the local automorphism group has at most that many elements. `DecompositionAction` identifies the two groups; inertia and Frobenius are compared through one congruence comparison in the valuation ring, read at the exponents 1 and N(P). [Extension](decomposition_extension.go), [Decomposition group](decomposition_action.go)

## Definitions

| Member | Statement |
|---|---|
| `AdicLiftDef` | `adic_lift`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (complex → complex) |
| `AdicTraceDef` | `adic_trace`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicNormDef` | `adic_norm`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → complex → complex |
| `AdicBaseDef` | `adic_base`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → set(complex) |
| `AdicGroupDef` | `adic_group`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → group_ops(permutation(complex)) |
| `AdicResidueBasisDef` | `adic_residue_basis`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (num → complex) → bool — u₀, …, u_{f−1} lie in 𝒪_W and lift a basis of the residue field at W over the one at P |
| `AdicDigitSeriesDef` | `adic_digit_series`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → (num → complex) → complex → (num → num → complex) → complex — Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ |

## Members

| Member | Statement |
|---|---|
| `RelativeRamificationPositive` | The relative ramification index of a prime W above P is positive. |
| `AdicMapIdeal` | An element of K maps into the n-th ideal of the completion exactly when it is zero or of order at least n. |
| `AdicMapOrder` | A nonzero element of K has a nonzero image in the completion, of its own order. |
| `AdicLiftBall` | An element of F whose image at P lies in the n-th ideal has its image at W in the n-th ideal. |
| `AdicLiftBallDifference` | Images at P differing by an element of the n-th ideal have images at W that do too. |
| `AdicLiftLimit` | Every point of the completion at P is a limit of a sequence of F whose images converge at W. |
| `AdicLiftLimitUnique` | Sequences of F with one limit at P have images with one limit at W. |
| `AdicLiftExists` | The completion at P maps to the completion at W by a ring homomorphism extending F → E and multiplying orders by e(W/P). |
| `AdicLiftChosen` | The chosen lift is such a homomorphism. |
| `PrimeNormPower` | A nonzero prime lies above a rational prime p, and its norm is p^f(P) with f(P) > 0. |
| `AdicResidueField` | The valuation ring of the completion is a commutative ring, its first ideal is maximal, and the residue field is finite with N(P) elements. |
| `AdicLiftIdeal` | The lift sends x into the n-th ideal at W exactly when x = 0 or n ≤ e·ord(x). |
| `AdicLiftIntegers` | The lift carries 𝒪_P into 𝒪_W and reads 𝔪_P off 𝔪_W. |
| `AdicResidueDegree` | The residue field at W is finite of degree f(W/P) over the image of the residue field at P. |
| `AdicResidueBasis` | f(W/P) integers of E whose images form a basis of the residue field at W over that at P, read in 𝒪_W. |
| `AdicResidueOrder` | A combination of the residue-basis lifts lies in the n-th ideal exactly when every lifted coefficient does. |
| `AdicResidueLeastOrder` | A residue combination with a nonzero lifted coefficient is nonzero, of order e times the least order of its coefficients. |
| `AdicDigitOrder` | A series Σⱼ(Σᵢλ(c(i,j))uᵢ)πʲ lies in the n-th ideal at W exactly when e·ord(c(i,j)) + j ≥ n for every nonzero coefficient. |
| `AdicSeriesLinear` | Series are linear in their coefficients, a single digit gives its term, and series lie in the completion at W. |
| `AdicSeriesDifference` | The series of c₁ − c₂ is the difference of the series. |
| `AdicFiniteApproximation` | Every element of 𝒪_W is, to any precision, a series with coefficients in 𝒪_P. |
| `AdicIntegralSpan` | Every element of 𝒪_W is a series with coefficients in 𝒪_P. |
| `AdicSeriesUnique` | Two series agree only when their coefficients do. |
| `AdicSeriesSpan` | Every element of the completion at W is a series with coefficients in the completion at P. |
| `AdicSeriesPairs` | A series is the sum over digit–residue pairs of lifted coefficients times uᵢπʲ. |
| `AdicSeriesBasis` | The products uᵢπʲ are distinct and form a basis of the completion at W over the lift of the completion at P. |
| `AdicExtensionDegree` | The completion at W has degree e·f over the lift of the completion at P. |
| `AdicValuationNonnegative` | A valuation of the completion at W extending e·ord is nonnegative on 𝒪_W. |
| `AdicValuationUnique` | A valuation of the completion at W extending e·ord is the order at W. |
| `CompletionDegree` | For w above v, the completion embedding gives degree ef and multiplies orders by e. The absolute value extends uniquely to the specified completed extension. |
| `LocalGlobalDecomposition` | Every tuple in the completions above v has simultaneous coefficients in Fᵥ in any global basis. The global norm becomes the product of the local norms, and the global trace becomes the sum of the local traces. |
| `AdicReductionDifference` | Two global integers are congruent modulo W exactly when their images in the completion are congruent modulo its maximal ideal. |
| `AdicHomomorphismPreservesIdeals` | A ring endomorphism of the completion at W that fixes the image of the completion at P keeps every element in exactly the adic ideals it was in. |
| `AdicGroupRingAutomorphism` | An element of the local Galois group at W acts on the completion at W by a ring automorphism fixing the lift of every point of the completion at P. |
| `AdicInertiaComparison` | A stabilizing global automorphism lies in inertia exactly when its compatible local automorphism acts trivially on the residue field. |
| `AdicFrobeniusComparison` | A stabilizing global automorphism satisfies the Frobenius congruence exactly when its compatible local automorphism raises residues to the norm of P. |
| `StabilizerPreservesOrder` | An automorphism of E over F that maps W onto itself keeps the order at W of every nonzero element of E. |
| `AdicStabilizerExtension` | Every stabilizing global automorphism extends to an automorphism of the completion fixing the lifted base. |
| `AdicExtensionUnique` | Two elements of the local Galois group at W that agree on the image of E are equal. |
| `DecompositionAction` | The decomposition group of a finite Galois extension identifies with the local Galois group, compatibly with the embedding of E, and carries inertia and Frobenius to their actions on the residue field. |
| `AdicNormHomomorphism` | The local norm is multiplicative and sends nonzero elements to nonzero elements. |
| `LocalNormOrder` | [Proof](norm_order.go) The local norm of x ≠ 0 has order f(W/P) times the order of x, each order normalized so that a uniformizer has order one. It sends units to units. |
| `InFieldUnits` | The units of a field are its nonzero elements. |
| `InAdicIdeal` | An element lies in the n-th ideal of the completion exactly when it lies in the completion and is zero or of order at least n. |

### Coordinates in the completions ([completion_coordinates.go](completion_coordinates.go), [prime_separation.go](prime_separation.go))

| Member | Statement |
|---|---|
| `GlobalUniformizer` | Some element of a number field maps to a uniformizer of its completion at a prime. |
| `CompletionMapCombination` | The completion map at W carries a combination Σ c(i)·b(i), c(i) in F, to Σ lift(c(i))·b(i). |
| `GlobalElementCoordinates` | The coordinates of a global element in a basis of E over F, mapped to the completion at P, serve in every completion above P. |
| `GlobalBasisSpansCompletion` | The images of a basis of E over F span each completion above P over the lifted completion at P. |
| `CompletionCoordinates` | Every element of a completion above P has coordinates in the completion at P with respect to a basis of E over F. |
| `SimultaneousCompletionCoordinates` | Every tuple over the completions above P has one family of coordinates in the completion at P, in a basis of E over F. |
| `CompatibleCompletionsSamePrime` | Two primes above P whose completions are identified compatibly with the lifts and with the embeddings of E are equal. |

### The product of the completions ([completion_product.go](completion_product.go), [global_trace_norm.go](global_trace_norm.go))

| Member | Statement |
|---|---|
| `CompletionFactorDim` | The completion at W has dimension e·f over the completion at P. |
| `CompletionProductDim` | The product of the completions above P has dimension [E:F] over the completion at P. |
| `CompletionProductBasis` | The images of a basis of E over F, padded by zero off the primes above P, form a basis of that product. |
| `GlobalExtensionBasis` | Number fields F ⊆ E are fields, F a subfield of E, and E has a basis of [E:F] elements over F. |
| `AdicTraceModuleTrace` | The local trace of z is the trace of multiplication by z on the completion at W over the completion at P. |
| `AdicNormModuleDeterminant` | The local norm is the determinant of multiplication over the completion at P. |
| `PaddedMultiplication` | Multiplying the padded image of y by the images of x gives the padded image of x·y. |
| `PaddedCoordinates` | Coordinates in the padded basis are the images of the global coordinates. |
| `CompletionProductMultiplication` | Multiplication by the images of x is a linear endomorphism of the completion product, factor by factor. |
| `GlobalTraceInProduct` | The image of the global trace is the trace of multiplication by x on the completion product. |
| `GlobalNormInProduct` | The image of the global norm is the determinant of multiplication by x on the completion product. |

### Fields and products of rings ([field_isomorphisms.go](field_isomorphisms.go), [product_modules.go](product_modules.go))

| Member | Statement |
|---|---|
| `RelationGraphIsomorphism` | A relation between two fields that holds (1, 1), is closed under the field operations, projects onto both fields and relates zero only to zero is the graph of a field isomorphism. |
| `RelativeNormTraceIsomorphism` | An isomorphism of the upper fields compatible with the two embeddings of the base field preserves relative norm and trace. |
| `BilinearSpanClosure` | A symmetric map, linear in its second argument, that keeps products of generators in their span keeps products of elements of the span there. |
| `ProductMultiplicationLinear` | A product of rings, each an R-module through a ring map, is an R-module on which multiplication is linear and commutative. |
| `IndexedProductSpanCoordinates` | An element of such a product lies in the span of finitely many vectors exactly when one family of coefficients gives it in every coordinate. |
| `RealizeProductCoordinates` | Any coefficients give an element of that span with the corresponding coordinates. |
| `SeparatingTuplesRealizeAll` | Tuples over finitely many fields, closed under sums and products, onto each field and separating every two indices, realize every tuple. |
| `ProductExpansionCoordinates` | In an indexed basis of a product of rings, an expansion at every coordinate gives the coordinates. |

### Linear algebra over the completions ([dimensions.go](dimensions.go), [module_traces.go](module_traces.go), [module_matrices.go](module_matrices.go), [indexed_maps.go](indexed_maps.go), [reciprocal_polynomials.go](reciprocal_polynomials.go))

| Member | Statement |
|---|---|
| `SpanningFullIndexedBasis` | Over a field, dim M vectors spanning M form an indexed basis. |
| `ScalarRestrictionBasis` | Restricting scalars along a one-to-one ring map, a set is a basis over the source exactly when it is one over the image. |
| `ScalarRestrictionFiniteDimensional` | A module finite-dimensional over the image of a one-to-one ring map is finite-dimensional over its source. |
| `IndexedProductInsertIsomorphism` | For a outside J, the product over insert(a, J) is M(a) times the product over J. |
| `DimIndexedProduct` | A product of finitely many finite-dimensional modules has the sum of their dimensions. |
| `LinearImageCoordinates` | The coordinates of h(v) are those of v against the matrix of h. |
| `TraceCyclic` | g ∘ f and f ∘ g have the same trace. |
| `TraceSum` | The trace of a finite sum of endomorphisms is the sum of their traces. |
| `TraceIndexedMap` | The trace of a coordinatewise map on a finite product is the sum of the traces of its coordinates. |
| `ScalarRestrictionCoordinates` | Restricting scalars along f, the coordinates over the image of f are f of those over the source. |
| `ScalarRestrictionTrace` | Restricting scalars along f, f carries the trace over the source to the trace over the image. |
| `IndexedBasisTrace` | The trace of an endomorphism is the sum of its diagonal coordinates in an indexed basis. |
| `BasisMatrixCompose` | The matrix of f ∘ g is the product of the matrices of f and g. |
| `BasisMatrixPower` | The k-th power of f is linear, and its matrix is the k-th power of the matrix of f. |
| `PowerTraceMatrix` | The trace of fᵏ is the trace of the k-th power of its matrix. |
| `BasisMatrixDifference` | The matrix of f − g is the difference of the matrices. |
| `PowerTraceInCarrier` | On a finite-dimensional module, fᵏ is linear with a scalar trace. |
| `BasisMatrixScalarRestriction` | Over the image of a ring map f, the basis matrix is the matrix over R read through f. |
| `IndexedMapPower` | A power of a coordinatewise map is the coordinatewise map of the powers. |
| `IndexedMapPowerTrace` | The trace of a power of a coordinatewise map is the sum of the traces of the coordinate powers. |
| `DeterminantIndexedMap` | In characteristic zero, the determinant of a coordinatewise map is the product of the coordinate determinants. |
| `RecurrenceFiniteProduct` | A finite product of polynomials with recurrences satisfies the recurrence of the summed counts. |
| `ReciprocalPolynomialOfShift` | The reciprocal polynomial of 1 − f satisfies the trace-of-powers recurrence, and its value at 1 is det f. |
