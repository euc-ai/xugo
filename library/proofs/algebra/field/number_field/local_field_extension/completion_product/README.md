# completion_product — the completions above a prime, their product, and the local norm

The completions of an extension E of F at the primes above P, side by side. The local norm of an integral element is integral, its multiplication matrix in the digit basis having integral entries, and applying this also to the inverse of a unit shows that the norm of a unit has order zero. For a nonzero x, the quotient of xᵉ by the lift of a base element of the same order is a unit, the norm of the lifted scalar is its (e·f)-th power, and taking orders gives ord(N(x)) = f·ord(x) (`LocalNormOrder`). The images of a global basis span each completion above P (`GlobalBasisSpansCompletion`), two primes above P have no compatible identification of their completions (`CompatibleCompletionsSamePrime`), and the images of a global basis, padded by zero, form a basis of the product of the completions over the completion at P (`CompletionProductBasis`). In this basis multiplication by a global element acts factor by factor (`CompletionProductMultiplication`), with the image of the global trace as its trace and the image of the global norm as its determinant (`GlobalTraceInProduct`, `GlobalNormInProduct`); on each factor these are the local trace and norm (`AdicTraceModuleTrace`, `AdicNormModuleDeterminant`), and `LocalGlobalDecomposition` assembles the three statements. It reads the lift, the digit basis and the local degree from local_field_extension, coordinatewise maps on finite products of modules from indexed_product_map, and isomorphisms of fields from separable_trace_norm.

## Members

| Member | Statement |
|---|---|
| `InFieldUnits` | [Proof](norm_order.go) The units of a field are its nonzero elements. |
| `InAdicIdeal` | An element lies in the n-th ideal of the completion exactly when it lies in the completion and is zero or of order at least n. |
| `AdicNormHomomorphism` | The local norm is multiplicative and sends nonzero elements to nonzero elements. |
| `LocalNormOrder` | The local norm of x ≠ 0 has order f(W/P) times the order of x, each order normalized so that a uniformizer has order one. It sends units to units. |
| `CompatibleCompletionsSamePrime` | [Proof](prime_separation.go) Two primes above P whose completions are identified compatibly with the lifts and with the embeddings of E are equal. |
| `GlobalUniformizer` | [Proof](completion_coordinates.go) Some element of a number field maps to a uniformizer of its completion at a prime. |
| `CompletionMapCombination` | The completion map at W carries a combination Σ c(i)·b(i), c(i) in F, to Σ lift(c(i))·b(i). |
| `GlobalElementCoordinates` | The coordinates of a global element in a basis of E over F, mapped to the completion at P, serve in every completion above P. |
| `GlobalBasisSpansCompletion` | The images of a basis of E over F span each completion above P over the lifted completion at P. |
| `CompletionCoordinates` | Every element of a completion above P has coordinates in the completion at P with respect to a basis of E over F. |
| `SimultaneousCompletionCoordinates` | Every tuple over the completions above P has one family of coordinates in the completion at P, in a basis of E over F. |
| `CompletionFactorDim` | [Proof](completion_product.go) The completion at W has dimension e·f over the completion at P. |
| `CompletionProductDim` | The product of the completions above P has dimension [E:F] over the completion at P. |
| `CompletionProductBasis` | The images of a basis of E over F, padded by zero off the primes above P, form a basis of that product. |
| `GlobalExtensionBasis` | Number fields F ⊆ E are fields, F a subfield of E, and E has a basis of [E:F] elements over F. |
| `AdicTraceModuleTrace` | The local trace of z is the trace of multiplication by z on the completion at W over the completion at P. |
| `AdicNormModuleDeterminant` | The local norm is the determinant of multiplication over the completion at P. |
| `PaddedMultiplication` | [Proof](global_trace_norm.go) Multiplying the padded image of y by the images of x gives the padded image of x·y. |
| `PaddedCoordinates` | Coordinates in the padded basis are the images of the global coordinates. |
| `CompletionProductMultiplication` | Multiplication by the images of x is a linear endomorphism of the completion product, factor by factor. |
| `GlobalTraceInProduct` | The image of the global trace is the trace of multiplication by x on the completion product. |
| `GlobalNormInProduct` | The image of the global norm is the determinant of multiplication by x on the completion product. |
| `LocalGlobalDecomposition` | [Proof](local_global_decomposition.go) Every tuple in the completions above v has simultaneous coefficients in Fᵥ in any global basis. The global norm becomes the product of the local norms, and the global trace becomes the sum of the local traces. |
