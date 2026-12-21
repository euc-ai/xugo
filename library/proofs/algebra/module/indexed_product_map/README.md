# indexed_product_map — coordinatewise maps on finite products of modules

Finite products of modules, the maps that act on them coordinate by coordinate, and scalars restricted along a ring map. A product of finitely many finite-dimensional modules has the sum of their dimensions (`DimIndexedProduct`), and restricting scalars along a one-to-one ring map keeps bases, coordinates and traces, read through the map (`ScalarRestrictionBasis`, `ScalarRestrictionTrace`). A coordinatewise map has the sum of its factors' traces as trace (`TraceIndexedMap`); its determinant is read off the reciprocal polynomial of one minus the map, whose recurrence is that of the traces of its powers (`ReciprocalPolynomialOfShift`), and the recurrences add across the factors (`RecurrenceFiniteProduct`), so in characteristic zero the determinant is the product of the factors' determinants (`DeterminantIndexedMap`). Tuples over finitely many fields that are closed under the ring operations, project onto each field and separate every two indices realize every tuple (`SeparatingTuplesRealizeAll`). It reads modules, their dimension, homomorphisms, traces and determinants from the module chapters (module_dimension, module_homomorphism, linear_determinant, characteristic_polynomial) and the formal series and polynomials of the polynomial chapters.

## Members

| Member | Statement |
|---|---|
| `SpanningFullIndexedBasis` | [Proof](dimensions.go) Over a field, dim M vectors spanning M form an indexed basis. |
| `ScalarRestrictionBasis` | Restricting scalars along a one-to-one ring map, a set is a basis over the source exactly when it is one over the image. |
| `ScalarRestrictionFiniteDimensional` | A module finite-dimensional over the image of a one-to-one ring map is finite-dimensional over its source. |
| `IndexedProductInsertIsomorphism` | For a outside J, the product over insert(a, J) is M(a) times the product over J. |
| `DimIndexedProduct` | A product of finitely many finite-dimensional modules has the sum of their dimensions. |
| `LinearImageCoordinates` | [Proof](module_traces.go) The coordinates of h(v) are those of v against the matrix of h. |
| `TraceCyclic` | g ∘ f and f ∘ g have the same trace. |
| `TraceSum` | The trace of a finite sum of endomorphisms is the sum of their traces. |
| `TraceIndexedMap` | The trace of a coordinatewise map on a finite product is the sum of the traces of its coordinates. |
| `ScalarRestrictionCoordinates` | Restricting scalars along f, the coordinates over the image of f are f of those over the source. |
| `ScalarRestrictionTrace` | Restricting scalars along f, f carries the trace over the source to the trace over the image. |
| `IndexedBasisTrace` | [Proof](module_matrices.go) The trace of an endomorphism is the sum of its diagonal coordinates in an indexed basis. |
| `BasisMatrixCompose` | The matrix of f ∘ g is the product of the matrices of f and g. |
| `BasisMatrixPower` | The k-th power of f is linear, and its matrix is the k-th power of the matrix of f. |
| `PowerTraceMatrix` | The trace of fᵏ is the trace of the k-th power of its matrix. |
| `BasisMatrixDifference` | The matrix of f − g is the difference of the matrices. |
| `PowerTraceInCarrier` | On a finite-dimensional module, fᵏ is linear with a scalar trace. |
| `BasisMatrixScalarRestriction` | Over the image of a ring map f, the basis matrix is the matrix over R read through f. |
| `IndexedMapPower` | [Proof](indexed_maps.go) A power of a coordinatewise map is the coordinatewise map of the powers. |
| `IndexedMapPowerTrace` | The trace of a power of a coordinatewise map is the sum of the traces of the coordinate powers. |
| `DeterminantIndexedMap` | In characteristic zero, the determinant of a coordinatewise map is the product of the coordinate determinants. |
| `RecurrenceFiniteProduct` | [Proof](reciprocal_polynomials.go) A finite product of polynomials with recurrences satisfies the recurrence of the summed counts. |
| `ReciprocalPolynomialOfShift` | The reciprocal polynomial of 1 − f satisfies the trace-of-powers recurrence, and its value at 1 is det f. |
| `BilinearSpanClosure` | [Proof](product_modules.go) A symmetric map, linear in its second argument, that keeps products of generators in their span keeps products of elements of the span there. |
| `ProductMultiplicationLinear` | A product of rings, each an R-module through a ring map, is an R-module on which multiplication is linear and commutative. |
| `IndexedProductSpanCoordinates` | An element of such a product lies in the span of finitely many vectors exactly when one family of coefficients gives it in every coordinate. |
| `RealizeProductCoordinates` | Any coefficients give an element of that span with the corresponding coordinates. |
| `SeparatingTuplesRealizeAll` | Tuples over finitely many fields, closed under sums and products, onto each field and separating every two indices, realize every tuple. |
| `ProductExpansionCoordinates` | In an indexed basis of a product of rings, an expansion at every coordinate gives the coordinates. |
