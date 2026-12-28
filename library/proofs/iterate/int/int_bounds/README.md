# int_bounds — bounds on finite integer sums and products

The chapter bounds finite sums and products of integers by the number and the size of their terms, and lists the assignments they range over: sums and products are bounded term by term and dyadically, kernels whose rows have bounded absolute sums are composed and applied, packets and fibre sums are folded, sums are reindexed along maps one-to-one on their support, and the bounded assignments and packed triples are listed by codes. It reads the integer sums and products of `int_sum` and `int_product`, the folds of `iterate/monoidal`, and the assignments of `sets/indexed_functions`.

## Assignments and codes ([assignments.go](assignments.go))

| Member | Statement |
|---|---|
| `IndexedFunctionsDisjointUnion` | Assignments on a disjoint union are the gluings of assignments on the parts. |
| `AssignmentSumFactors` | A sum over assignments on S ∪ T of f(y\|S)·g(y\|T) is the product of the two sums. |
| `AssignmentSumInsert` | A sum over assignments on insert(a, K) sums, over the values at a, the sums over assignments on K. |
| `AssignmentSumAtPivot` | A sum over assignments around a pivot whose terms factor is the sum over the pivot's values of the factored sums. |
| `BoundedAssignmentsCode` | The assignments with values below 2^u(j) are listed without repetition by the numbers below 2^Σu. |
| `PackedTripleCode` | The triples below 2^a, 2^b, 2^c are listed without repetition by the numbers below 2^(a+b+c). |
| `PackedTripleCodec` | The codes below 2^(T + M + M) and the triples below 2^T, 2^M, 2^M have a decoding and an encoding inverse to each other. |
| `IndexedFunctionsRow` | An assignment on D×D restricts, at a row, to an assignment on D. |
| `IndexedFunctionsFromRows` | Assignments on D, one per row, assemble into an assignment on D×D. |
| `IndexedFunctionsMono` | Widening each carrier widens the assignments with values in the carriers. |
| `EqNormalizeOnIff` | A function taking the value c off S agrees with f on S exactly when it is f normalized to c off S. |
| `OpenIntervalPivot` | A pivot splits an open interval into itself and two finite disjoint open intervals. |
| `IntervalLengthInduction` | Induction on the length r − l of a pair of numbers. |

## Integer sums, products and kernels ([integer_bounds.go](integer_bounds.go), [integer_products.go](integer_products.go), [fibre_sums.go](fibre_sums.go))

| Member | Statement |
|---|---|
| `IntSumAbsBound` | A finite integer sum is at most the number of terms times a common bound on their absolute values. |
| `IntSumAbsDominated` | A finite integer sum is at most, in absolute value, the sum of bounds on its terms' absolute values. |
| `IntSumWeightedBound` | A weighted sum of integers bounded by B is at most the total absolute weight times B. |
| `IntSumCompositionBound` | Composing a row of absolute weight ≤ M with a kernel whose rows have absolute weight ≤ K gives a row of weight ≤ M·K. |
| `IntSumRowColumnExchange` | Pairing a row with a kernel applied to a column is pairing the composite row with the column. |
| `IntSumNestingReversed` | Three nested weighted integer sums can be taken in the reverse order. |
| `IntSumCrossProduct` | A sum over a product set of a function of the first coordinate times a function of the second is the product of the two sums. |
| `IntSumDyadicBound` | 2^m integers at most 2^h in absolute value have a sum, and a sum of absolute values, at most 2^(m + h). |
| `IntProductAbsBound` | A finite integer product of factors bounded by a nonnegative B is at most B to the number of factors. |
| `IntProductPivotSplit` | The product over a pivot added to two disjoint finite sets is its factor times the two products. |
| `IntProductDyadicBound` | Integers at most 2^a and 2^b in absolute value have a product at most 2^(a + b). |
| `IntTripleProductBound` | Integers at most 2^a, 2^b and 2^c in absolute value have a product at most 2^(a + b + c). |
| `IntProductZero` | A finite integer product with a zero factor is zero. |
| `IntProductMasked` | A finite product of factors masked by P is the product of the factors, masked by whether every point passes P. |
| `IntProductJointMask` | A product of factors masked by P times a product of indicators of Q is the product of the factors, masked by P holding on all of I and Q on all of J. |
| `BoundedAssignmentsSize` | The assignments below 2^u(i) on a finite set number two to the total width. |
| `RowKernelProductBound` | Two kernels on the labels below 2^h, with rows of absolute sum at most 2^A and 2^B, compose to rows of absolute sum at most 2^(A + B). |
| `RowKernelProductApply` | Applying the composite of two kernels to a column is applying the second and then the first. |
| `RowKernelApply` | A kernel with rows of absolute sum at most 2^A, applied to a column bounded by 2^B, gives entries bounded by 2^(A + B). |
| `RowKernelIdentityBound` | The identity kernel on the labels below 2^h has rows of absolute sum one. |
| `RowKernelIdentityApply` | The identity kernel applied to a column at a label z reads the column at z. |
| `PacketKernelFold` | 2^m bounded packets with labels below 2^h form a kernel with entries at most 2^(m + A), which folds U and V to the sum over the packets. |
| `InjectivePacketRowFold` | Bounded packets placed one-to-one at their labels form a row of total weight at most 2^(m + A + D), which folds U to the sum over the packets. |
| `IntervalRecurrenceBound` | Values on intervals that obey a binary recurrence with bounded coefficients over 2^M choices are at most 2^((A + M)(b − a − 1)). |
| `IntSumFibreFold` | Summing over N the fibre sums of U along p, each weighted by V, is summing U weighted by V after p. |
| `IntSumFibreFoldPair` | Folding U and V against the double fibre sums of C along p and q gives the sum of C weighted by U after p and V after q. |
| `IntSumInjectiveFibresAbs` | Along a map one-to-one on S, the absolute values of the fibre sums of U add up to the sum of the absolute values of U. |
| `IntSumReindex` | An integer sum reindexed along a map one-to-one on S with image T is unchanged. |
| `IntSumSupportReindex` | A double integer sum over X × Y that vanishes off S is the sum of g over T, when f carries S one-to-one onto T and the summand is g after f on S. |

## Double sums over pairs ([pair_sums.go](pair_sums.go))

| Member | Statement |
|---|---|
| `PairSums` | A double sum or product over an index i of a finite J and a point x of a finite P(i) is the sum or product over the pairs (i, x), which are finitely many. |

## Products of sums over indexed functions ([indexed_products.go](indexed_products.go))

| Member | Statement |
|---|---|
| `IntIndexedProductsSum` | The products of integer weights q(k, y(k)) over a finite index set K, summed over every assignment y of a value in the finite set X(k) to each index k, give the product over K of the sums of q(k, x) over X(k). |
| `JointLabels` | For finite J, P(i) and Λ(i), the tuples choosing a labelling of Λ(i) at every index are finitely many, at most 2 to the sum of the g(i) when Λ(i) has at most 2^g(i) labellings, and the product over i of the sums over the labellings of Λ(i) of a product over P(i) is the sum over the tuples of labellings of the products over the pairs (i, x). |
