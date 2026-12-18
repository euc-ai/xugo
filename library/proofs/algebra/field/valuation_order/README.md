# valuation_order — integer orders: the ultrametric bounds, integers, powers and finite sums

The valuation laws range over pairs of nonzero elements; a product of two of them can be zero in a ring with zero divisors, and then the product law speaks of the order of zero. The finite-sum theorems hold over any commutative ring and keep zero apart from the elements of greater order, so the order of zero does not enter their conclusions. A power lives in a field, where a nonzero element has nonzero powers. Under a valuation positive at a prime p, the image of an integer m has the order of p times the multiplicity of p in m.

## Members

| Member | Statement |
|---|---|
| `ValuationOrderDef` | `valuation_order`: ring_ops(A) → (A → int) → bool |
| `UniqueExtremeOrderNonzero` | A unique term of least order determines the order and nonvanishing of a finite sum |
| `PowerOrder` | A nonzero element of a field has nonzero powers, each of order the exponent times its own |
| `InverseOrder` | Under a valuation on a field, one has order zero and an inverse has the opposite order. |
| `UniformizerKeepsOrder` | A ring map of valued fields that keeps elements of nonnegative order nonnegative and sends a uniformizer to an element of order one keeps the order of every nonzero element |
| `DistinctOrdersSumNonzero` | A finite sum with a nonzero term, whose nonzero terms have pairwise different orders, is nonzero |
| `OrderSumBound` | If x and y are each zero or of order at least t, so is x + y. |
| `OrderProductBound` | If x is zero or of order at least s, and y zero or of order at least t, then xy is zero or of order at least s + t. |
| `OrderSumStrict` | If y is zero or of order above w(x), with x ≠ 0, then x + y ≠ 0 and w(x + y) = w(x). |
| `NegationOrder` | Under a valuation the negation of a nonzero element is nonzero and of the same order. |
| `SumOrderBound` | A finite sum of terms each zero or with q times the order at least t is again so. |
| `IntegerOrderNonnegative` | Under a valuation the image of a natural number is zero or has nonnegative order. |
| `CoprimeIntegerOrder` | If the prime p has positive order, a natural number prime to p is nonzero of order 0. |
| `IntegerOrderAtPrime` | If the prime p has positive order, a positive m has order v_p(m)·w(p). |
