# real_product — products of reals

Products over ℝ are `iterated_op` at real multiplication. The general
fold laws come from `iterate/monoidal`; this chapter supplies their
reading at ℝ and the consequences that use arithmetic. Real
multiplication inherits its monoidal facts from `real_ring`. Sums over ℝ
are the sibling chapter `real_sum`.

## Definition and recursion

| Member | Statement |
|---|---|
| `RealProductDef` | Real products are folds at real multiplication |
| `ProductClauses` | Empty-set and insertion clauses over ℝ |
| `BelowClauses` | The recursion along the numbers below a bound: the empty product is 1, one more index multiplies in its factor |

## Real products

| Member | Statement |
|---|---|
| `ProductZero` | A finite product with a zero factor is zero |
| `RealOfNatProduct` | A finite product of naturals cast into ℝ is the product of the casts |
| `Congruence` | two functions equal on the index set have the same product |
| `Pointwise` | a finite product of pointwise products is the product of the two products |
| `Diff` | a finite product splits at a subset of its index set, the product off it times the product over it |
| `EqOne` | a product whose factor is 1 at every index is 1 |
| `Superset` | enlarging the index set leaves a product unchanged when the factor is 1 at every added index |
| `Restrict` | a product over the indices of s where P holds is the product over s with the factor silenced to 1 where P fails |
| `Sing` | a product over one index is its factor there |
| `Delete` | a finite product is the factor at one of its indices times the product over the others |
| `Union` | a product over two disjoint finite index sets is the product of the two products |
| `Swap` | two finite products exchange |
| `ProductOfHalves` | the product of the f(v)/2 over a finite set is the product of the f(v) over 2 to the number of factors |
| `ProductSquareOne` | a product of reals that each square to one squares to one |
| `Nonneg` | a product of nonnegative reals is nonnegative |
| `RealProductMonotone` | a finite product of nonnegative reals grows with its factors: f ≤ g pointwise, f nonnegative, gives Π f ≤ Π g |
| `OneSubProductTelescope` | $\sum_{i<N} a(i) \cdot \prod_{j<i} (1 - a(j)) = 1 - \prod_{j<N} (1 - a(j))$ |
| `ProductConst` | the product of one real c over a finite set is c to the set's size |
| `SubsetProductsSum` | the sum over the subsets of a finite set of the products of b over them is the product of the 1 + b(u) |
| `ProductOfBinomials` | a finite product of binomials a(v) + b(v) is the sum, over the subsets S that take b, of the product of a off S and of b on S — card |
| `TwoFactors` | a product whose factors are 1 away from two distinct indices i, j is h(i) times h(j) |
| `InterleavedProduct` | The same split for a product. |
| `IndexedProductsSum` | Summing a product of coordinate weights over every assignment of values to a finite set of indices gives the product of the coordinate sums: `comm_ring.ProductOfSumsOn` read in the ring of reals. |
| `IndexedProductsFibre` | In a product of finite sums whose terms a predicate P splits, the choices of one term from each factor whose indices with P are exactly those of S sum to the product of the factor sums that keep the terms with P at the indices of S and the terms without P elsewhere. |
| `ProductOfIndicators` | Over a finite set the product of the indicators of P is 1 when P holds at every point of the set and 0 otherwise. |
