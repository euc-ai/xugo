# unordered_sum — unordered sums of complex families over arbitrary index sets

Complex sums over an arbitrary index set `J` are limits of the directed net of
finite subsets `F ⊆ J`: no enumeration of `J` enters the definition.
`unordered_complex_sums(J, a, z)` asserts that every finite `G` between some
finite `F ⊆ J` and `J` has its finite sum within `ε` of `z`, and
`unordered_complex_sum(J, a)` picks that limit.

The chapter states uniqueness, reindexing along a bijection, finite-support
evaluation, absolute summability from a uniform bound on finite modulus sums,
nonnegative summation to the supremum of finite subsums, linearity and
conjugation, and iterated summation over a product index set.

## Definitions

| member | reading |
|---|---|
| `SumsDef` | Definition of `unordered_complex_sums(J, a, z)`: the directed net of finite subsums of `a` over `J` converges to `z` |
| `SumDef` | Definition of `unordered_complex_sum(J, a)`: the limit chosen by `unordered_complex_sums(J, a, ·)` |

## Elementary facts

| member | statement |
|---|---|
| `SumsEqOn` | Two families that agree on J have the same unordered sums over J. |
| `SumsSingle` | A family vanishing on J off one index i sums to its value at i. |
| `SumIsLimit` | The chosen unordered sum of a summable family is its sum. |

## Cards

| member | statement |
|---|---|
| `SumReindex` | A bijection of index carriers preserves the unordered sum relation — card |
| `SumUnique` | An unordered complex sum has a unique value — card |
| `FiniteSum` | A family supported on a finite subset sums to its finite module sum there — card |
| `SumAbsolute` | A family with bounded finite modulus sums has an unordered sum, of modulus at most the bound — card |
| `SumNonneg` | A nonnegative family with bounded finite subsums sums to their supremum — card |
| `SumLinear` | The unordered sum relation is additive, homogeneous and commutes with conjugation — card |
| `SumIterated` | An absolutely summable family on a product sums row by row to its sum over the product — card |
| `TailApproximation` | A family whose sums of moduli outside a finite F stay below η sums, within η of its sum over F. |
| `SumAlongEnumeration` | Along a sequence running through J, the finite sums over the parts of J it enumerates first converge to the unordered sum. |
