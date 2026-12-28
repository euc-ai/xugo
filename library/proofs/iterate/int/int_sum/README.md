# int_sum — integer sums

`int_sum` is the fold at integer addition, Σ_{x∈s} f(x) for f into the
integers. The chapter has five parts.

- **The fold, its laws and its casts** (`int_sum.go`): the recursion
  laws are `monoidal.Clauses` read at `int_ring.MonoidalAdd`, the
  neutral being the integer zero. A finite sum in the integer additive
  module is this sum (`IntModuleSum`), and the cast of a finite sum of
  naturals is the sum of the casts (`IntOfNatSum`); carrying the sum into
  the reals is `real_int.IntSumBridge`, with the rest of the embedding of
  ℤ into ℝ. Termwise laws follow: summands agreeing on the index set
  give the same sum, a sum over the image of a map one-to-one on the
  index set is the sum over the index set of the summand read after the
  map, sums of differences and constant multiples come
  apart, a sum of zeros is zero, and the degree of an integer function,
  the sum of its values over its support, is additive. Sums matching
  term by term after scaling match after the same scaling, a linear
  combination of two families sums to the combination of their sums, and
  enlarging the index set by points where the summand vanishes does not
  move the sum.
- **Sums below a bound** (`int_sum.go`): the recursion along
  {i ∣ i < n}, peeling the first term, reading the range from the top
  down, and Abel's summation by parts.
- **Exchanging sums** (`exchange.go`): Σ(f + g) = Σf + Σg, the two
  orders of a finite double (and triple) sum, a Kronecker delta summed
  out, a sum over one point, a sum over the pairs of two sets taken as
  a double sum, and a finite set listed one-to-one by the numbers below
  its count, a sum over it read along the list, and a sum over the places
  of a one-to-one enumeration that lie over one point (`EnumerationFibreSum`).
- **Comparing and counting** (`order.go`, `constant.go`): a summand
  nowhere above another on a finite set sums to at most the other's sum
  (`Monotone`, `monoidal.Related` at integer addition), and a constant
  summed over a finite set is its count times the constant (`Const`).
- **Signs** (`sign_copies.go`): integer weights at most G in size, at r
  places, are the sums of at most r·G signs placed over them
  (`SignCopies`).

The binomial convolutions of integer sequences, alternating binomial sums
and finite differences summed against Pascal's columns, are the chapter
[binomial_convolution](../binomial_convolution/README.md).

| Member | Statement |
|---|---|
| `IntSumDef` | Integer summation is `iterated_op` at integer addition |
| `IntDegreeDef` | `int_degree(f)`: the degree of an integer function, the sum of its values over its support |
| `IntDegreeAdditive` | The degree of the sum of two integer functions with finite supports is the sum of their degrees. |
| `IntSumClauses` | The empty-set and insertion clauses |
| `IntModuleSum` | A finite sum in the integer additive module is the integer sum: `module_sum(int_add, &0, s, f) = sum(s, f)` for finite s |
| `IntOfNatSum` | The cast of a finite sum of natural numbers is the integer sum of the casts |
| `BelowClauses` | The recursion along {i ∣ i < n}: the empty range sums to 0, and raising the bound adds the top term |
| `SumBelowPeelFirst` | A sum below k + 1 is its first term plus the rest counted from 0 again |
| `SumBelowReflect` | A sum over the numbers up to N may be read from the top down |
| `Congruence` | Summands agreeing on the index set give the same sum |
| `Image` | A sum over the image of a map one-to-one on the index set is the sum over the index set of the summand read after the map |
| `Sub` | A finite sum of differences is the difference of the sums |
| `ScalarLeft` | A constant factor comes out of a finite sum |
| `Vanish` | A sum whose terms all vanish is zero |
| `SummationByParts` | Abel summation: Σ c·H − Σ c·H(·+1) is the boundary terms plus Σ of the differences of c against H one step ahead |
| `Add` | Σ(f + g) = Σf + Σg |
| `Swap` | The two orders of a finite double sum agree |
| `Exchange` | Σ_x c(x)·Σ_y d(y)·f = Σ_y d(y)·Σ_x c(x)·f |
| `ExchangeThree` | The same exchange for three nested sums |
| `Delta` | Σ_{x∈s} COND(x = a, f(x), 0) = COND(a ∈ s, f(a), 0) |
| `Sing` | A sum over one point is its term |
| `MatchScaled` | When c·f(x) = d·g(x) on a finite set, c times the sum of f is d times the sum of g |
| `ScaleTermwise` | When c·f(x) = g(x) on a finite set, c times the sum of f is the sum of g |
| `Combine` | A finite sum of c·f + d·g is c times the sum of f plus d times the sum of g |
| `Superset` | Enlarging the index set by points where the summand vanishes does not move the sum |
| `FiniteListing` | A finite set is listed one-to-one by the numbers below its count, and integer sums over it follow the list |
| `CrossSum` | A sum over the pairs of two finite sets is the double sum over the two sets |
| `CrossBlockSum` | A sum over X × N whose first factor is a sum of blocks, the block of w sitting at one index c(w) of N, is the sum over the blocks of each block paired with the second factor at its own index |
| `Monotone` | A summand nowhere above another on a finite set sums to at most the other's sum |
| `Const` | A constant c summed over a finite set s is card(s)·c |
| `EnumerationFibreSum` | Summing G over the places of a one-to-one enumeration of R that lie over q and satisfy P gives G(q) when q is in R and satisfies P, and 0 otherwise. |
| `SignCopies` | Integer weights g(j), j < r, each at most G in absolute value, are sums of signs: there are at most r·G copies, each lying over a record below r with a weight of absolute value at most 1, and the weights of the copies over a record j add up to g(j). |
