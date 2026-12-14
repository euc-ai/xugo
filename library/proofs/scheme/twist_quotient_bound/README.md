# twist_quotient_bound — point counts of the fixed fields of subgroups, before and after base change

The invariant chart of a subgroup H of a good open is a model of the fixed field K of H: finite over k[t] with the denominator inverted, with K as its field of fractions, and it agrees with a plane model of K off the zeros of one polynomial, so the two count the same points up to the fibres removed. Its points in the field of Q elements are the evaluations twisted over H, counted by scheme/twisted_count, each bounded above by scheme/fixed_twist_models; averaging over H and over the whole group puts the number of rational points of K over a field of r² elements within B·r^m of Q + 1, Q = card(k)^m (`QuotientTwoSidedCoarseBound`). The bounds are stated in the natural numbers: over a field of r² elements the square root of Q is r^m. Base change to a larger field of constants carries that bound to the degrees 2R(1 + h₀n), n past a threshold, for each R with r dividing 2R (`CoarseBoundAfterAdmissibleBaseChange`), which scheme/weil_curve reads.

## The invariant chart

| Member | Statement |
|---|---|
| `InvariantChartRing` | The invariant chart of H is C ∩ K, a subring of K holding k, t and k[t] with the denominator inverted |
| `InvariantChartFractions` | The fixed field K of H is the fraction field of its invariant chart |
| `InvariantChartFinite` | The invariant chart is finite over k[t] with the denominator inverted |
| `InvariantPointsOverBase` | The invariant chart has at most \|G\| points in a finite subfield over each value of t |
| `PlaneChartMeetsInvariantChart` | A plane model of K and the invariant chart agree off the zeros of one nonzero polynomial over k |
| `InvariantChartCountAgrees` | The rational count of a model of K and the points of the invariant chart differ by a bound independent of the field |

## The two-sided bound

| Member | Statement |
|---|---|
| `GoodBaseCountLower` | All but deg a points of the field of card(k)^m elements are good base points |
| `InvariantChartPointsNearPower` | Over a field of r² elements the invariant chart has a number of points in the field of Q = \|k\|^m elements within B·r^m of Q, for m past a threshold with \|G\| dividing m - 1 |
| `QuotientTwoSidedCoarseBound` | Over a field of r² elements the fixed field of H has a number of rational points within B·r^m of Q + 1, Q = \|k\|^m |

## After base change

| Member | Statement |
|---|---|
| `ExactGaloisClosure` | A separating parameter, a finite Galois closure and its exact constants, with a geometric group of positive order |
| `ExtendedConstantsData` | Extending the constants to q^R keeps regularity and Galois data, and K·c is the fixed field of a subgroup |
| `SeparatingModelCoarseBound` | A plane model over a separating parameter, over a field of r² elements, has its count within B·r^m of card(k)^m + 1 |
| `CoarseBoundAtExtendedConstants` | For a fixed R with r dividing 2R, the count at 2R·m lies within B·q^(R·m) of q^(2R·m) + 1 along admissible m |
| `AdmissibleExponent` | 1 + h·n is positive, at least n, and one more than a multiple of h |
| `CoarseBoundAfterAdmissibleBaseChange` | r the exact-constant degree of a finite Galois closure and h₀ its geometric group order put the count at 2R(1 + h₀ n), for n past a threshold, within B·q^(R(1 + h₀ n)) of q^(2R(1 + h₀ n)) + 1, for every positive R with r dividing 2R |
