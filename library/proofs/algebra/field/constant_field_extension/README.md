# constant_field_extension — the chart of a subspace of a function field over an extension of its constants

Let K be a regular function field over k inside M, and l a subfield of M
holding k. A k-subspace S of K has the chart S' = `constant_chart(M, l, S)`,
its span over l. Over any subfield l the chart is the least submodule over l
holding S; the chart of a subring is a subring holding l, and charting
commutes with adjoining an element, with spans over a subring and with sums.
When l is finite over k with a k-basis E, E is a K-basis of the composite
K' = K(l) (constant_composite), and an element of K' lies in S' exactly when
its E-coordinates lie in S: S' is ⊕ S·e and meets K in S, and the chart of a
ring between k and K is a ring in which the chart of an ideal meets the ring
in that ideal. When l is only algebraic over k, an element of a chart over l
has finitely many coefficients, which lie in a finite extension of k inside l,
so charts over l still commute with intersections and keep independence,
bases, dimensions and quotients. The chapters constant_galois and
constant_splitting, and scheme/curve_point_count, read the charts of a smooth
curve's rings.

## Definitions

| Member | Statement |
|---|---|
| `ConstantChartDef` | `constant_chart`: ring_ops(A) → set(A) → set(A) → set(A) |

## Charts over a subfield

| Member | Statement |
|---|---|
| `ConstantChartSubmodule` | The chart of a subset is a submodule over l holding it |
| `ConstantChartLeast` | The chart of T lies in every submodule over l holding T |
| `ConstantChartScalarMono` | The chart over a field of constants k lies in the chart over any larger l |
| `ConstantChartCombination` | A combination of elements of l with coefficients in S lies in the chart of S |
| `ConstantChartMultiplier` | A multiplier taking X into a submodule over l takes the chart of X there |
| `ConstantChartProduct` | When X·Y lies in a submodule Z over l, so do the products of their charts |
| `ConstantChartOverChart` | When S multiplies X into itself, the chart of X is a submodule over the chart of S |
| `ConstantChartSubring` | The chart over l of a subring is a subring holding l and the subring |
| `ConstantChartPolynomialImage` | Spanning over l commutes with adjoining an element: the chart of S[w] is the chart of S with w adjoined |
| `ConstantChartSpan` | The span over the chart of S is the chart of the span over S |
| `ConstantChartSum` | The chart of a sum of two k-subspaces is the sum of their charts |
| `ConstantChartOfSpan` | Over any subfield l, the chart of a span over a subring S of K is the span of the chart over the chart of S |
| `ConstantChartOfZero` | The chart of a set of zeros is zero |
| `ConstantChartOfChart` | Over a subring l holding k, the chart over l of a chart over k is the chart over l |
| `ConstantChartInvariant` | A ring map on the chart of a subring S that keeps l and S keeps the chart |
| `ConstantChartOfSubringSpan` | The chart of the span of E over a subring S is the span of E over the chart of S |
| `ConstantSpanInSubfield` | A span over a subring S taken inside a subfield K holding S and the generators is its span in the whole field |
| `ConstantChartInComposite` | The chart of a subset of K lies in the composite K(l) |
| `ConstantCompositeEqChart` | When every element of l is algebraic over K, the composite K(l) is the chart of K, the ring K[l] |
| `ConstantChartScale` | The chart of a scaled set is the scaled chart |
| `ConstantChartInvertible` | The chart of an invertible fractional ideal over S is invertible over the chart of S |
| `ConstantChartFractionalMul` | The chart of a product of fractional ideals over S is the product of their charts over the chart of S |

## Coordinates over a finite extension

| Member | Statement |
|---|---|
| `ConstantSubspaceSubmodule` | A k-subspace of K is a k-submodule of the field |
| `ConstantRingSubspace` | A ring between k and K is a k-subspace of K |
| `ConstantIdealSubspace` | An ideal of a ring between k and K is a k-subspace of K |
| `ConstantSpanSubspace` | The span of a subset of K over a ring between k and K is a k-subspace of K |
| `ConstantChartCoordinates` | An element of the composite lies in the chart of S exactly when its E-coordinates lie in S |
| `ConstantChartMembers` | The chart of S is the direct sum of the lines S·e |
| `ConstantChartContract` | The chart of S lies in the composite and meets K in S |
| `ConstantChartRing` | The chart of a ring S between k and K is a subring holding l and S, and charts of ideals are ideals contracting back |
| `ConstantChartFinite` | The chart of a ring S between k and K is generated over S by a k-basis of l |

## Over an algebraic extension of the constants

An element of a chart over l has finitely many coefficients in l
(`SpanFiniteScalars` of
[linear_independence](../../module/linear_independence/README.md)), and finitely
many constants lie in a finite extension of k inside l: what the coordinates
settle over a finite extension descends to an algebraic one.

| Member | Statement |
|---|---|
| `ConstantChartMeet` | Over an algebraic extension l of the constants, charts commute with intersections |
| `ConstantChartIndependent` | Over an algebraic extension l of the constants, a subset of K independent over a k-subspace S stays independent over the chart of S |
| `ConstantIndependentLifts` | Over an algebraic extension l of the constants, a subset of K independent over k stays independent over l |
| `ConstantChartBasis` | Over an algebraic extension l of the constants, a basis of a module over S stays a basis of its chart over the chart of S |
| `ConstantChartDimension` | Over an algebraic extension l of the constants, the chart of a finite-dimensional k-subspace has the same dimension over l |
| `ConstantChartQuotient` | Over an algebraic extension l of the constants, charts keep the dimension of a quotient |

## Charts of rings

The charts of the rings a function field is built from: the chart of the
constants is l, the chart of k[t] is l[t], charting commutes with inverting an
element, and when K is the fraction field of S the composite is the fraction
field of the chart of S. That an element transcendental over k stays
transcendental over l is algebraic_element's (`algebraic_element.ConstantTranscendental`).

| Member | Statement |
|---|---|
| `ConstantChartOfConstants` | The chart over l of a subfield k of l is l |
| `ConstantPolynomialChart` | The polynomials in t over l are the chart of the polynomials in t over k |
| `ConstantChartAway` | When a power of t carries each member of T into S, the chart of T is the chart of S with t inverted, read inside the chart of T |
| `ConstantChartOfAway` | For a nonzero f ∈ S, the chart over l of S with f inverted is the chart of S with f inverted |
| `ConstantChartFractions` | When K is the fraction field of a subring S, the composite of K and l is the fraction field of the chart of S |
| `ConstantChartImage` | An automorphism of a subfield E that carries l ⊆ E onto itself carries the chart over l of a subset of E to the chart of its image |
