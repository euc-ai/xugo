# smooth_curve — smooth finite-field curves: their charts, closed points and the finitely many of bounded degree

Normal charts over a finite field, which is perfect, specify the smooth geometrically integral input: the normal charts make the constants exact (`NormalChartsRegular`). Closed points have residue-degree weights, and finitely many have bounded degree. A character of the chart A₀ fixing the constants has a point, its kernel with the meet of A₁ and the kernel's span; that the closed points in A₀ are these points, cut out by finitely many polynomial equations in their residues, is scheme/curve_point_formula's. Every statement binds the curve over its own function field L. The divisors of closed points are in the chapters after this one: their arithmetic and the factorization of an invertible pair inside the charts are scheme/closed_divisor, their correspondence with the invertible lattice pairs is scheme/divisor_lattice_correspondence, and Pic⁰, the canonical divisor and Riemann–Roch are scheme/smooth_curve_riemann_roch. What asks for a larger field is elsewhere: the points of the curve over the finite subfields of a closed field, its birational comparison and its constant extension are scheme/curve_point_count, and the constant extension of the function field itself is algebra/field/constant_composite, its charts algebra/field/constant_field_extension.

## Definitions

| Member | Statement |
|---|---|
| `SmoothFiniteFieldCurveDef` | Over a perfect finite field, a normal integral curve is smooth |
| `CurveClosedPointDef` | `curve_closed_point`: ring_ops(A) → set(A) → set(A) → set(A) → prod(set(A), set(A)) → bool |
| `ClosedPointDegreeDef` | `curve_closed_degree`: ring_ops(A) → set(A) → set(A) → set(A) → prod(set(A), set(A)) → num |
| `ChartCharacterDef` | `chart_character`: h is a character of the chart A₀ over the constants, a ring map from A₀ to k fixing k |
| `CharacterPointDef` | `character_point`: the point of a character of A₀, its kernel with the meet of A₁ and the kernel's span |

## Charts

Every chart, ideal and pair is a subset of the function field L. A chart of a smooth curve is a Dedekind domain: its nonzero ideals have finite colength over the constants and are invertible. A fact is proved at A₀ and read at A₁ through `SmoothCurveSwap`.

| Member | Statement |
|---|---|
| `SmoothCurveSwap` | A smooth curve with its coordinate inverted and its charts exchanged is a smooth curve |
| `SmoothCurveOverLine` | The function field of a smooth curve is a field, and its charts make a curve over the line |
| `SmoothCurveFiniteConstants` | The constants of a smooth curve are finite |
| `SmoothCurveChartZeroNormal` | The chart A₀ of a smooth curve is integrally closed in its function field |
| `SmoothCurveChartOneNormal` | The chart A₁ of a smooth curve is integrally closed in its function field |
| `ChartCommRing` | On a curve over the line, a chart is a ring under the function field's operations |
| `OverlapCommRing` | On a curve over the line, the overlap is a ring under the function field's operations |
| `ChartOverlap` | For a biaffine triple inside L, the overlap is a subring of L, chart 0 with t inverted inside itself and inside L, and the powers of t and t⁻¹ invert each other |
| `OverlapPowerUnit` | For a biaffine triple inside L, a power of the coordinate is a unit of the overlap, undone by the same power of its inverse |
| `BiaffineFieldSwap` | A biaffine triple inside L read from its other chart, at the inverse of t, is again a biaffine triple |
| `ChartSubring` | On a curve over the line, the constants are a subfield of L lying in the chart, and the chart is a subring of L |
| `NormalChartsRegular` | A curve over the line over a finite field whose two charts are integrally closed in L has a function field regular over k: its constants are exact |
| `ChartIdealFiniteQuotient` | A nonzero ideal of a chart has finite colength over the constants and finitely many cosets |
| `ChartMaximalNonzero` | On a curve over the line, the zero ideal is not maximal in a chart |
| `ChartIdealInvertible` | Every nonzero ideal of a chart is invertible |
| `SmoothChartSpanInvertible` | The span over the chart A₀ of finitely many members of L, when it is not zero, is an invertible fractional ideal of A₀ |

## Closed points

A closed point is the pair of its ideals in the two charts, the whole chart where it does not lie. Each maximal ideal of a chart belongs to exactly one closed point.

| Member | Statement |
|---|---|
| `ClosedPointSwap` | A closed point read from the other chart: exchanging the charts and the components is the same point |
| `ClosedPointImage` | a ring automorphism of a field carries a closed point of a triple of subrings to a closed point of the triple of their images |
| `ClosedPointMaximal` | A closed point is a maximal ideal of a chart: the first component unless it is all of A₀ |
| `ChartMaximalLocalizes` | For a biaffine triple inside L, a maximal ideal of chart 0 avoiding t extends to a prime of the overlap which contracts back to it |
| `ClosedPointChart` | For a biaffine triple inside L, a closed point proper in A₀ holds t exactly when its other component is whole, and otherwise contracts from the span of that component |
| `ClosedPointContraction` | For a biaffine triple inside L, a closed point in both charts avoids the coordinate on either side and its components contract from each other's span; a point in one chart holds that chart's coordinate |
| `ClosedPointSecondComponent` | For a biaffine triple inside L, a closed point proper in chart 0 has for its second component the meet of A₁ with the span of its first |
| `ClosedPointFirstComponent` | For a biaffine triple inside L, a closed point proper in chart 1 has for its first component the meet of A₀ with the span of its second |
| `OverlapPrimeMaximal` | For a biaffine triple inside L whose chart 0 holds a subfield k over which its nonzero ideals have finite colength, a nonzero prime of the overlap contracts to a maximal ideal of chart 0 |
| `ChartMaximalClosedPoint` | For a biaffine triple inside L whose chart 1 holds a subfield k over which its nonzero ideals have finite colength, every nonzero maximal ideal of chart 0 is the first component of exactly one closed point |
| `CurveMaximalClosedPoint` | On a curve over the line, every maximal ideal of chart 0 is the first component of exactly one closed point |
| `DedekindClosedPointsRegular` | For a biaffine triple inside L whose charts are Dedekind over an algebraically closed k inside them, chart 0 not a field, the closed points are the regular points of any subfield K holding the overlap |
| `ClosedPointSecondFromFirst` | A closed point of a triple of rings whose first ideal is proper has for its second ideal the meet of A₁ with the span of its first |
| `RationalIdealClosedPoint` | In a biaffine datum whose charts hold a field k, a k-rational ideal of the first chart is the first ideal of exactly one closed point, whose span is proper when t lies outside it |
| `DegreeOneClosedPointsRational` | On a curve over the line, a pair of chart ideals is a closed point of degree one exactly when it is a rational point of the biaffine datum on the overlap ring |

## Bounded degree

Two distinct powers of t agree modulo a maximal ideal of colength at most n, so all such ideals hold one of finitely many nonzero differences, and a nonzero element lies in finitely many ideals.

| Member | Statement |
|---|---|
| `ChartIdealsAboveElement` | A nonzero element of a chart lies in finitely many of its ideals |
| `ChartMaximalColength` | On a curve over the line, a maximal ideal of a chart has finite positive colength over the constants |
| `ChartMaximalPowerRepeat` | Two distinct powers of t up to q^n agree modulo a maximal ideal of colength at most n |
| `ChartMaximalBoundedColength` | A chart has finitely many maximal ideals of bounded colength |
| `ChartPointsBoundedColength` | Finitely many closed points are proper in a chart with bounded colength there |
| `ClosedPointDegreeInField` | The degree of a closed point is the dimension of a quotient of M's own chart module |
| `ClosedPointResidue` | On a curve over the line, a closed point has finite positive degree |
| `ClosedPointsBoundedDegree` | Finitely many closed points have bounded degree |
| `ClosedPointsFiniteByDegree` | A closed point exists, each has finite positive degree, and finitely many closed points and effective divisors have a given bound or degree |

## The curve as one record

A smooth curve over a finite field whose function field lies in an algebraically closed field is one value of the record `curve_model(A)`: `mk_curve(M, K, k, A₀, A₁, A₀₁, t)` packs the ambient field M, the carrier K of the function field, the constants k, the charts A₀ and A₁ and their overlap A₀₁, and the coordinate t, read off a curve X as `X.ambient`, `X.functions`, `X.constants`, `X.chart0`, `X.chart1`, `X.overlap` and `X.coordinate`. The structure `geometric_curve_on(X)`, a curve that can be read over the algebraic closure of its constants, says that the ambient field is an algebraically closed field, that the function field's carrier is a subfield of it, and that the function field with the constants, the coordinate and the charts is a smooth finite curve; a statement about such a curve binds it once, `∀X:geometric_curve_on(A).`, and a proof reads its parts through the four projections below.

| Member | Statement |
|---|---|
| `CurveModelData` | the record `mk_curve(ambient, functions, constants, chart0, chart1, overlap, coordinate)` |
| `GeometricCurveOn` | `geometric_curve_on(X)`: the ambient field is an algebraically closed field, the function field's carrier a subfield of it, and the function field with the constants, the coordinate and the charts a smooth finite curve |
| `GeometricCurveAmbientField` | The ambient field of a curve is a field |
| `GeometricCurveAmbientClosed` | The ambient field of a curve is algebraically closed |
| `GeometricCurveFunctionsSubfield` | The carrier of the function field is a subfield of the ambient field |
| `GeometricCurveSmooth` | The function field, with the constants, the coordinate and the charts, is a smooth finite curve |
| `GeometricCurveSwap` | A geometric curve read from its other chart, with the inverse coordinate, is a geometric curve |
