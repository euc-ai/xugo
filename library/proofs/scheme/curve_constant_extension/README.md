# curve_constant_extension — a curve over the line read over an algebraic extension of its constants

A curve over the line is held by two charts A₀, A₁ and their overlap A₀₁ inside a function field K over the constants k. For a subfield l of the ambient field that is algebraic over k, the spans of the charts over l are the charts of the same curve over l, inside the composite of K and l: the extended charts are again a curve over the line, a smooth curve stays smooth and its charts stay integrally closed, and an invertible pair keeps the dimensions of its cohomology, so the genus is kept. The chart algebra this reads is [constant_field_extension](../../algebra/field/constant_field_extension/README.md); counting points over the extensions is [curve_point_count](../curve_point_count/README.md).

To read the exact statements and dependencies, run `xugo query family scheme/curve_constant_extension`.

## A smooth curve inside a larger field

A smooth curve is stated over its own function field ([smooth_curve](../smooth_curve/README.md)); a constant extension compares subfields K ⊆ K' of one field M and reads those statements at restrict_field(M, K), which keeps M's operations: `InAmbient` is that reading as one rule set. The charts of a curve over the line read in M are [algebraic_curve](../algebraic_curve/README.md)'s.

| Member | Status | Statement and purpose |
|---|---|---|
| `CurveChartsInField` | theorem | The charts, overlap and swap of a smooth curve over a subfield K, read in M |
| `SmoothCurveRegular` | theorem | The function field of a smooth curve is regular over its constants read in any field holding it |

## The extended curve

The chart of A₀ spanned over l is a subring holding l, t and l[t], free of finite rank over l[t], with the chart of the overlap its chart with t inverted; read a second time through the swap, the charts over l form a curve over the line over l in the composite K(l).

| Member | Status | Statement and purpose |
|---|---|---|
| `ConstantChartLine` | theorem | The first chart of a curve over the line, its function field regular over k, stays finite and free over the line after an algebraic extension of the constants |
| `ConstantChartCurve` | theorem | The charts spanned over an algebraic extension of the constants form a curve over the line |

## Smoothness

The chart of A₀ over l is finite over k[t]; an element of the composite integral over it has its coordinates in a k-basis of l integral over A₀, by the trace argument of algebra/field/constant_galois, so in A₀: the extended charts are integrally closed in the composite, and the datum is a smooth curve over l.

| Member | Status | Statement and purpose |
|---|---|---|
| `ConstantChartOverLine` | theorem | The chart of A₀ over l holds k[t] and l and is finite over k[t] |
| `ConstantChartIntegrallyClosed` | theorem | The chart of A₀ over the field with q^r elements is integrally closed in the composite K(l) |
| `SmoothCurveConstantExtension` | theorem | Extending the constants to the field with q^r elements gives a smooth curve over it, with the charts spanned over l |
| `GeometricCurveConstantExtension` | theorem | Extending the constants of a geometric curve to the field with q^r elements gives a geometric curve in the same ambient field |
| `ConstantExtensionCurve` | theorem | The curve over the constants with q^r elements is a smooth curve in the composite field, a subfield of the ambient field, and those constants have q^r elements. |

## Cohomology

H⁰ and H¹ of an extended pair are the charts of H⁰ and H¹, so their dimensions do not change; the degree and the genus are read from those dimensions.

| Member | Status | Statement and purpose |
|---|---|---|
| `ConstantChartLatticeDimensions` | theorem | An invertible pair keeps the dimensions of H⁰ and H¹ over an algebraic extension of the constants |
| `ConstantChartDegree` | theorem | An invertible pair keeps its degree over an algebraic extension of the constants |
| `ConstantChartGenus` | theorem | An algebraic extension of the constants keeps the genus |

## Pairs and classes over the extended curve

A pair is read over larger constants by spanning its two chart modules over l, and a class by taking the nonzero multiples of the extensions of its members. Over an algebraic extension of the constants this keeps invertibility and degree, carries products and scalings, sends a class to the class of the extended pair, and is injective on Pic⁰: a degree-zero pair whose extension has a nonzero section already has one below (`ConstantChartMeet`, `ConstantChartOfZero`, `TrivialClassIffSection`).

| Member | Status | Statement and purpose |
|---|---|---|
| `LatticePairConstantExtensionDef` | definition | A pair read over larger constants: the spans over l of its two chart modules |
| `CurveClassConstantExtensionDef` | definition | A class read over larger constants: the nonzero multiples, in the larger function field, of the extensions of its members |
| `PairConstantExtensionScale` | theorem | Extending the constants commutes with scaling a pair |
| `CurveClassConstantExtensionOfClass` | theorem | On the class of a pair, the extension of classes is the class of the extended pair |
| `PairConstantExtensionInvertible` | theorem | Over any field of constants, an invertible pair over subrings of K extends to an invertible pair over their charts |
| `PairConstantExtensionMul` | theorem | The extension of a product of pairs of invertible ideals over K is the product of the extensions over K(l) |
| `PairConstantExtension` | theorem | Over an algebraic extension of the constants an invertible pair extends to an invertible pair of the same degree, its class to the class of the extension |
| `PicZeroConstantExtension` | theorem | Over an algebraic extension of the constants, extending classes is an injective homomorphism of Pic⁰ |
