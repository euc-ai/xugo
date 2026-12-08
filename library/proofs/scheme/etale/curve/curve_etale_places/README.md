# curve_etale_places — the geometric points of the étale site of a curve: valuation rings of the ambient field with a centre on the curve, their lifts to objects, and their extension along covering families

The theorems are about the geometric curve of [geometric_curve](../../../geometric_curve/README.md), the curve over the algebraic closure of its finite field of constants, with the separable closure of its function field as the ambient field. The geometric points are the valuation rings of the ambient field that have a centre on the curve, and they form a conservative family.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_places`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `CompositeChart` | theorem | The rings that the images of finitely many objects under embeddings of their function fields generate, chart by chart, form an object, to which each embedding is a morphism. |
| `GenericLiftAutomorphism` | theorem | A lift of the generic point to an object of the étale site agrees, on the function field of the object, with an automorphism of the ambient field over the geometric function field. |
| `GenericLiftMorphism` | theorem | A lift of the generic point to an object V that maps the two chart rings of V into those of an object W is the map of functions of a morphism from W to V; the overlap rings follow. |
| `PlaceLiftCentre` | theorem | Where a lift of a place is centred. |
| `PlaceInclusionLift` | theorem | The inclusion of the function field of an object in the ambient field is a lift of every set that holds one of the object's chart rings. |
| `PlaceLiftFaithful` | theorem | Two parallel morphisms of the étale site that agree after a lift of their source are equal. |
| `PlaceLiftsSpan` | theorem | Two lifts of a place have a pointed common refinement. |
| `PlaceLiftExtends` | theorem | A lift of a place to an object comes from a lift to a member of each covering family of the object. |
| `ChartCentre` | theorem | The centre of a ring homomorphism y into the field on a ring C, the members y sends to non-units of a valuation ring V when y carries C into V and the whole of C when it does not, pulls back along a map σ from B into C that y undoes to an ideal p of B centred at V. |
| `LiftCentrePoint` | theorem | The centre of a lift of a place centred at a closed point is a closed point over it. |
| `ChartIdealPlace` | theorem | A maximal ideal p of a chart ring R of an object is the centre of a place to which the inclusion of the object's function field lifts. |
| `PlaceLiftAtChartIdeal` | theorem | A place whose non-units on a chart C of the base are the members there of a nonzero maximal ideal P of the chart ring R of an object above C lifts to the object, carrying R into the place with P as the members it sends to non-units. |
| `PointValuationRing` | theorem | A maximal ideal p of a ring B inside a field, glued to a second ring C along their common localization D at s and at u = 1/s, with an ideal q of C, the whole of C or maximal, that spans in D what p spans, is the centre of a valuation ring V of the field. |
