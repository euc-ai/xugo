# curve_etale_basis — objects of the étale site of a curve over one chart: basic opens, Kummer covers and the finite separable extensions of the function field, a basis of the étale schemes over the curve

The theorems are about the geometric curve of [geometric_curve](../../../geometric_curve/README.md), the curve over the algebraic closure of its finite field of constants, with the separable closure of its function field as the ambient field. Basic open sets and the covers that extract a root of a unit are objects, and they are the covers on which a divisor becomes principal and a unit a power.

The objects are a basis of the étale schemes over the curve and not all of them: every finite separable extension of the function field is the function field of an object, and an étale algebra over a chart is covered by chart rings of objects. The corpus has no small étale site of a scheme to compare with, so no equivalence of sheaf categories is stated.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_basis`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `ObjectOverFirstChartPoints` | theorem | The closed points of a triple (B, B[1/t], B[1/t]) over its first chart are the maximal ideals of B, each with the ideal it generates in B[1/t]. |
| `ObjectOverSecondChart` | theorem | A tower over the second chart with the inverse of the base's parameter inverted, that ring a tower over the first chart, gives an object lying over the second chart alone; its function field is the fractions of that ring. |
| `BasicOpenPoints` | theorem | The closed points of a basic open of a chart, the chart with a nonzero function inverted, are named by the maximal ideals of the chart that avoid the function. |
| `BasicOpenFirst` | theorem | Inverting a nonzero function of the first chart ring of an object gives an object over the first chart, included in it and injective on closed points, whose image is the points of the first chart where the function does not vanish. |
| `BasicOpenSecond` | theorem | The same for a nonzero function of the second chart ring: an object over the second chart whose image is the points of the second chart where it does not vanish. |
| `BasicOpensSeparatePoints` | theorem | Every closed point of an object has a basic open neighbourhood with the same function field that misses any finitely many other closed points. |
| `KummerCoverChart` | theorem | Adjoining an n-th root of a unit of an object, n prime to the characteristic, gives an object that covers it, on which the unit is the n-th power of a unit. |
| `LyingOverCovers` | theorem | An inclusion of objects under which every maximal ideal of each chart ring lies under a maximal ideal of the larger chart ring is a covering family by itself. |
| `SeparableExtensionHasChart` | theorem | Every finite separable extension of the function field of the curve is the function field of an object. |
| `ObjectOverFirstChart` | theorem | A tower over the first chart, with the base's parameter inverted for its other two rings, is an object lying over the first chart alone when that ring is a tower over the second chart; its function field is the fractions of that ring. |
| `EtaleSiteIsBasis` | theorem | A subring of the ambient field that is étale over the first chart is covered by finitely many localizations, each the first chart ring of an object. |
