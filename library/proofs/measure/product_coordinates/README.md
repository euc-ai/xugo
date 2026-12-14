# product_coordinates — product integration, linear changes of variables and polar coordinates

Partition bounded annuli into sectors. Rotation invariance gives their angular proportions and disk areas give radial increments. Remove the null origin and cut ray, then pass to the limit in the truncations.

Follow the [proof route for P25](../../../erh_card_graph.md#p25) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ProductLebesgueDef` | `product_lebesgue`: num → (set(num → real) → extended_nonneg_real) |
| `PolarDirectionDef` | `polar_direction`: real → (num → real) |

## Members

| Member | Statement |
|---|---|
| `FiniteProductLebesgue` | [P24](../../../erh_card_graph.md#p24) Finite coordinate Lebesgue products satisfy the rectangle formula, coordinate regrouping and Fubini’s theorem, including in dimension zero. — card |
| `LinearChange` | [P19](../../../erh_card_graph.md#p19) Translations preserve finite-dimensional Lebesgue measure. An invertible linear transformation multiplies volume by the absolute determinant and gives the corresponding change of variables for integrals. — card |
| `PlanePolar` | [P25](../../../erh_card_graph.md#p25) The planar polar-coordinate formula for radial kernels and angular weights has area factor r. — card |
