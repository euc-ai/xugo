# integer_split — integral splitting and fan estimates

Cut first on the antipodal pair and then bisect the sector counts within each semicircle. At each cut use opposite normal shifts Q⁴ and tangent shifts ±2d. The overlap integral is at most 4d²/Q⁴. Sum the price errors over k−1 cuts and the width increases along paths of length at most 3 log(k+1).

Follow the [proof route for D02](../../../../erh_card_graph.md#d02) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SplitBasisDef` | `split_basis`: field_ops(complex) → (num → complex) → real → real → bool |
| `WallPolygonDef` | `wall_polygon`: set(num → real) → bool |
| `SplitProjectionDef` | `split_projection`: set(num) → ((num → real) → num → num → num) → set(num) → ((num → real) → num → num → num) → (num → num) → bool |
| `SplitIncrementDef` | `split_increment`: set(num) → ((num → real) → num → num → num) → set(num) → ((num → real) → num → num → num) → (num → num) → real → real → ring_ops(A) → (site_tensor(A, num → real) → real) → bool |
| `AngularCutsDef` | `angular_cuts`: num → (num → real) → bool |
| `HeldPolygonDef` | `held_polygon`: set(num) → ((num → real) → num → num → num) → (num → A) → set(num → real) → bool |
| `SplitBirthDef` | `split_birth`: set(num) → ((num → real) → num → num → num) → set(num) → ((num → real) → num → num → num) → (num → num) → real → real → bool |

## Members

| Member | Statement |
|---|---|
| `ExactSplit` | [D01](../../../../erh_card_graph.md#d01) Split an integral signal exactly on two enlarged holding polygons with a common nominal price and an explicit overlap error — card |
| `FanSplit` | [D02](../../../../erh_card_graph.md#d02) One set of walls splits every bounded signal into angular packets with total price error at most ε — card |
