# bose_pressure — the radial cost of a profile and its scaled Bose integrals

The radial cost of a profile f on the plane integrates f(ru)/r² over r > 0 along each direction u, and then over the directions of a half circle. The scaled Bose integral at a scale t > 0 integrates the dilated profile x ↦ f(tx) against the Bose mass of the punctured plane and divides by t. For a continuous nonnegative profile supported on an annulus the scaled integrals increase with the scale to the radial cost. For the indicator of a half-plane at distance a > 0 from the origin the scaled integral is at most 1/a. The chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

## Definitions

| Member | Statement |
|---|---|
| `RadialCostDef` | `radial_cost`: ((num → real) → real) → real |
| `ScaledBoseDef` | `scaled_bose`: real → ((num → real) → real) → real |

## Members

| Member | Statement |
|---|---|
| `RadialBound` | Scaled Bose integrals of nonnegative profiles supported on an annulus increase to the radial integral. A unit projection has tail mass at most the reciprocal of the positive threshold. — card |
