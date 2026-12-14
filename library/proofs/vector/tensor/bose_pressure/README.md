# bose_pressure — row pressures and limiting measures

Insert linear forms one by one and use the greedy threshold-rank formula to compute each increment. Correct the downward bends of minima with positive parts of affine differences. Apply scalar pressure and extrusion to match the bounds. Resolve tied intercepts by continuity.

Follow the [proof route for R23](../../../../erh_card_graph.md#r23) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `RadialCostDef` | `radial_cost`: ((num → real) → real) → real |
| `ScaledBoseDef` | `scaled_bose`: real → ((num → real) → real) → real |
| `SectorLabelsDef` | `sector_labels`: num → (num → num) → num → set(num → num) |
| `BoseSectorDef` | `bose_sector`: ring_ops(A) → set(num) → set(num) → (num → (num → num) → A) → num → (num → num) → site_tensor(A, num) |
| `BoseScoresDef` | `bose_scores`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → set(num) → (num → (num → num) → A) → (num → num → real) → (num → real) → set(real) |
| `BosePressureDef` | `bose_pressure`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → set(num) → (num → (num → num) → A) → (num → num → real) → (num → real) → real |
| `RowTapDef` | `row_tap`: ring_ops(A) → set(num) → (num → A) → ((num → num) → A) |
| `RowBasisDef` | `row_basis`: ring_ops(A) → set(num) → set(num) → (num → num → A) → set(num) → bool |
| `BasisSurplusDef` | `basis_surplus`: ring_ops(A) → set(num) → set(num) → (num → num → A) → (num → num → real) → (num → real) → (num → real) → real |
| `MajorantValueDef` | `majorant_value`: set((num → real) → real) → set((num → real) → real) → (((num → real) → real) → real) → ((num → real) → real) → real |
| `BoseSignalDef` | `bose_signal`: ring_ops(A) → set(A) → set(num) → set(num) → (num → (num → num) → A) → bool |
| `BoseWordDef` | `bose_word`: set(num) → ((num → real) → num → num → num) → num → (num → num) → (num → real) → (num → num) |
| `MarkedCoefficientsDef` | `marked_coefficients`: ring_ops(A) → set(num) → set(num) → num → (num → (num → num) → A) → (num → num → (num → num) → A) → num → (num → num) → num → (num → num) → site_tensor(A, num) |
| `AvailableTapDef` | `available_tap`: ring_ops(A) → set(A) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → (num → num → (num → num) → A) → (num → num → real) → (num → real) → (num → (num → num) → A) → (num → real) → real → bool |
| `MarkedSystemDef` | `marked_system`: ring_ops(A) → set(A) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → num → (num → (num → num) → A) → (num → num → (num → num) → A) → (num → num → real) → (num → real) → real → bool |
| `MarkedSectorDef` | `marked_sector`: ring_ops(A) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → num → (num → (num → num) → A) → (num → num → (num → num) → A) → (num → num → real) → num → (num → num) → num → site_tensor(A, num → real) |
| `MarkedRateDef` | `marked_rate`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → num → (num → (num → num) → A) → (num → num → (num → num) → A) → (num → num → real) → (num → real) → real → real → bool |
| `MarkedPressureDef` | `marked_pressure`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → set(num) → num → (num → (num → num) → A) → (num → num → (num → num) → A) → (num → num → real) → (num → real) → real → real → bool |
| `IncrementLawDef` | `increment_law`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(A) → bool |

## Members

| Member | Statement |
|---|---|
| `SectorComparison` | [R08](../../../../erh_card_graph.md#r08) The price of a sum of n local images exceeds the source price by at most the width of the sites times log n. Subexponential image counts therefore have zero cost per copy in the limit. — card |
| `TapRules` | [R09](../../../../erh_card_graph.md#r09) Adding a duplicate tap, an admissible same-site sum or an admissible same-site product preserves Bose pressure under the stated intercept bounds. — card |
| `RadialBound` | [R11](../../../../erh_card_graph.md#r11) Scaled Bose integrals of nonnegative profiles supported on an annulus increase to the radial integral. A unit projection has tail mass at most the reciprocal of the positive threshold. — card |
| `UniversalIncrement` | [R10](../../../../erh_card_graph.md#r10) For geometric and integral finite-place functionals, adding fresh rows and polynomial taps raises marked pressure by at most the finite increase for the independent model with the same old linear taps. — card |
| `Extrusion` | [R12](../../../../erh_card_graph.md#r12) Translating and extending a system of r rows by an affine piece raises its geometric pressure by exactly r times the single-wire hinge integral. — card |
| `ProfileMajorant` | [R21](../../../../erh_card_graph.md#r21) The infimum of R(h)−R(Z) over majorants h−Z of a compactly supported function is finite, monotone and sublinear. It agrees with R on allowed profiles and with −R on negative hinge sums. — card |
| `SupportingMeasure` | [R22](../../../../erh_card_graph.md#r22) For each fixed profile h a positive measure on the punctured plane integrates h to its prescribed value and agrees with the Bose measure on every hinge. — card |
| `ScalarPressure` | [R13](../../../../erh_card_graph.md#r13) With each tap intercept strictly below the row it uses, scalar pressure is the Bose integral of the affine maximum minus its row baseline. The row intercept may be nonpositive. — card |
| `GeometricBose` | [R23](../../../../erh_card_graph.md#r23) Geometric multirow Bose pressure equals the integral of the pointwise maximum basis weight minus the row baseline. — card |
