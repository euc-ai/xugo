# tensor_activation — averaging pressure increments and estimating surplus

Lower each whole sensor by its peak excess over a previous read. Its dummy stays fixed and the endpoint costs nothing. Use the convex secant estimate in the averaged gradient inequality and let the enlargement of the peak bounds go to zero.

Follow the [proof route for U09](../../../../erh_card_graph.md#u09) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SensorRowDef` | `sensor_row`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → num) |
| `SensorInputDef` | `sensor_input`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → (num → complex)) |
| `SensorSlopeDef` | `sensor_slope`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) |
| `SensorPartDef` | `sensor_part`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → set(num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) |
| `SensorGapDef` | `sensor_gap`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → real) → real |
| `SensorDirectionDef` | `sensor_direction`: field_ops(complex) → (set(complex) → num → num) → set(complex) → num → real |
| `SensorRowsDef` | `sensor_rows`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → set(num) |
| `SensorWidthDef` | `sensor_width`: field_ops(complex) → set(num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → num → real → bool |
| `SensorClauseDef` | `sensor_clause`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → bool → real → real |
| `SensorExtendsDef` | `sensor_extends`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → bool |
| `SensorFormDef` | `sensor_form`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → num → real |
| `SensorDummyDef` | `sensor_dummy`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) |
| `SensorGainDef` | `sensor_gain`: field_ops(complex) → set(set(complex)) → (set(complex) → num → num) → num → real |
| `SensorTapsDef` | `sensor_taps`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → set(num) |
| `SensorSignalDef` | `sensor_signal`: set(num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → num → (num → (num → num) → complex) |
| `SensorErrorDef` | `sensor_error`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → set(num) → real → real → real → (num → real) → real |
| `SensorTentDef` | `sensor_tent`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → real → real |
| `SensorCutDef` | `sensor_cut`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → real → bool |
| `SensorDataDef` | `sensor_data`: field_ops(complex) → set(num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → bool |
| `SensorSystemDef` | `sensor_system`: set(num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) |
| `SensorSectorDef` | `sensor_sector`: set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → (num → num) → site_tensor(complex, num → real) |
| `SensorActiveDef` | `sensor_active`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → real → bool |
| `SensorNetDef` | `sensor_net`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → real |
| `SensorPeakDef` | `sensor_peak`: field_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(num) → num → real → bool |
| `SensorNearDef` | `sensor_near`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → num → (num → num) → real → bool |
| `SensorLiveDef` | `sensor_live`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → bool |
| `SensorBarDef` | `sensor_bar`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → real |
| `SensorLimitDef` | `sensor_limit`: (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → num) → (num → num) → (num → (num → num)) → (num → real) → (num → real) → bool |
| `SensorCoverDef` | `sensor_cover`: field_ops(complex) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(num) → num → set(set(complex)) → (set(complex) → num → num) → bool |
| `SensorChargedDef` | `sensor_charged`: field_ops(complex) → (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → real → bool |
| `SensorInstallDef` | `sensor_install`: field_ops(complex) → (site_tensor(complex, num → real) → real) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(num) → num → set(set(complex)) → (set(complex) → num → num) → real → real → real → (num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `SectorBounds` | [U07](../../../../erh_card_graph.md#u07) Near-optimal sectors have bounded normalized degrees. At cutoff d each limiting activation lies between zero and the head degree, itself at most 1/d. The archimedean charge remains valid with arbitrary later sensors. — card |
| `PressureLimsup` | [U29](../../../../erh_card_graph.md#u29) Pressure normalized at each scale is bounded. Its upper limit is monotone, locally Lipschitz and convex under simultaneous translations within each sensor. A realizing subsequence has convergent sector degrees. — card |
| `ActiveBox` | [U28](../../../../erh_card_graph.md#u28) An open intercept box preserves inactivity and the given open covers of active sets. Outside those covers a maximizing facet over a nonnegative tent has a uniform gap. Inactive coordinates, including row intercepts, leave normalized pressure unchanged. — card |
| `LocalShifts` | [U19](../../../../erh_card_graph.md#u19) On each inner box one step bound works for all local downward shifts. Their weighted pressure differences are controlled by the simultaneous upward difference and the old and new archimedean charges. — card |
| `AveragedActivation` | [U08](../../../../erh_card_graph.md#u08) A smooth probability kernel above the center gives a pressure gradient with nonnegative components, zero on inactive facets, and a weighted gain bounded by the height term plus the archimedean charge. — card |
| `Surplus` | [U09](../../../../erh_card_graph.md#u09) If each active facet gains at least f + r, then r times the pressure increase is at most the peak excess bound times the archimedean error. — card |
