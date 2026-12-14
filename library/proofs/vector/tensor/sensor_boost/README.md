# sensor_boost — sensor batches, coverage and accumulated cost

Use the seed batches and take C₀ large enough to leave 6 log m of surplus in the third stage. Cover the circle by O(m²) points. Translate each representative separately by enough negative periods to meet the updated charge bound. Retain the prime, place and residue map.

Follow the [proof route for U13](../../../../erh_card_graph.md#u13) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SensorEligibleDef` | `sensor_eligible`: set(prod(real, real)) → num → real → real → bool |
| `SensorPrimeDef` | `sensor_prime`: field_ops(complex) → num → num → set(complex) → (complex → num) → bool |
| `SensorReachesDef` | `sensor_reaches`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → complex) → real → real → bool |
| `SensorPeriodDef` | `sensor_period`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → complex) → num → real → bool |
| `SensorCoreDef` | `sensor_core`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → complex) → real → real → real → bool |
| `SensorLowDef` | `sensor_low`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(num) → (num → (num → complex)) → (num → real) → (num → set(prod(real, real))) → real → bool |
| `SensorCoresDef` | `sensor_cores`: prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → permutation(complex) → (num → (num → complex)) → num → num → real → real → set(real) → bool |
| `SensorSourcesDef` | `sensor_sources`: field_ops(complex) → num → set(prod(real, real)) → permutation(complex) → set(real) → real → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(num) → set(set(complex)) → (set(complex) → num → num) → bool |
| `SensorWideDef` | `sensor_wide`: field_ops(complex) → set(complex) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → num → num → (num → complex) → set(real) → bool |
| `SensorSeedDef` | `sensor_seed`: field_ops(complex) → (site_tensor(complex, num → real) → real) → num → num → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → (num → complex)) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → real → bool |
| `SensorBoostStepDef` | `sensor_boost_step`: field_ops(complex) → (site_tensor(complex, num → real) → real) → num → num → set(prod(real, real)) → num → permutation(complex) → (num → (num → complex)) → set(num) → ((num → real) → num → num → num) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → set(real) → real → real → real → bool |

## Members

| Member | Statement |
|---|---|
| `LowExpense` | [U10](../../../../erh_card_graph.md#u10) At every sufficiently large scale low tents cover a common logarithmic neighborhood of all low bands. Their pressure costs at most the low charge plus n and their reusable archimedean charge is at most nm²b⁶⁰. — card |
| `Eligible` | [U11](../../../../erh_card_graph.md#u11) At an eligible unramified place, each conjugated output admits one tag-m certificate strictly above 3s/4 on the entire compact target after a program of arbitrarily small cost. — card |
| `HistoryCharge` | [U24](../../../../erh_card_graph.md#u24) Each finite history has an archimedean charge before the next scale is chosen. An installation updates the charge by the cutoff sum and bounds the difference of the two normalized pressure limits per lane. — card |
| `FirstBatch` | [U12](../../../../erh_card_graph.md#u12) Install the first high batches together at the rescaled interval centers. Their half-depth cores are disjoint and retain a uniform positive radius. Pressure rises by at most n and the extended history carries its next charge. — card |
| `CoreGrowth` | [U30](../../../../erh_card_graph.md#u30) For a fixed charged history of separated cores, all sufficiently small scales admit a batch with gain at least m log(q)/d − 1 + r times the core count divided by 2d. From half-depth cores obtain ⌈C₀ log m⌉ disjoint fifth-depth cores for at most n additional pressure. — card |
| `Boost` | [U13](../../../../erh_card_graph.md#u13) Starting from the low history, obtain a charged extension and a split prime with m² ≤ log ℓ ≤ 2m². Every conjugated lane is covered at depth 1/100 modulo ℓ by sensors of uniformly bounded slope. The three stages cost at most 3n. — card |
