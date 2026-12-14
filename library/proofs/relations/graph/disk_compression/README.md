# disk_compression — compression under a disk crossing rule

Use the separator at each round, marking the boundary so that each terminal is read once. Keep the patch selector and the two copies of every socket in the record alphabet. Charge each occurrence by the signed window costs and test their totals together with the exterior exponent. Iterate the size and width bounds, using wider tables only at the ends. Positive final exponents vanish modulo two. Sum the discarded low contributions after multiplication by the common exterior factor.

Follow the [proof route for A31](../../../../erh_card_graph.md#a31) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `DiskDyadicDef` | `disk_dyadic`: num → real → bool |
| `DiskNearDef` | `disk_near`: num → real → real → real → bool |
| `DiskCrossDef` | `disk_cross`: (num → num) → real |
| `DiskGridDef` | `disk_grid`: num → num → (num → num → num → num → real) → (num → num) → real |
| `DiskCrossingRuleDef` | `disk_crossing_rule`: bool |
| `DiskBoundaryValueDef` | `disk_boundary_value`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → num → (num → (num → num) → int) → (num → num) → int |
| `DiskPieceDef` | `disk_piece`: num → num → num → ((num → num) → int) → bool |
| `PolygonLoadDef` | `polygon_load`: num → (prod(num, num) → num) → num → num |
| `PolygonEnergyDef` | `polygon_energy`: num → (prod(num, num) → num) → num |
| `PolygonValueDef` | `polygon_value`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → (num → num) → real |
| `PolygonStraightDef` | `polygon_straight`: num → num → (prod(num, num) → num) → bool |
| `DiskBoundedPieceDef` | `disk_bounded_piece`: num → num → num → ((num → num) → int) → bool |
| `DiskSlabDef` | `disk_slab`: num → num → num → ((num → num) → int) → bool |
| `DiskRecordsDef` | `disk_records`: num → num → num → (num → bool) → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → bool |
| `DiskRecordSumDef` | `disk_record_sum`: (num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int |
| `DiskAttachedDef` | `disk_attached`: num → num → (num → num) → (num → num) → (num → num → num → int) → (num → num → num → int) → (num → bool) → (num → num) → (num → num → num) → (num → num → num) → bool |
| `PolygonWebDef` | `polygon_web`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → num → bool |
| `DiskBatchDef` | `disk_batch`: num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool |
| `DiskBundleDef` | `disk_bundle`: num → num → num → num → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → int) → (num → int) → (num → bool) → (num → num) → (num → num → num) → int → real |

## Members

| Member | Statement |
|---|---|
| `PolygonUncrossing` | [A88](../../../../erh_card_graph.md#a88) Compile ordered ports on a polygon of 4K sites. A thick crossing has a common expansion for all exterior words with both errors controlled, nonincreasing loads and energy drop at least k. — card |
| `DiskGluing` | [A89](../../../../erh_card_graph.md#a89) Each terminal polygon admits an exact sum of small disk contractions with the prescribed terminal order. The total width of thin chords is at most w. — card |
| `PatchWindows` | [A60](../../../../erh_card_graph.md#a60) One exact dyadic expansion works for every exterior assignment. Its exponents occupy a bounded window and the interior terms use narrow local tables. — card |
| `PlanarPatch` | [A29](../../../../erh_card_graph.md#a29) Under the crossing rule, for fixed K choose M first. For L,H > 2M and sufficiently large w, every nonempty prescribed order of exterior legs has an exact expansion into at most 2^(2w) disks. — card |
| `CompressionGrammar` | [A64](../../../../erh_card_graph.md#a64) One replacement table serves every finite batch of ordered patches, with repeated occurrences indexed separately. The exact weighted sum preserves the exterior exponent, record width and the two end windows. — card |
| `CircuitCompression` | [A31](../../../../erh_card_graph.md#a31) After T rounds the same disk records work for all bundles of at most N B(z) boundary bits. At most N B(z) B(1) records contribute, and the error modulo two after exterior scaling is at most two to the negative of that budget. — card |
