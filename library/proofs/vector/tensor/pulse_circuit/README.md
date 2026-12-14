# pulse_circuit — paired filtered powers and mirror budgets

Choose the mirror cutoff and holding sets before the lane count. Use independent input and controller diagonals and a second independent input in the low case. Pull its residue copy and the permuted reveal back before splitting. Apply the common nominal estimate in both contexts. The mirror tail, finite-lane approximation and splitting loss fit within B⁻¹¹⁰ per lane.

Follow the [proof route for D30](../../../../erh_card_graph.md#d30) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `PacketSectorDef` | `packet_sector`: prod(real, real) → (num → real) → bool |
| `PacketRatiosDef` | `packet_ratios`: num → real → prod(real, real) → prod(real, real) → prod(real, real) → bool |
| `SeedHeightDef` | `seed_height`: field_ops(complex) → num → num → set(num) → ((num → real) → num → num → num) → (num → num → complex) → real → set(num) → set(num) → (num → num) → (num → bool) → (num → num → num → num) → (num → num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → (num → prod(real, real)) → (num → prod(real, real)) → (num → prod(real, real)) → real → bool |
| `PulseScaleDef` | `pulse_scale`: num → num → real → bool |
| `PulseCommonDef` | `pulse_common`: real → set(num → real) |
| `PulseControlDef` | `pulse_control`: real → set(num → real) |
| `PulseBinsDef` | `pulse_bins`: real → num |
| `PulseMeshDef` | `pulse_mesh`: num → real → (num → real) → num → (real → real) → bool |
| `PulseLowViewDef` | `pulse_low_view`: num → bool → set(num) → ((num → real) → num → num → num) → (num → num → num) → ((num → real) → num → num → num) → bool |
| `PulseMirrorDef` | `pulse_mirror`: num → num → real → (site_tensor(num, num → real) → real) → set(num) → ((num → real) → num → num → num) → (num → num → num) → (num → num → num) → bool |
| `PulseReadyDef` | `pulse_ready`: field_ops(complex) → real → bool |
| `PulseInputDef` | `pulse_input`: real → set(num → real) |
| `PulseGapDef` | `pulse_gap`: real → bool → set(num → real) |
| `PulseEdgeDef` | `pulse_edge`: real → num → real |
| `PulseParametersDef` | `pulse_parameters`: num → num → real → bool |
| `PacketWallDef` | `packet_wall`: set(num) → ((num → real) → num → num → num) → (num → complex) → prod(real, real) → real → bool |
| `PulseSectorDef` | `pulse_sector`: real → num → (num → real) → bool |
| `PulsePairDef` | `pulse_pair`: real → num → num → bool |
| `PacketSelectionDef` | `packet_selection`: field_ops(complex) → set(num) → ((num → real) → num → num → num) → (num → complex) → (num → complex) → (num → complex) → prod(real, real) → bool |
| `PulseFanDef` | `pulse_fan`: field_ops(complex) → real → set(num) → ((num → real) → num → num → num) → set(num → real) → (num → complex) → (num → num → complex) → bool |
| `PulseFilterDef` | `pulse_filter`: real → num → num → num → num → bool |
| `SeedGeometryDef` | `seed_geometry`: field_ops(complex) → num → num → set(num) → ((num → real) → num → num → num) → (num → num → complex) → real → set(num) → set(num) → (num → num) → (num → bool) → (num → num → num → num) → (num → num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → (num → prod(real, real)) → (num → prod(real, real)) → (num → prod(real, real)) → bool |
| `PulseBranchDef` | `pulse_branch`: field_ops(complex) → real → num → set(num) → ((num → real) → num → num → num) → set(num → real) → (num → complex) → (num → complex) → (num → complex) → bool |
| `PulseWalkDef` | `pulse_walk`: field_ops(complex) → num → num → real → set(num) → ((num → real) → num → num → num) → (num → num → num) → (num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → bool |
| `PulseBatchDef` | `pulse_batch`: field_ops(complex) → num → set(complex) → (num → complex) → (num → complex → num) → (num → num → complex) → real → num → real → num → bool → set(num) → ((num → real) → num → num → num) → (num → num → num) → (num → num → num) → (num → num → num) → (num → num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → bool |
| `HighSeedDef` | `high_seed`: field_ops(complex) → num → (num → complex → num) → num → num → num → ((num → real) → real) → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → num → num → set(num) → ((num → real) → num → num → num) → (num → num → complex) → real → set(num) → set(num) → (num → num) → (num → bool) → (num → num → num → num) → (num → num → num → complex) → (num → num → num → complex) → (num → num → num → complex) → (num → prod(real, real)) → (num → prod(real, real)) → (num → prod(real, real)) → bool |

## Members

| Member | Statement |
|---|---|
| `PulseParameters` | [D18](../../../../erh_card_graph.md#d18) Choose one exponent giving admissible pulse parameters for every position on all sufficiently large scales — card |
| `PulseCircuit` | [D19](../../../../erh_card_graph.md#d19) Construct both integral components of the filtered power on a common extension of the centered labels — card |
| `PulseSeedBounds` | [D20](../../../../erh_card_graph.md#d20) Realize the paired circuit within n/B¹²⁰ of its nominal price, with degree-wise widths and the final packet geometry — card |
| `MirrorRealization` | [D30](../../../../erh_card_graph.md#d30) On all sufficiently large lane counts the same pulse realizes the initial price bound and the mirror gain — card |
