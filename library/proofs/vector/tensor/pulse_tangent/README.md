# pulse_tangent — graded congruences and propagation of tag depth

Use a tangent at each target frequency. Subtract the top representative, its power, the genuine up packet and the down packet. Control the congruence error by the tilted affine bound plus its gap. Frobenius multiplies the depth of the first remainder. Its window and the down wall pay the other terms. The strict surplus survives on a neighborhood, so a finite cover and a maximum give one profile per lane.

Follow the [proof route for D10](../../../../erh_card_graph.md#d10) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `GradedDepthDef` | `graded_depth`: real → real → real → real → bool |
| `PulseTaperDef` | `pulse_taper`: num → real → (real → real) → real → real → real |
| `PulseBandDef` | `pulse_band`: real → num → num → real → bool |
| `PulseProfileDef` | `pulse_profile`: ((num → real) → real) → bool |
| `PulseAffineDef` | `pulse_affine`: real → real → real → num → (num → real) → real |
| `PulseTangentLineDef` | `pulse_tangent_line`: num → real → (real → real) → real → real → real → bool |
| `PulseCalculusDef` | `pulse_calculus`: num → ring_ops(A) → (A → ((num → real) → real) → bool) → bool |
| `PulseMainDepthDef` | `pulse_main_depth`: num → ring_ops(A) → (A → ((num → real) → real) → bool) → real → (real → real) → num → A → set(num → real) → ((num → real) → real) → bool |
| `PulseGradeDef` | `pulse_grade`: ring_ops(A) → (A → ((num → real) → real) → bool) → real → real → real → num → real → A → bool |
| `PulseProbeModelDef` | `pulse_probe_model`: num → num → real → set(num) → ((num → real) → num → num → num) → (num → num → num) → (real → real) → ring_ops(A) → (A → ((num → real) → real) → bool) → ((num → num) → A) → bool |
| `PulseCongruenceDef` | `pulse_congruence`: ring_ops(A) → (A → ((num → real) → real) → bool) → real → real → real → num → A → A → bool |
| `PulseLocalDef` | `pulse_local`: ring_ops(A) → (A → ((num → real) → real) → bool) → real → real → real → real → num → A → A → set(num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `PairedResidual` | [D26](../../../../erh_card_graph.md#d26) Each low-stage residual modulo the terminal ideal admits a single free profile of depth at least one across its band — card |
| `Propagation` | [D09](../../../../erh_card_graph.md#d09) Propagate convex probe depth in both branches and the full tag and residual profile at each low degree — card |
| `GradedDepth` | [D21](../../../../erh_card_graph.md#d21) Tilted affine depth bounds form graded additive groups with compatible multiplication and a fixed-gap ideal — card |
| `TangentLocalization` | [D22](../../../../erh_card_graph.md#d22) Localize any main signal by a symbolic split retaining a B⁻³ window and a B⁻¹⁵ restriction on shallow points — card |
| `LinearCongruence` | [D31](../../../../erh_card_graph.md#d31) Local representatives commute with controlled linear combinations and deletion of fan packets excluded by their walls — card |
| `FilteredCongruence` | [D23](../../../../erh_card_graph.md#d23) In the graded congruence the filtered output at every degree agrees with the corresponding power of the first local representative — card |
| `DepthTransfer` | [D10](../../../../erh_card_graph.md#d10) The filtered output minus the permuted input has enhanced depth on the inner cone across the trimmed horizontal band — card |
