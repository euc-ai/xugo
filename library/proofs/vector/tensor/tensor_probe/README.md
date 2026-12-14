# tensor_probe — radial probes and recovery by copying

Adjoin the origin to each destination set and use its support as a single-share read in the lower comparison. For the upper bound supply missing depth for all destinations of each signal at once on the common radial shell. Keep the signals in the same tensor, so the deficit is counted once per signal.

Follow the [proof route for R18](../../../../erh_card_graph.md#r18) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ProbeTableDef` | `probe_table`: set(num) → (num → (num → real) → real) → bool |
| `ProbeStageDef` | `probe_stage`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → A) → (num → (num → real) → real) → real → real → bool |
| `ProbeCostDef` | `probe_cost`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → A) → (num → (num → real) → real) → real |
| `ProbeSeedDef` | `probe_seed`: set(num) → ((num → real) → num → num → num) → set(num) → (num → num → A) → (num → (num → real) → real) → (num → A) → ((num → real) → real) → bool |
| `SignalGroupDef` | `signal_group`: ring_ops(A) → set(num) → group_ops(num → A) |
| `JointCopiesDef` | `joint_copies`: set(num) → ((num → real) → num → num → num) → set(num) → (num → num → A) → (num → set(num → real)) → ((num → real) → num → num → num) → bool |

## Members

| Member | Statement |
|---|---|
| `ProbeLimit` | [R25](../../../../erh_card_graph.md#r25) At fixed t the normalized perturbed mask price has a choice-independent limit. Its upper limit over t is finite, zero for an empty list and jointly convex in positive scales. — card |
| `DepthImplementation` | [R26](../../../../erh_card_graph.md#r26) An extra probe above an available formal depth costs between zero and the radial integral of the positive deficit. — card |
| `ProbeFiniteRead` | [R27](../../../../erh_card_graph.md#r27) A common finite homogeneous read profile dominating every probe bounds their joint probe cost by the baseline-subtracted vector read increment. — card |
| `ProbeRules` | [R17](../../../../erh_card_graph.md#r17) Probe costs start at zero, obey the depth increment bound and are jointly convex in positive scales. Joint reads dominate them. Completing a finite list of copies costs at most the probe bill plus the sum of the shell deficits. — card |
| `ShellCopies` | [R18](../../../../erh_card_graph.md#r18) For each signal copy to an entire finite destination set. The excess over one probe per signal lies between zero and the joint shell deficit, with equality of prices under full coverage. — card |
