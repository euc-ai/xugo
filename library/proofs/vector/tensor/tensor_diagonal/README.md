# tensor_diagonal — diagonal simulation and the crossing obstruction

Fix far and choose one T above all three thresholds satisfying the growth conditions of A59. Apply A33 and A34 to the host of A32 to obtain one short description valid on all inputs. At the input supplied by A32 the difference is one, contradicting the combined half-unit bound modulo two.

Follow the [proof route for A15](../../../../erh_card_graph.md#a15) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `DiagCableAssemblyDef` | `diag_cable_assembly`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → (num → num → prod(num, num)) → bool |
| `SlabDistributionDef` | `slab_distribution`: (num → bool) → (num → bool) → (num → num) → (num → num → int) → (num → int) → num → (num → num) → num → num → (num → num) → bool |
| `SlabSignedCountDef` | `slab_signed_count`: (num → bool) → (num → bool) → (num → num) → (num → num → int) → (num → int) → (num → int) → num → num → num → num → (num → num) → int |

## Members

| Member | Statement |
|---|---|
| `CableAssembly` | [A65](../../../../erh_card_graph.md#a65) Assembling processor disks along reversed hypercube cables preserves the input dependence and gives the intermediate graph defect at most NL. — card |
| `SlabEncoding` | [A66](../../../../erh_card_graph.md#a66) For each first-stage system a bounded disk computes each group’s signed multiplicity at its prescribed size, exponent and ordered list of net charges. The active terminal lengths fit the second-stage budget even after compression overhead. — card |
| `PhaseACompression` | [A33](../../../../erh_card_graph.md#a33) Under the crossing rule, at sufficiently large scales every fast host admits one first-stage description meeting the size and speed budgets and approximating all inputs modulo two within 1/4. — card |
| `PhaseBCompression` | [A34](../../../../erh_card_graph.md#a34) Under the crossing rule every first-stage description at sufficiently large scale admits a short, fast second-stage description approximating all inputs modulo two within 1/4. — card |
| `NoCrossing` | [A15](../../../../erh_card_graph.md#a15) No crossing elimination rule achieves every precision at arbitrarily small rate. — card |
