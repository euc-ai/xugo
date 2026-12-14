# unit_theorem — the logarithmic unit lattice and balanced generators

Rescale the embedding box along the target while preserving volume. Small elements generate ideals of bounded norm. Divide by finitely many representatives to obtain units. Discreteness and relative density give full rank. Rounding in a lattice basis gives half the sum of the sup norms as covering radius, including rank zero.

Follow the [proof route for Z05](../../../../../erh_card_graph.md#z05) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfUnitsDef` | `nf_units`: field_ops(complex) → set(complex) |
| `NfRootsDef` | `nf_roots`: field_ops(complex) → set(complex) |
| `NfCoverDef` | `nf_cover`: field_ops(complex) → real → bool |
| `NfArchChartDef` | `nf_arch_chart`: field_ops(complex) → num → (num → complex → complex) → bool |
| `NfUnitStripDef` | `nf_unit_strip`: field_ops(complex) → num → (num → complex → complex) → set(complex) → set(num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `UnitLog` | [Z04](../../../../../erh_card_graph.md#z04) The logarithms of units form a discrete subgroup of the weighted zero-sum hyperplane. Its kernel is the finite group of roots of unity. — card |
| `UnitLattice` | [Z05](../../../../../erh_card_graph.md#z05) Unit logarithms form a full lattice of rank r₁ + r₂ − 1 in the weighted zero-sum hyperplane and approximate every target there within a fixed radius. — card |
