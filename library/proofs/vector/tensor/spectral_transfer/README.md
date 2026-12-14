# spectral_transfer — failure sets and transfer to a fixed carrier

Otherwise finite maxima leave a failing point after every cheap program. Take the common-cut limit, recover the product axiom and use continuity of the gap to preserve the strict initial constraints. The surviving failure contradicts forcing.

Follow the [proof route for U06](../../../../erh_card_graph.md#u06) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TagAboveDef` | `tag_above`: ((num → real) → real) → ((num → real) → real) → real → bool |
| `TagTargetDef` | `tag_target`: set(((num → real) → real)) → (((num → real) → real) → real) → bool |
| `TagCutsDef` | `tag_cuts`: set(prod((num → real), real)) → bool |
| `TagCellDef` | `tag_cell`: set(prod((num → real), real)) → set(prod((num → real), real)) → ((num → real) → real) → bool |
| `TagResidueFieldDef` | `tag_residue_field`: field_ops(complex) → set(complex) → num → field_ops(num → real) → (complex → num → real) → bool |
| `TagLayersDef` | `tag_layers`: num → field_ops(num → real) → ring_ops(num → real) → ((num → real) → (num → real)) → (num → (num → real) → set((num → real) → real)) → bool |
| `TagPartitionDef` | `tag_partition`: field_ops(complex) → set(complex) → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → set(prod((num → real), real)) → (num → (num → num) → complex) → real → (set(prod((num → real), real)) → (num → (num → num) → complex)) → (set(prod((num → real), real)) → ((num → real) → real)) → bool |
| `TagFailDef` | `tag_fail`: field_ops(complex) → set(complex) → num → num → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → real → num → (num → (num → num) → complex) → set(((num → real) → real)) |
| `TagSuccessDef` | `tag_success`: field_ops(complex) → set(complex) → num → num → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → set(((num → real) → real)) → (((num → real) → real) → real) → num → (num → complex) → real → bool |
| `TagInitialDef` | `tag_initial`: field_ops(complex) → set(complex) → num → num → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → field_ops(num → real) → ring_ops(num → real) → ((num → real) → (num → real)) → (num → (num → real) → set((num → real) → real)) → (complex → num → real) → ((num → num → real) → num → real) → real → bool |
| `TagLimitDef` | `tag_limit`: field_ops(complex) → set(complex) → num → num → set(num) → ((num → real) → num → num → num) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → ring_ops(num → real) → (num → (num → real) → set((num → real) → real)) → set(set(prod(set((num → real)), prod(set(prod((num → real), real)), num)))) → (prod(set((num → real)), prod(set(prod((num → real), real)), num)) → prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real))))) → (prod(set((num → real)), prod(set(prod((num → real), real)), num)) → real) → (prod(set((num → real)), prod(set(prod((num → real), real)), num)) → ((num → real) → (num → (num → num) → complex))) → bool |

## Members

| Member | Statement |
|---|---|
| `SmallTestHost` | [U18](../../../../erh_card_graph.md#u18) Represent the subalgebra evaluated by a host-sized table of terms using one host representative per value. The embedding intertwines scalars, labels, both sides of every cut and all spectral layers. — card |
| `GapQuotient` | [U25](../../../../erh_card_graph.md#u25) At an unramified place the empty failure sets define ideals. The quotient at the last layer, its finite residue field, the label map and every failure layer admit compatible realizations on the fixed host. — card |
| `AffineCuts` | [U05](../../../../erh_card_graph.md#u05) One mask of uniformly small cost splits a tapped signal across finitely many affine cuts avoiding zero. Each piece has a nonnegative tap read above the gap off its strict cell, even after further additions. — card |
| `LimitCuts` | [U26](../../../../erh_card_graph.md#u26) Failure of uniform certification yields a limiting algebra on the host with linear cuts, the initial constraints and a failing target. All pairs admit common finite cell refinements along the same ultrafilter. — card |
| `ProductFailure` | [U27](../../../../erh_card_graph.md#u27) Every product failure in the limiting layers has a single pair of summand momenta realizing both closed addition and the required tag bounds. — card |
| `Transfer` | [U06](../../../../erh_card_graph.md#u06) If the fixed-gap initial constraints force passage at every target in every virtual spectral algebra, a single finite program of arbitrarily small cost yields a certificate strictly above the varying gap on the compact target. — card |
