# norm_index_bounds — bounds for indices of norm subgroups

The kernel field becomes its compositum with the new base. Tower norms preserve annihilation. A matching character pulled back to the kernel field is trivial by uniqueness. Compare orders using both norm index bounds, including order one.

Follow the [proof route for H34](../../../../../erh_card_graph.md#h34) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfAbsoluteDef` | `nf_absolute`: field_ops(complex) → group_ops(permutation(complex)) |
| `NfCharacterDef` | `nf_character`: field_ops(complex) → (permutation(complex) → complex) → bool |
| `NfKernelFieldDef` | `nf_kernel_field`: field_ops(complex) → (permutation(complex) → complex) → field_ops(complex) |
| `NfGoodCharacterDef` | `nf_good_character`: field_ops(complex) → (permutation(complex) → complex) → set(complex) → bool |
| `NfCharacterValueDef` | `nf_character_value`: field_ops(complex) → (permutation(complex) → complex) → set(complex) → complex |
| `NfMatchDef` | `nf_match`: field_ops(complex) → (permutation(complex) → complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → bool |
| `NfMatchableDef` | `nf_matchable`: field_ops(complex) → (permutation(complex) → complex) → bool |
| `NfRestrictCharDef` | `nf_restrict_char`: field_ops(complex) → (permutation(complex) → complex) → (permutation(complex) → complex) |
| `NfHeckePullDef` | `nf_hecke_pull`: field_ops(complex) → field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) |
| `NfCharPowerDef` | `nf_char_power`: field_ops(complex) → (permutation(complex) → complex) → num → (permutation(complex) → complex) |
| `NfAnnDef` | `nf_ann`: field_ops(complex) → (permutation(complex) → complex) → set(prod(set(complex) → complex, (complex → complex) → complex) → complex) |

## Members

| Member | Statement |
|---|---|
| `FiniteGaloisLevels` | [H47](../../../../../erh_card_graph.md#h47) Absolute Galois restriction surjects onto every finite Galois level. Finitely many fields and finite characters admit a common finite normal level in the fixed host. — card |
| `NormLower` | [H14](../../../../../erh_card_graph.md#h14) For every finite cyclic extension, including the trivial extension, the idèle class norm subgroup is open and its index is at least the extension degree. — card |
| `MatchBaseChange` | [H22](../../../../../erh_card_graph.md#h22) Matching at almost all unramified places is preserved by powers, products, quotients and finite base change. — card |
| `MatchUniqueness` | [H33](../../../../../erh_card_graph.md#h33) Either member of a matching pair uniquely determines the other, and the two character images have the same order. — card |
| `NormUpper` | [H15](../../../../../erh_card_graph.md#h15) For a finite cyclic extension the idèle class norm quotient is finite of order at most the extension degree. — card |
| `NormAnnihilator` | [H34](../../../../../erh_card_graph.md#h34) The norm annihilator of χ has order ord χ. Norm pullback preserves annihilation under base change, and where the restricted character has a match, the match generates its annihilator. — card |
