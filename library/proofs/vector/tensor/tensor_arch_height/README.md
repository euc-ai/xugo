# tensor_arch_height — integral lifts and archimedean height bounds

Use A08 for the obstruction and A51 for the same price, converting bits by log 2. Require integrality only of T. Both components may have field coefficients. An integral error smaller than one at every embedding would vanish by the norm formula, which would omit the splits needed for A11.

Follow the [proof route for A09](../../../../erh_card_graph.md#a09) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TensorArchLiftsDef` | `tensor_arch_lifts`: field_ops(complex) → field_ops(complex) → ((complex → complex) → complex → complex) → bool |
| `ArchOnlyDef` | `arch_only`: field_ops(complex) → (site_tensor(complex, num → real) → real) → bool |
| `ArchWordDef` | `arch_word`: num → (num → site_tensor(complex, num → real)) → site_tensor(complex, num → real) |
| `ArchTileWordDef` | `arch_tile_word`: set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → num → num → set(num → real) → site_tensor(complex, num → real) → (num → ((num → real) → num → real)) → (num → bool) → num → site_tensor(complex, num → real) |
| `ArchEntryDef` | `arch_entry`: set(num → real) → num → (num → num) → (num → ((num → real) → (num → num) → (num → num) → complex)) → ((num → real) → num → num) → ((num → real) → num → num) → num → complex |
| `ArchTableOverDef` | `arch_table_over`: field_ops(complex) → set(num → real) → set(((num → real) → (num → num) → (num → num) → complex)) → bool |
| `ArchFactorDef` | `arch_factor`: set(num → real) → num → num → (num → num) → set(((num → real) → (num → num) → (num → num) → complex)) → ((num → real) → (num → num) → (num → num) → complex) → bool |
| `ArchActionDef` | `arch_action`: set(num → real) → num → (num → ((num → real) → (num → num) → (num → num) → complex)) → (num → complex) → site_tensor(complex, num → real) → ((num → real) → num → num) → complex |
| `ArchTraceColumnsDef` | `arch_trace_columns`: field_ops(complex) → field_ops(complex) → ((complex → complex) → complex → complex) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → set(num → real) → num → num → site_tensor(complex, num → real) → (num → site_tensor(complex, num → real)) → num → num → num → num → real → (num → num) → set(((num → real) → (num → num) → (num → num) → complex)) → (site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → (site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → bool |
| `ArchPartDef` | `arch_part`: set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → num → num → set(num → real) → site_tensor(complex, num → real) → (num → ((num → real) → num → real)) → num → num → real → bool → ((num → real) → num → num) → complex |
| `ArchTruncateDef` | `arch_truncate`: set(num → real) → num → (num → num) → real → (num → ((num → real) → (num → num) → (num → num) → complex)) → (num → ((num → real) → (num → num) → (num → num) → complex)) → ((num → real) → num → num) → ((num → real) → num → num) → complex |
| `ArchOriginalActionDef` | `arch_original_action`: field_ops(complex) → set(num → real) → num → num → (num → num) → set(((num → real) → (num → num) → (num → num) → complex)) → real → real → (site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → bool |
| `ArchPackingDef` | `arch_packing`: num → num → (num → num) → (num → num) → bool |
| `ArchIntegralActionDef` | `arch_integral_action`: field_ops(complex) → set(num → real) → num → num → (num → num) → set(((num → real) → (num → num) → (num → num) → complex)) → real → real → (site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → bool |
| `ArchClosuresDef` | `arch_closures`: field_ops(complex) → set(num → real) → set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → (num → site_tensor(complex, num → real)) → bool |
| `ArchSupplyDef` | `arch_supply`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → set(num → real) → num → num → site_tensor(complex, num → real) → (num → site_tensor(complex, num → real)) → bool |

## Members

| Member | Statement |
|---|---|
| `LargeExtension` | [A44](../../../../erh_card_graph.md#a44) For a number field E containing i and positive B′,δ there is a finite extension L in the same host with ([L:E]−1)δ > B′ and a designated extension at every archimedean place. — card |
| `UnitBalancedLifts` | [A17](../../../../erh_card_graph.md#a17) For large lengths l, entries bounded by exp(Cl) have finitely supported random integral lifts. At the selected embeddings the error is at most exp(−B′l). Elsewhere the mean is zero and the modulus at most exp(δl). Scalars use l = n. — card |
| `TileTail` | [A67](../../../../erh_card_graph.md#a67) The nth power splits over the base field by the total number of cheap tile factors. The negative part has Euclidean norm at most exp(−10an) at every embedding, independent of the subsequent chunking. — card |
| `LiftExpansion` | [A91](../../../../erh_card_graph.md#a91) Coarsen seeds into blocks of length d to 3d. The truncated difference expansion takes at most 3^⌊n/d⌋ signed products. A fixed extension basis produces a single base-field table and at most [L:K]^(s⌊n/d⌋) terms per product. — card |
| `LiftedErrors` | [A47](../../../../erh_card_graph.md#a47) One extension, chosen before the packing length, allows simultaneous integral lifts of scalars and block maps. The selected lifts recover the original output within 2^(−2hn). At every other lift the negative part contributes at most exp(−3an) per entry. — card |
| `IntegralTrace` | [A24](../../../../erh_card_graph.md#a24) With arbitrarily large divisibility per boundary copy, modular supply and strict ordinary comparisons for all nonnegative closures imply D ≼ Y. The unnormalized trace gives the high error and one rounded coefficient per common column gives the low error. — card |
| `ArchProfile` | [A08](../../../../erh_card_graph.md#a08) An archimedean counterexample would give both H(Y) < H(D) and the blocked comparison D ≼ Y for the same price. — card |
| `ArchOnly` | [A09](../../../../erh_card_graph.md#a09) Over a number field containing i one geometric price satisfies the algebraic cost bound and rules out splitting every power of a nonzero integral T into a common error of norm at most exp(−n) at all infinite places and a remainder of price at most n(H(T)−1) or zero. — card |
