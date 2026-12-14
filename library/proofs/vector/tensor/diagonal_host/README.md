# diagonal_host — routing and distance estimates on the hypercube

Fix the host first. Use A63 to simulate the description at its permission input and add one. Check that local outputs have absolute value at most one and the encoding fits. Use the common A59 parameters.

Follow the [proof route for A32](../../../../erh_card_graph.md#a32) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `CableFlipDef` | `cable_flip`: num → num → num → num |
| `CableStageDef` | `cable_stage`: num → num → (num → bool) → (num → num) → num → num |
| `DiagSignalDef` | `diag_signal`: num → num → (num → bool) → (num → bool) → bool |
| `DiagDigitsDef` | `diag_digits`: num → num → (num → bool) → (num → int) → bool |
| `DiagAlphabetDef` | `diag_alphabet`: num → num → (num → bool) → bool |
| `DiagEmitsDef` | `diag_emits`: num → num → (num → bool) → (num → bool) → (num → num → int) → bool |
| `DiagConfigDef` | `diag_config`: num → (num → bool) → (num → bool) → (num → bool) → (num → num → int) → (num → num → int) → (num → int) → (num → int) → num → num → (num → num) → bool |
| `DiagRowValueDef` | `diag_row_value`: num → (num → bool) → (num → bool) → (num → bool) → (num → num → int) → (num → num → int) → (num → int) → (num → int) → num → num → real |
| `DiagRowSpeedDef` | `diag_row_speed`: num → num → num → (num → bool) → (num → bool) → (num → bool) → (num → num → int) → (num → num → int) → (num → int) → (num → int) → (num → num) → bool |
| `DiagSparseRowsDef` | `diag_sparse_rows`: num → num → (num → bool) → (num → bool) → (num → bool) → (num → num → int) → (num → num → int) → (num → int) → (num → int) → num → (num → num) → bool |
| `DiagFirstDef` | `diag_first`: num → num → (num → real) → bool |
| `DiagShortDef` | `diag_short`: num → num → (num → real) → bool |
| `DiagCablingDef` | `diag_cabling`: num → num → num → set(num → num) |
| `DiagHeaderDef` | `diag_header`: num → num → bool → num → num → num |
| `DiagHostDef` | `diag_host`: num → num → num → num → (num → real) → bool |
| `HostSlotsDef` | `host_slots`: num → num → (num → bool) → (num → num) → (num → num) → bool |
| `HostDecodingDef` | `host_decoding`: num → num → (num → (num → bool)) → (num → (num → bool)) → (num → (num → bool)) → (num → (num → num → int)) → (num → (num → num → int)) → (num → (num → int)) → (num → (num → int)) → (num → num) → (num → (num → num)) → bool |
| `HostPassedDef` | `host_passed`: num → num → num → (num → bool) → num → num → set(num → num) |
| `HostTermDef` | `host_term`: num → num → (num → int) → num → num → (num → num) → int |

## Members

| Member | Statement |
|---|---|
| `BitonicNetwork` | [A76](../../../../erh_card_graph.md#a76) A bitonic sorting network on b-bit addresses orders the records in depth at most b² while preserving the multiset and all additive weights. — card |
| `CubeCables` | [A61](../../../../erh_card_graph.md#a61) Each L-bit processor address has L neighbouring cables. Bit toggles and the pairing of opposite cable slots are involutions. — card |
| `MessageCodec` | [A62](../../../../erh_card_graph.md#a62) One address space recovers every short row system, including permissions, charges, exponents and signs. Its configurations admit unique padded encodings with two processor blocks fitting in one cable. — card |
| `HypercubeTrace` | [A77](../../../../erh_card_graph.md#a77) Sorting and cyclic predecessor shifts on b = L+h bits decompose into local operations and neighbour exchanges. The shift uses at most b layers and the checked trace is unique for fixed input. — card |
| `CargoBalance` | [A78](../../../../erh_card_graph.md#a78) Sorted local records check signed balances, messages and permissions. Valid lists extend uniquely to their check fields. — card |
| `HostVerification` | [A63](../../../../erh_card_graph.md#a63) A single bounded local checker and sign table realize every decoded system at its address. At each exponent, accepted cable assignments correspond bijectively to configurations and preserve their signed weights. — card |
| `UniversalHost` | [A32](../../../../erh_card_graph.md#a32) At each permitted scale there is one fast host F such that every short, fast description S has an input x with F(x) = 1 + S(x). — card |
