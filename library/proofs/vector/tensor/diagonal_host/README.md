# diagonal_host — cube cables and Batcher's bitonic sorting network

The host of the diagonal construction runs on a cube: processors at the b-bit addresses, joined by a cable along each bit. The chapter proves what the host's routing rests on, the cables and Batcher's bitonic sorting network, and lays the host itself as cards.

`CubeCables` counts the cables at an address, the flips of its bits, and shows that a cable flip and the pairing of opposite cable slots are involutions. The cable along a bit pairs each address with another address of the cube (`CableFlipInvolution`), and on a (k + 1)-bit cube the cables along the lower bits act on each half as the cables of the k-bit cube (`CableFlipHalves`, `CableVoteHalves`). [Cables](cables.go)

A comparator stage compares each address with its partner along one bit and keeps the minimum or the maximum, as its direction at the address says. On a 0–1 signal a stage is a vote (`cable_vote`), a run of stages a run of votes (`cable_vote_run`), ascending when each address keeps the minimum exactly when it is the lower of its pair (`cable_ascending`), and a signal is sorted when its ones are upward closed (`cable_sorted`); a stage commutes with every threshold (`ThresholdVote`), so a network that sorts every 0–1 signal sorts every array. Batcher's half-cleaner leaves a bitonic signal as two bitonic halves, one of them clean (`HalfCleaner`); the merger built from it sorts every bitonic signal (`BitonicMerge`); and sorting the two halves in opposite directions before merging sorts every 0–1 signal on k bits in k² stages, by induction on k (`BitonicSortSignals`). A stage whose directions are opposite across every cable only relabels the records (`StagePermutes`, `RelabelingKeepsCounts`), so `BitonicNetwork` sorts every array of records in b² stages and keeps how often each value occurs. [Bitonic network](bitonic.go)

The cards carry the rest of the host: the encoding of row systems (`MessageCodec`), the trace of sorting and shifting on the cube (`HypercubeTrace`), the local checks (`CargoBalance`, `HostVerification`) and the universal host (`UniversalHost`).

## Definitions

| Member | Statement |
|---|---|
| `CableFlipDef` | `cable_flip`: num → num → num → num |
| `CableStageDef` | `cable_stage`: num → num → (num → bool) → (num → num) → num → num |
| `CableVoteDef` | `cable_vote`: num → num → (num → bool) → (num → bool) → num → bool |
| `BitonicDef` | `bitonic`: num → (num → bool) → bool |
| `CableSortedDef` | `cable_sorted`: num → (num → bool) → bool |
| `CableAscendingDef` | `cable_ascending`: num → num → (num → num) → (num → num → bool) → bool |
| `CableVoteRunDef` | `cable_vote_run`: num → num → (num → num) → (num → num → bool) → (num → num → bool) → bool |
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
| `CableFlipInvolution` | For d < b and j < 2^b, the flip at bit d stays below 2^b, undoes itself and moves j. |
| `CableFlipHalves` | The top cable of the (k+1)-cube joins j and j + 2^k; a lower cable acts on each half as the k-cube cable. |
| `CableVoteHalves` | For d < k, a (k+1)-bit vote is the k-bit vote on the lower half and the shifted k-bit vote on the upper half. |
| `ThresholdVote` | a ≤ cable_stage(b, i, s, x, j) exactly when the stage's vote on the threshold signal a ≤ x(·) holds at j: the 0–1 principle's core. |
| `StagePermutes` | With directions opposite across every cable, a stage reads the records through an involution of the addresses. |
| `RelabelingKeepsCounts` | Reading the records through an involution of the first n addresses keeps the count of every value. |
| `BitonicOfInterval` | A 0–1 signal whose ones below n form an interval is bitonic. |
| `BitonicOfCoInterval` | A 0–1 signal whose zeros below n form an interval is bitonic. |
| `HalfCleaner` | Batcher's half-cleaner leaves a bitonic 0–1 signal of length 2m as two bitonic halves, one of them clean. |
| `ConstantBlockPersists` | A block of 2^k addresses that starts constant stays constant through stages at bits below k. |
| `SortedStaysSorted` | Ascending stages leave a sorted 0–1 signal sorted. |
| `SortedThreshold` | A sorted 0–1 signal below n is a threshold a ≤ i for some a ≤ n. |
| `BitonicMerge` | The k ascending stages along bits k − 1, …, 0 sort every bitonic 0–1 signal on 2^k addresses. |
| `BitonicSortSignals` | A schedule of k² opposite-direction comparator stages sorts every 0–1 signal on k bits. |
| `BitonicNetwork` | A bitonic sorting network of b² comparator stages on b-bit addresses sorts every array of records and keeps how often each value occurs. |
| `CubeCables` | Each L-bit processor address has L neighbouring cables. Cable flips and the pairing of opposite cable slots are involutions. |
| `MessageCodec` | One address space recovers every short row system, including permissions, charges, exponents and signs. Its configurations admit unique padded encodings with two processor blocks fitting in one cable. — card |
| `HypercubeTrace` | Sorting and cyclic predecessor shifts on b = L+h bits decompose into local operations and neighbour exchanges. The shift uses at most b layers and the checked trace is unique for fixed input. — card |
| `CargoBalance` | Sorted local records check signed balances, messages and permissions. Valid lists extend uniquely to their check fields. — card |
| `HostVerification` | A single bounded local checker and sign table realize every decoded system at its address. At each exponent, accepted cable assignments correspond bijectively to configurations and preserve their signed weights. — card |
| `UniversalHost` | At each permitted scale there is one fast host F such that every short, fast description S has an input x with F(x) = 1 + S(x). — card |
