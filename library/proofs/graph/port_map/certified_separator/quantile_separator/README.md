# quantile_separator — the separator certified by quantile rounds with records of fixed width

The cluster round of `certified_separator` codes a whole cluster table into each label, so its alphabet grows with the load cap. The quantile rounds keep instead a record of fixed width per round, 7177 fields of w bits, the digits in base 2^w (`nat_div_mod.DigitDef`) of a digit in base $2^{7177 w}$ (`port_round_test`): the cluster's tree fields, its leaving darts, load and merged key, and 1024 quantile slots, each holding the key at a quantile rank of the leaving darts ordered by key, with its counts, load and merged key. Every merge candidate sits at a slot (`QuantileSlots`), so the slots read the merge map: records that pass a round carry each cluster's load and merged key and are unique (`RoundRecordSound`), and the true records pass (`RoundRecordComplete`). A label of n rounds stacks n records (`port_rounds_test`, one round split off by `PortRoundsChecksSplit`), and `QuantileRounds` certifies n merge rounds with them; through `certified_separator.SchemeFromRounds`, 4096·b of them give the separator with its test and key reader written out (`QuantileSeparator`). [Quantile rounds](quantile_rounds.go)

## Definitions

| Member | Statement |
|---|---|
| `PortRoundTestDef` | `port_round_test`: num → num → num → num → num → (num → num) → (num → num) → (num → num) → (num → num) → bool |
| `PortRoundsTestDef` | `port_rounds_test`: num → num → num → num → num → (num → num) → (num → num) → (num → num) → bool |
| `PortRoundsKeyDef` | `port_rounds_key`: num → num → num → num |

## Fields of a record ([packed_fields.go](packed_fields.go), [record_entries.go](record_entries.go))

| Member | Statement |
|---|---|
| `PackedFields` | Fields F(0), …, F(c − 1) below 2^w pack into a number below $2^{w c}$ whose digit j in base 2^w is F(j). |
| `TreeLabelEntries` | Read in base 2^w, the tree label held in the five lowest digits of a number has its size, root, depth, parent port and total in digits 0 to 4. |
| `EntryBelow` | Every digit of a number in base 2^w is below 2^w. |
| `NarrowWordRoom` | A word of 2w + 12 bits holds 4096 times the square of 2^w. |

## Leaving darts and quantile ranks ([darts_by_vertex.go](darts_by_vertex.go), [multiplicity_sum.go](multiplicity_sum.go), [rank_step.go](rank_step.go), [quantile_slots.go](quantile_slots.go))

| Member | Statement |
|---|---|
| `DartsByVertex` | The darts from the vertices of key κ towards keys with a property R are as many as the ports of those vertices whose far key has R, counted vertex by vertex. |
| `MultiplicitySum` | The multiplicities from a key κ to the keys of a set K add up to the number of darts from κ whose far key lies in K. |
| `RankStep` | A count L that starts at 0 and grows by E(k) from k to k + 1 places every level m below c·L(N) in exactly one step k, with c·L(k) ≤ m < c·(L(k) + E(k)). |
| `QuantileSlots` | A key j ≠ κ whose multiplicity from κ, times 1024·Q, exceeds the load of κ holds a quantile rank of the D darts leaving the cluster of κ ordered by the key they end at: for some s < 1024, s·D is at least 1024 times the darts ending below j and below 1024 times those ending below or at j. |

## A cluster as a port map of its own ([cluster_records.go](cluster_records.go), [cluster_labels.go](cluster_labels.go), [tree_sums_root.go](tree_sums_root.go))

| Member | Statement |
|---|---|
| `ClusterDarts` | The cluster of a vertex u, its leaving darts made fixed, keeps a dart whose far key is the cluster's and fixes one whose far key is not. |
| `ClusterPortMap` | A cluster with its leaving darts made fixed is a connected port map with distinct names. |
| `ClusterTreeTest` | At a vertex of a cluster, the tree conjunct of the round test, which reads a port leaving the cluster as closed, is the tree test on the cluster's own port map with the records' tree labels. |
| `ClusterTreeChecks` | Records that pass the round test on a cluster carry, in their lowest five fields, labels that pass the tree checks of the cluster read as a port map of its own. |
| `ClusterTreeLabels` | The cluster of u, read as a port map of its own, carries tree labels in every base B > M with B ≥ 4 that pass the tree test at each of its vertices and record the size of the cluster. |
| `ClusterSize` | Records that pass the round test on a cluster hold the number of its vertices in field 0. |
| `ClusterSumsRead` | A sum the round test checks along the tree of a cluster is the same sum along the tree of the cluster read as a port map of its own. |
| `ClusterFieldSums` | A field of passing records kept across a cluster's edges, and at the root equal to a field that the round test sums along the cluster's tree with weights c, is the sum of the weights over the cluster at every vertex. |
| `ClusterConstant` | A value that does not change across an edge inside a cluster is constant on the cluster. |
| `PortValueConstant` | On a port map with distinct names whose links connect it, a value that does not change across a port to another vertex is the same at every vertex. |
| `TreeSumsAtRoot` | On a connected port map with distinct names and labels passing the tree test, a value equal to the subtree totals at depth 0 and unchanged across edges is the sum of all the weights at every vertex. |
| `TreeSizeField` | On a connected port map with distinct names, a labeling that passes the tree test holds the number of vertices in its lowest digit at every vertex. |

## Completeness of a quantile round ([complete_cluster_sums.go](complete_cluster_sums.go), [complete_leaving_bound.go](complete_leaving_bound.go), [complete_leaving_counts.go](complete_leaving_counts.go), [complete_round_sums.go](complete_round_sums.go), [complete_slot_keys.go](complete_slot_keys.go), [complete_slot_record.go](complete_slot_record.go), [complete_true_records.go](complete_true_records.go), [round_complete.go](round_complete.go))

| Member | Statement |
|---|---|
| `ClusterSums` | When a cluster read as a port map of its own carries labels passing the tree test, every weight has subtree totals on it, the totals at depth 0 equal to the weight of the whole cluster and none above it. |
| `LeavingBound` | The ports of the cluster of key κ towards keys with a property κ lacks number at most the darts leaving the cluster, and those at most 4M when the names are below M. |
| `LeavingCounts` | The darts leaving the cluster of key κ, counted by the key they end at: those ending below k + 1 are those ending below k and those ending at k, those ending at j ≠ κ number the multiplicity from κ to j, and so those ending below j, and all of them, are sums of multiplicities. |
| `RoundSumsHold` | Records whose depth and parent-port fields are those of the cluster's tree labels, and whose field j holds the subtree totals of a weight, pass the round's sum check of field j. |
| `QuantileSlotKeys` | The cluster of key κ has slot keys: slot s < 1024 holds the key at rank s·D/1024 among the D leaving darts ordered by key (all 0 when D = 0), and the merged key of κ is the least slot key that is a candidate, or κ when none is. |
| `SlotRecord` | Nine header fields and 1024 slots of seven fields, each below 2^w, pack into a record below $2^{7177 w}$ that reads them back. |
| `TrueRecordsPass` | Records holding a round's true values (tree label, subtree totals, leaving counts, load, merged key, slot keys with their counts, loads and merged keys) pass the round test at each vertex. |
| `RoundRecordComplete` | On a clustering whose keys are member names and whose loads fit in w bits, with names below M and 4M + 4 ≤ 2^w, the true records of one quantile round fit in 7177 fields of w bits and pass its test at every vertex. |

## Soundness of a quantile round ([cluster_counts.go](cluster_counts.go), [sound_constants.go](sound_constants.go), [sound_load.go](sound_load.go), [sound_slots.go](sound_slots.go), [sound_candidates.go](sound_candidates.go), [sound_unique.go](sound_unique.go), [sound_slots_agree.go](sound_slots_agree.go), [round_sound.go](round_sound.go))

| Member | Statement |
|---|---|
| `ClusterDartCount` | A field of passing records, kept across a cluster's edges and equal at the root to a field summed along its tree with the ports towards keys R as weights, counts the darts leaving the cluster towards R. |
| `ClusterLeavingCounts` | Records that pass the round test on a cluster hold the number of darts leaving it in field 6 and, in each slot, the number of leaving darts ending below the slot key and at it. |
| `RecordConstants` | Records that pass the round test on a cluster agree across it on the merged key and, in every slot, on the load and merged key of the slot key. |
| `RecordLoad` | A record that passes the round test on its cluster holds the cluster's load in field 7. |
| `SlotRank` | Where darts leave a cluster, slot s of a passing record holds the key at which the leaving darts, ordered by key, reach rank s·D/1024. |
| `SlotFarRecord` | Where darts leave a cluster, the load and merged key in slot s of a passing record are those held by a record of the slot key's cluster, another cluster. |
| `SlotsAreCandidates` | On records that pass the round test everywhere, read with the map from each key to the merged key its records hold, the candidates of a cluster are exactly the keys of its candidate slots. |
| `ClusterLabelsAgree` | Two families of records that pass the round test on a cluster carry the same tree label. |
| `ClusterSumsAgree` | Two families of records that pass the round test on a cluster agree on a field each sums along the cluster's tree with the same weights. |
| `SlotsAgree` | Two families of records that pass the round test everywhere and hold the merged keys of one map agree on the seven fields of every slot. |
| `RecordsAgree` | Two families of records that pass the round test everywhere and hold the merged keys of one map agree on every field. |
| `RoundRecordSound` | Records that pass one quantile round at every vertex of a clustering with distinct names carry each cluster's load and its key under a merge map; two passing labelings with records below $2^{7177 w}$ are equal. |

## Quantile rounds ([rounds_split.go](rounds_split.go), [quantile_rounds.go](quantile_rounds.go), [quantile_separator.go](quantile_separator.go))

| Member | Statement |
|---|---|
| `PortRoundsSplit` | A label passes n + 1 quantile rounds exactly when its residue mod $2^{7177 w n}$ passes n rounds and its record n passes one round at the key the residue's last record merged to. |
| `PortRoundsChecksSplit` | A labeling passes n + 1 quantile rounds exactly when it fits n + 1 records and vanishes off V, its residues pass n rounds, and its records n pass one round at the keys of the residues. |
| `QuantileRounds` | n rounds of quantile records, w bits a field, certify n merge rounds once $4 (M + 2) \cdot 1025^n (1 + 4Q) \le 2^w$: exactly one labeling passes, and the keys of its last records satisfy `port_rounds_invariant` after n rounds at load cap 1025ⁿ(1 + 4Q), as in `CertifiedRounds`. |
| `QuantileSeparator` | For 2a ≤ Q, 4Q ≤ 2^b and 4(M + 2)·K ≤ 2^w, 4096·b quantile rounds in fields of w bits give the separator of compression factor a with clusters of at most $K = 1025^{4096 b} (4Q + 1)$ vertices, its test and key reader explicit. |
