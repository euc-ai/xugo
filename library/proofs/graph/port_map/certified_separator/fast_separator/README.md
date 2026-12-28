# fast_separator — the quantile rounds as gate programs, and the separator they compute

The test and the key reader of the quantile rounds (`quantile_separator.QuantileSeparator`) compile to programs of two-input gates (`words/gate_program`). A round's test is compiled over readers of its inputs (`port_round_inputs`), each part of it — the tree test, the tests at the ports, the slots, the merge — a program priced in wide and narrow units, and the rounds read their fields off one test input (`port_test_input`).

The n rounds together are one program (`RoundsTestProgram`, one round by `RoundTestProgram`), so for names of B(u) bits and the compression factor B(v), `FastSeparator` gives the separator, its representative key and its radius-one check at width B(u + 1) and cost B(u + 2), B the budget of the diagonal scale (`diag_budget`). [Round programs](rounds_program.go), [Fast separator](fast_separator.go)

## Definitions

| Member | Statement |
|---|---|
| `PortTestInputDef` | `port_test_input`: num → num → num → (num → num) → (num → num) → (num → num) → num |
| `PortRoundInputsDef` | `port_round_inputs`: num → num → num → num → num → num → (num → num) → (num → num) → (num → num) → (num → num → num) → (num → num → num) → (num → num → num) → (num → num → num) → bool |

## The round test as a program ([round_tree.go](round_tree.go), [round_port_tests.go](round_port_tests.go), [round_slots.go](round_slots.go), [round_merge.go](round_merge.go), [round_test_program.go](round_test_program.go))

| Member | Statement |
|---|---|
| `ParentPortTest` | The parent port p, the first port that is an edge one level up, is two tests over the four ports: some port below 4 is p and such an edge, and no port before p is one. |
| `RoundTreeEdgeTest` | The tree test's condition across a cluster's edges, that the record behind each edge has the same root and size and a depth at most one less, is a program of 8 wide and 101 narrow units on the round's inputs (`port_round_inputs`). |
| `RoundTreeParentTest` | The tree test's parent condition, that below the root the parent port is the first edge one level up, is a program of 16 wide and 179 narrow units on the round's inputs (`port_round_inputs`). |
| `RoundTreeTest` | The tree test of a quantile round, on the record's five lowest fields read as a tree label in base 2^w, is a program of 35 wide and 417 narrow units on the round's inputs (`port_round_inputs`). |
| `RoundPortTests` | The tests a quantile round asks at each port (whether it is an edge of the cluster, whether it leads to a child) and the sum of each field over the children are programs on the round's inputs (`port_round_inputs`). |
| `RoundFieldTests` | That a field agrees across the cluster's edges, that at the root one field equals another, and that a field is a count over the ports plus the children's sum of it are programs on the round's inputs (`port_round_inputs`). |
| `RoundSlotsTest` | The 1024 quantile slots of a round, checked together, are one program on the round's inputs (`port_round_inputs`). |
| `RoundMergeTest` | The merge of a quantile round, the merged key as the least candidate slot key or the cluster's own key when no slot is a candidate, is a program on an input reading the round's fields. |
| `RoundTestProgram` | One quantile round is a program of cost 86092·Tw + 883450·tn on the round's inputs (`port_round_inputs`), Tw and tn the costs of an operation on a wide and on a narrow word. |

## The rounds as programs ([rounds_program.go](rounds_program.go))

| Member | Statement |
|---|---|
| `PortTestInputFields` | The test input stacks the vertex's name, label and four port blocks; it is below $2^{10 d + 8}$ and reads back each field at its offset. |
| `RoundsKeyProgram` | The key a label of n quantile rounds gives is read off it by a program of d = 7177·w·n gates on its d bits. |
| `RoundsInputReaders` | The fields round k's test reads off the test input (the vertex's name, the key the earlier rounds merged to, the fields of the round's record, and behind each port the reverse port, the name, the key and the record's fields), each read in one narrow unit, are the round's inputs (`port_round_inputs`) at d = 7177·w·n bits and width 2w + 12. |
| `RoundsTestProgram` | The key reader of n quantile rounds is a program on d = 7177·w·n bits and, for a load factor Q = 2^q with q < w, the test of the n rounds is a program of $n^2 \cdot 2^{40} (w + 1)$ gates on the 10d + 8 bits of the test input. |

## Fast separator ([fast_separator.go](fast_separator.go))

| Member | Statement |
|---|---|
| `FastSeparator` | Past some T₀, with B the diagonal budget at T, names of B(u) bits and the compression factor B(v) give a separator with clusters of at most B(50000v) vertices whose key reader and radius-one test are programs of width at most B(u + 1) and cost at most B(u + 2). |
