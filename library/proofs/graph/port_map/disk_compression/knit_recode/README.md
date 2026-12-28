# knit_recode — recoding sockets and numbering records

The chapter recodes the sockets of a knit and numbers its records; `kit_deck`, `slab_round` and `disk_compression` read it. Kits, knits and configurations are those of `disk_knit`. A knit stays a knit when each socket is replaced by the code of the socket beside the code of its reverse, under a coding that is one-to-one on the sockets and their reverses (`KnitRecode`, the transport of a knit along the records themselves), and the same sets of records balance (`ConfigurationsRecode`). So the initial kit of a batch, `BatchKnit` of `initial_kit`, can be taken with its sockets on pairs of numbers (`BatchKnitRecoded`), the records of a finite knit can be numbered (`KitNumbering`), and the full records a round leaves well are numbered into a kit with the same configurations, exponents, charges, volumes and weights (`WellKitNumbering`).

## Members

### Recoding sockets ([knit.go](knit.go), [configurations.go](configurations.go), [batch_knit.go](batch_knit.go))

| Member | Statement |
|---|---|
| `KnitRecode` | A knit stays a knit when each socket is replaced by the code of the socket beside the code of its reverse, under a coding that is one-to-one on the sockets of the records and their reverses. |
| `ConfigurationsRecode` | For a coding one-to-one on the sockets of the records of a knit and their reverses, the sockets of a set of records, each replaced by its code beside the code of its reverse, balance exactly when the sockets themselves balance. |
| `BatchKnitRecoded` | The initial kit of a batch of slabs can be taken with its sockets on pairs of numbers: the kit of `BatchKnit`, the sockets of each slab coded beside their reverses by numbers, each configuration of a slab at an input of bits of at most K + s(q) records, with the same tuples of configurations, sizes and weights. |

### Numbering records ([numbering.go](numbering.go), [well_numbering.go](well_numbering.go))

| Member | Statement |
|---|---|
| `KitNumbering` | The records of a finite knit are listed one-to-one by the numbers below their count, the numbers, each with the terminal label and the sockets of the record it lists, form a knit, and at every input the listing carries the configurations of the numbers one-to-one onto the configurations of the records: the knit carried along the listing (`KnitTransport` of `disk_knit`). |
| `WellKitNumbering` | The full records that a round leaves well are numbered into a kit that is well at the width 16384w, the charge cap (K + 2)·Z and the area 36·N: the numbers below their count list the full records one-to-one, a number carrying the terminal label, the heat, the exponent and the weight of the record it lists, its bit at a terminal and 0 elsewhere, its charges below d + 4 and 0 from there on, and its sockets coded beside their reverses by numbers; and at every input the listing carries the configurations of the kit one-to-one onto the configurations of the full records, with the same exponent, charges, volume and weight. |
