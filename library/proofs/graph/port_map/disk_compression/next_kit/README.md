# next_kit — the kit a round leaves

The chapter holds the kit after a round of the disk compression; `slab_round` reads it. Kits, knits and configurations are those of `disk_knit`. A kit is well at a width w, a cap Z and an area A when it is a knit on at most A terminals with heats at most K, exponents and charges at most Z in size, weights at most $2^{(\theta + 1) w}$ in size at heat θ, at most $2^{(\theta + 1) w}$ records of heat at most θ, and configurations of at most A records. After a round at a width w, a cap Z and an area N, the full records over the new records of the catalog are well at 16384w, (K + 2)Z and 36N (`NextWell`, with the counts of `catalog_round`), a new record keeping the ranges a kit needs at the new cap (`NewRecordRanges`); the pairs of a record with one of its states lie over the records, as many over each as it has states (`FullRecordFibres`). Their numbering into a kit is `WellKitNumbering` of `knit_recode`.

## Members

### The kit after a round ([record_fibres.go](record_fibres.go), [record_ranges.go](record_ranges.go), [next_well.go](next_well.go))

| Member | Statement |
|---|---|
| `FullRecordFibres` | The pairs of a record with one of its states lie over the records, and over a record there are as many of them as it has states. |
| `NewRecordRanges` | A new record of the catalog keeps the ranges a kit needs at the cap (K + 2)·Z: a terminal label at most n, a bit at a terminal, and its exponent and its charges below d + 4 within (K + 2)·Z, when the old records have their ranges at the cap Z, the descriptors hold at most K records, the alternatives show the labels and bits of their descriptors, their shifts lie in the windows of the round and the buffer is at most Z. |
| `NextWell` | After a round the new records are well for the next round, at width 16384w, charge cap (K + 2)·Z and area 36·N: the full records over the windows of the catalog form a knit, finitely many and at most 2^((h + 1)·16384w) of heat at most h, with terminal labels at most n, bits at the terminals, heats at most K and exponents and charges at most (K + 2)·Z in size, in configurations of at most 36·N records. |
