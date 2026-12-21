# disk_compression — compression under a disk crossing rule

The chapter compresses a circuit under a disk crossing rule. Each round runs the separator and marks the boundary so that each terminal is read once; the record alphabet keeps the patch selector and both copies of every socket; each occurrence is charged by its signed window costs, and their totals are tested with the exterior exponent. Iterating the size and width bounds, with wider tables only at the ends, leaves positive final exponents that vanish modulo two, and the discarded low contributions sum after multiplication by the common exterior factor. The planning steps after `DiskGluing` are laid as cards.

`DiskGluing` extends the noncrossing thick chords, closed by the chord (0, N), to a triangulation (`PaddedTriangulation`), whatever the number of terminals. A shared word records the thin-chord labels, and two row codes carry the endpoint labels of each recursive interval. Sewing the interval disks sums over the common dart label. After reindexing the root sum, the supported pairs of a thin-chord word and a full site-row assignment are in bijection with symmetric labelings. A signed binary expansion of the local tables gives the bounded disk pieces (`DiskBoundedPieceExpansion`). The proof has its own file so the recursion and the code bounds can be read together; the reduction to bounded tables is `DiskBoundedPieceExpansion` of `port_map/disk_value`.

The polygon half proves the crossing step on webs over the N-gon. A web gives each pair of sites a wire width and each site a table, and its value sums the product of the tables over the symmetric labelings of the wires. A port map on at most K vertices compiles to a web of cost 8 on 4K sites (`PortMapPolygonWeb`, in polygon_web.go). Where the two diagonals of a quadrilateral cross with k bits each, exposing them writes the value as a sum over four corner digits weighted by the crossing indicator (`CrossingExposure`, in crossing_exposure.go, built on the wire widening of polygon_wire.go). The crossing rule replaces that indicator by a sum of grids of local tables, and each grid is absorbed into the corner tables, the diagonal bits moved onto the sides (`GridCornerSums`, then `PlacedAbsorption`, then `GridAbsorption`, in grid_absorption.go). The absorbed webs have a bounded cost (`AbsorbedWeb`) and their values sum to the web's value up to a small error (`CrossingNear`), the dyadic bounds being those of polygon_dyadic.go. So one crossing is traded for a few webs, each lower in energy by k and no higher in load (`PolygonCrossingStep`), and `PolygonCrossingTrade` states that step beside the compilation; these four members are in crossing_step.go.

The chapter reads the port maps of `port_map/port_map`, the disks and their boundary values of `port_map/disk_value`, and the integer bounds of `iterate/int/int_bounds`.

## Definitions

| Member | Statement |
|---|---|
| `DiskDyadicDef` | `disk_dyadic`: num → real → bool |
| `DiskNearDef` | `disk_near`: num → real → real → real → bool |
| `DiskCrossDef` | `disk_cross`: (num → num) → real |
| `DiskGridDef` | `disk_grid`: num → num → (num → num → num → num → real) → (num → num) → real |
| `DiskCrossingRuleDef` | `disk_crossing_rule`: bool |
| `DiskPieceDef` | `disk_piece`: num → num → num → ((num → num) → int) → bool |
| `PolygonLoadDef` | `polygon_load`: num → (prod(num, num) → num) → num → num |
| `PolygonEnergyDef` | `polygon_energy`: num → (prod(num, num) → num) → num |
| `PolygonValueDef` | `polygon_value`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → (num → num) → real |
| `PolygonStraightDef` | `polygon_straight`: num → num → (prod(num, num) → num) → bool |
| `DiskSlabDef` | `disk_slab`: num → num → num → ((num → num) → int) → bool |
| `DiskRecordsDef` | `disk_records`: num → num → num → (num → bool) → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → bool |
| `DiskRecordSumDef` | `disk_record_sum`: (num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int |
| `DiskAttachedDef` | `disk_attached`: num → num → (num → num) → (num → num) → (num → num → num → int) → (num → num → num → int) → (num → bool) → (num → num) → (num → num → num) → (num → num → num) → bool |
| `PolygonWebDef` | `polygon_web`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → num → bool |
| `DiskBatchDef` | `disk_batch`: num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool |
| `DiskBundleDef` | `disk_bundle`: num → num → num → num → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → int) → (num → int) → (num → bool) → (num → num) → (num → num → num) → int → real |

## Members

### Dyadic numbers ([polygon_dyadic.go](polygon_dyadic.go))

| Member | Statement |
|---|---|
| `DiskDyadicMul` | A product of two dyadic numbers is dyadic, at the sum of the two precisions. |
| `DiskDyadicProduct` | A finite product of dyadic numbers of one precision is dyadic, at that precision times the number of factors. |
| `DiskDyadicSum` | A sum of at most 2^m dyadic numbers of precision h is an integer once scaled by 2^h, and at most 2^(h + m) in size. |
| `DiskDyadicWiden` | A number that 2^m makes an integer, at most 2^n in size with m ≤ n, is dyadic at precision n. |
| `PolygonValueDyadic` | The value of a polygon web of cost C is an integer at precision N·C·w and at most 2^((C + 32)·N·w) in size. |
| `DiskNearWeightedSum` | Closeness modulo 2^H with error 2^-H survives a weighted sum with dyadic weights, at precision h, once H covers h + E and h + F + G. |

### Wires ([polygon_wire.go](polygon_wire.go))

| Member | Statement |
|---|---|
| `PolygonWirePlacement` | Widening the wire between p and q by h bits: a labeling of the widened web has a top digit below 2^h on the wire, and placing a digit below 2^h above the old wire value is one-to-one from the old web's labelings onto those with that top digit. |
| `PolygonValueWire` | Widening the wire between p and q by h bits splits the polygon value into a sum over the new top digit; each term is the old web's value with the corner tables at p and q reading the digit placed above the wire's value. |
| `PolygonValueCongruence` | Two corner tables that agree at every position on the digits and wire labels the polygon allows give the same polygon value. |

### Port maps as webs ([polygon_web.go](polygon_web.go))

| Member | Statement |
|---|---|
| `PortMapPolygonWeb` | A port map on at most K vertices is represented on the polygon of 4K positions by a web of cost 8 whose value at every boundary word is the map's boundary value. |

### Exposing a crossing ([crossing_exposure.go](crossing_exposure.go))

| Member | Statement |
|---|---|
| `CrossingExposure` | Taking k bits off both crossing diagonals of a quadrilateral splits the polygon value into a sum over words of four digits below 2^k, weighted by the crossing indicator: corner i reads digit i above its narrowed diagonal. |
| `ExposureCornerTables` | An exposed table is the cornered table of its corners' own digits: at each corner only the diagonal leaving it carries a digit. |

### Absorbing a grid ([grid_absorption.go](grid_absorption.go))

| Member | Statement |
|---|---|
| `PolygonCornerSums` | The polygon value is linear in the tables at four corners together: the sum over the corner digits, weighted by a product of coordinate weights, is the polygon value with each corner table replaced by its weighted sum. |
| `PolygonSideWidenings` | Widening the four sides of a quadrilateral, by m bits on ab and cd and n on bc and da, over the web narrowed on both diagonals, splits the polygon value into a fourfold sum over the sides' new top digits: each term is the narrowed web's value, its corner tables reading the digits placed above the side values. |
| `GridCornerSums` | Weighting the exposed values by the grid indicator gives a fourfold sum over the side digits of polygon values whose corner tables sum the exposed table against F at the two side digits. |
| `PlacedAbsorption` | The absorbed corner tables, on rows that carry the four side digits, have the value of the gridded tables at those digits: each corner reads its side digits back as quotients and its row as remainders. |
| `GridAbsorption` | The grid of local tables summed against the exposed values is the value of one web, the diagonal bits moved onto the sides and the grid tables absorbed into the corner tables. |

### The crossing step ([crossing_step.go](crossing_step.go))

| Member | Statement |
|---|---|
| `AbsorbedTablesDyadic` | Absorbing a grid of tables dyadic at H into the corners of a web of cost C leaves tables dyadic at every precision from H + C·w + k on. |
| `ExposedWeb` | The narrowed web with the exposed tables of a crossing is a web of the same cost. |
| `PolygonSidePairing` | Moving k bits from the two crossing diagonals onto the sides of the quadrilateral, m bits on ab and cd and n on bc and da with m + n ≤ k, lowers the polygon energy by at least k and raises no load. |
| `AbsorbedWeb` | Pairing the diagonal bits onto the sides and absorbing a grid of dyadic tables into the corners gives a web of a larger cost. |
| `CrossingNear` | Replacing the crossing indicator of a thick crossing by a grid sum that is near it replaces the web by a sum of absorbed webs that is near it. |
| `PolygonCrossingStep` | Under the crossing rule, a thick crossing of a polygon web is traded, up to a small error, for a few webs of a bounded cost, each lower in energy by k and no higher in load. |
| `PolygonCrossingTrade` | A port map on K vertices compiles to a web of cost 8 on 4K sites, and under the crossing rule, past a width M, a thick crossing is traded for a few webs of cost C + 4B + 4, each lower in energy by k and no higher in load, whose values sum to the web's value within the error. |

### Disk gluing ([disk_gluing.go](disk_gluing.go))

| Member | Statement |
|---|---|
| `DiskGluing` | Each terminal polygon admits an exact sum of small disk contractions with the prescribed terminal order. The total width of thin chords is at most w. |

### Cards ([cards.go](cards.go))

| Member | Statement |
|---|---|
| `PatchWindows` | One exact dyadic expansion works for every exterior assignment. Its exponents occupy a bounded window and the interior terms use narrow local tables. — card |
| `PlanarPatch` | Under the crossing rule, for fixed K choose M first. For L,H > 2M and sufficiently large w, every nonempty prescribed order of exterior legs has an exact expansion into at most 2^(2w) disks. — card |
| `CompressionGrammar` | One replacement table serves every finite batch of ordered patches, with repeated occurrences indexed separately. The exact weighted sum preserves the exterior exponent, record width and the two end windows. — card |
| `CircuitCompression` | After T rounds the same disk records work for all bundles of at most N B(z) boundary bits. At most N B(z) B(1) records contribute, and the error modulo two after exterior scaling is at most two to the negative of that budget. — card |

### Polygons and triangulations ([triangulation.go](triangulation.go))

| Member | Statement |
|---|---|
| `MaximalAdmissibleExtension` | In a finite set, an admissible set extends to an admissible set of largest size. |
| `MaximalAdmissibleInsert` | A largest admissible set contains every point whose insertion keeps it admissible. |
| `MaximalNoncrossingExtension` | A noncrossing set of chords of the N-gon extends to a set of chords of the N-gon to which no chord can be added. |
| `TriangulationApex` | In a maximal noncrossing chord set holding the sides, every chord that is not a side has an apex. |
| `PaddedTriangulation` | A straight polygon padded with one vertex has a finite triangulation holding its thick chords, in which every chord that is not a side has a pivot splitting the chords inside it. |
| `ChildIntervalChordsDisjoint` | For c strictly between a and b, the chord (a, b) lies in neither child interval, and the two child intervals share no chord. |
| `SideIntervalChords` | A side (a, a + 1) is the only chord inside its own interval. |
