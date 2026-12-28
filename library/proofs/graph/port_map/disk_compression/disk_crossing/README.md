# disk_crossing — the crossing step on polygon webs and their uncrossing

The chapter trades the crossings of a web over the N-gon, a web of `polygon_web`, for sums of webs without them, under one hypothesis, the crossing rule. On four digits, one at each corner of a quadrilateral, the crossing indicator is 1 when opposite corners agree and 0 otherwise (`DiskCrossDef`): it is what two wires that cross contribute to a value. A grid is a ring of four local tables, each reading the digit of its corner and the labels of the two sides that meet there, summed over the side labels (`DiskGridDef`). The crossing rule (`DiskCrossingRuleDef`) says that for every accuracy A and every rate D the crossing indicator of digits below 2^w is, from some width on, near a sum of m grids with m^D ≤ 2^w, modulo $2^{A w}$ and within $2^{-A w}$ in the sense of `real/real_dyadic`, the two side widths of a grid summing to at most w and its tables dyadic at a precision C·w. The rule is a hypothesis of every theorem that names it; nothing here proves it.

Where the two diagonals of a quadrilateral on sites a < b < c < d are at least k bits wide, taking k bits off both writes the value as a sum over four corner digits weighted by the crossing indicator (`CrossingExposure`, built on the wire widening of `polygon_web`). When a grid stands for the indicator, it is absorbed into the corner tables, its side labels becoming new bits on the sides of the quadrilateral (`GridCornerSums`, then `PlacedAbsorption`, then `GridAbsorption`). The absorbed webs are webs of a larger cost (`AbsorbedWeb`), and their values sum to the web's value up to the error of the grid sum (`CrossingNear`). The energy of a web weighs the width of the wire between sites i < j by (j − i)(N − (j − i)) (`PolygonEnergyDef`); moving k bits from the diagonals onto the sides lowers it by at least k and raises no load (`PolygonSidePairing`). So under the crossing rule a web at width w that is not straight at the thickness $k = \lfloor w/(N^2 + 1) \rfloor$ is traded, up to a small error, for a few webs of a bounded cost, each lower in energy by k and no higher in load (`PolygonCrossingStep`); `PolygonCrossingTrade` states that step beside the compilation of a port map into a web.

The energy of a web is at most 32·N³·w (`PolygonEnergyBound`), so the steps come to an end: under the crossing rule, past a width, a web of cost C is near, modulo $2^{A w}$ and within $2^{-A w}$, the sum of at most 2^w straight webs of a cost fixed by N, C and A (`PolygonUncrossing`). `disk_gluing` glues the straight webs into disks.

## Definitions

| Member | Statement |
|---|---|
| `DiskCrossDef` | `disk_cross`: (num → num) → real |
| `DiskGridDef` | `disk_grid`: num → num → (num → num → num → num → real) → (num → num) → real |
| `DiskCrossingRuleDef` | `disk_crossing_rule`: bool |
| `PolygonEnergyDef` | `polygon_energy`: num → (prod(num, num) → num) → num |

## Members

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

### Uncrossing ([uncrossing.go](uncrossing.go))

| Member | Statement |
|---|---|
| `PolygonWebWiden` | A web of cost C is a web of every larger cost. |
| `PolygonEnergyBound` | The energy of a web on N sites is at most 32·N³·w. |
| `PolygonUncrossing` | Under the crossing rule, past a width M, a web of cost C on N sites is near, modulo 2^(A·w) and within 2^-(A·w), the sum of at most 2^w straight webs of a cost fixed by N, C and A. |
