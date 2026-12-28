# polygon_web — webs over a polygon and their values

A web over the N-gon gives each pair of its N sites a wire of some width in bits and each site a table; the first s sites read the letters of a boundary word. A labeling gives the wire between two sites a label below two to its width, the same from either end, and the value of the web at a boundary word is the sum, over the labelings, of the product of the tables, each read at its site's letter and at the labels of the wires at the site (`PolygonValueDef`). The load of a site is the total width of its wires (`PolygonLoadDef`). A web at width w of cost C reads at least one letter, has loads at most 32w and has tables whose entries are dyadic at precision C·w, in the sense of `real/real_dyadic` (`PolygonWebDef`); its value is then an integer once scaled by $2^{N C w}$, at most $2^{(C + 32) N w}$ in size (`PolygonValueDyadic`). A chord is thick at a thickness k when its wire is at least k bits wide, and a web is straight at k when no two thick chords cross (`PolygonStraightDef`).

The chapter is the first of the disk compression, the families beside it under `port_map/disk_compression`: `disk_crossing` proves the crossing step on these webs and `disk_gluing` glues a straight web into disks. What they read of webs is proved here. Widening a wire by h bits splits the value into a sum over the new top digit, the tables at the two ends of the wire reading the digit placed above the old label (`PolygonWirePlacement`, `PolygonValueWire`), and tables that agree wherever the polygon reads them give one value (`PolygonValueCongruence`). A port map of `port_map/port_map` on at most K vertices, with integer tables bounded by 2^w, compiles to a web of cost 8 on 4K sites whose value at every boundary word is the map's boundary value, that of `port_map/disk_value` (`PortMapPolygonWeb`). The thick chords of a straight web, on the polygon padded with one vertex and closed by the chord (0, N), extend to a triangulation: a finite set of chords in which every chord that is not a side has a pivot, the chords inside it being the chord itself and the chords inside its two child intervals (`PaddedTriangulation`), which share no chord (`ChildIntervalChordsDisjoint`).

## Definitions

| Member | Statement |
|---|---|
| `PolygonLoadDef` | `polygon_load`: num → (prod(num, num) → num) → num → num |
| `PolygonValueDef` | `polygon_value`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → (num → num) → real |
| `PolygonStraightDef` | `polygon_straight`: num → num → (prod(num, num) → num) → bool |
| `PolygonWebDef` | `polygon_web`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → num → bool |

## Members

### The value of a web is dyadic ([polygon_dyadic.go](polygon_dyadic.go))

| Member | Statement |
|---|---|
| `PolygonValueDyadic` | The value of a polygon web of cost C is an integer at precision N·C·w and at most 2^((C + 32)·N·w) in size. |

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
