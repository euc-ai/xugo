# port_surgery — cutting wires and hanging pendants on port maps

The chapter holds the operations on a port map of `port_map/port_map` that change it at a few darts, with the areas they change. Cutting the pair of a dart out of a port map leaves both darts open, and sewing them again gives the map back (`PortMapCutPair`). The hung map `port_hang(σ, s, N, b)` hangs a pendant vertex N + i at each stub b(i): it sews the stub to port 1 of its pendant (`PortHangStub`), leaves the other ports of the pendants open (`PortHangPendant`) and is σ elsewhere (`PortHangInside`); a disk patch with its pendants hung is a disk patch whose terminals are the ports 0 of the pendants (`PortPendantDisk`). Adding a vertex adds the area of its four ports to the total (`PortTotalInsert`). The areas of short lists are read off their entries: two lists of two entries have the skew product of their entries as area (`PairArea`), two closed lists of four entries the sum of two such products (`ClosedFourArea`), and changing two consecutive entries of two lists, keeping their sums, changes the area by the change in the pair's own skew product (`AreaPairChange`).

## Definitions

| Member | Statement |
|---|---|
| `PortHangDef` | `port_hang`: (prod(num, num) → prod(num, num)) → num → num → (num → prod(num, num)) → prod(num, num) → prod(num, num) |

## Areas of short lists ([pair_area.go](pair_area.go), [added_vertex.go](added_vertex.go))

| Member | Statement |
|---|---|
| `PairArea` | The area of two lists of two entries is the skew product of their entries. |
| `ClosedFourArea` | The area of two closed lists of four entries is the skew product of their first two entries plus that of their last two. |
| `AreaPairChange` | Changing two consecutive entries of two lists, keeping their sums, changes the area by the change in the pair's own skew product. |
| `PortTotalInsert` | Adding a vertex u to a finite set of vertices adds the area of the four ports of u to the total. |

## Cutting a wire ([cut_pair.go](cut_pair.go))

| Member | Statement |
|---|---|
| `PortMapCutPair` | Cutting the pair of a dart d out of a port map, d and its mate left fixed and the map kept elsewhere, leaves a port map in which d and its mate are open, and sewing the two to each other again gives the map back. |

## Hanging pendants ([hang.go](hang.go), [pendant_disk.go](pendant_disk.go))

| Member | Statement |
|---|---|
| `PortHangInside` | Off the stubs and below the pendants the hung map is σ. |
| `PortHangStub` | The hung map sews each stub to port 1 of its pendant, both ways, when the stubs are distinct and lie below N. |
| `PortHangPendant` | The hung map leaves open every port of a pendant but port 1, the stubs lying below N. |
| `PortPendantDisk` | A disk patch with a pendant vertex hung at each terminal, the pendant taking the terminal at its port 1, is a disk patch whose terminals are the ports 0 of the pendants. |
