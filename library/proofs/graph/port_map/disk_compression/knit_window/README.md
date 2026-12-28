# knit_window — windows cut from an assembly of records

The chapter holds what a round of the disk compression reads of windows before any catalog is built; `knit_catalog` and `kit_deck` are its readers. Its records and sockets are those of `disk_knit`: a record has a socket, an ordered pair of keys, at each of its four ports, and an assembly places records on the vertices of a port map that joins each dart to one carrying the reversed socket.

A part of an assembly is the set of its vertices with one value of a part function, such as the cluster a separator gives a vertex. The sockets name the parts when the first key of every socket names the part of its record; a dart then leaves its part exactly when the two keys of its socket name different parts. A connected part, cut at the darts that leave it, is a window of records (`disk_window`, `PartWindow`): a connected port map whose stubs, the darts leaving it, are open darts listed once each, whose other darts are joined inside it to darts carrying the reversed socket, no port of which carries the reverse of a stub's socket, and along whose stubs every pair of zero-sum lists lifts to two flows whose total is the area of the lists. When every part has at most K vertices and a leader, a vertex whose name is the part of all of them, the part of each record is listed one-to-one on such a window, which has a stub unless it is the whole assembly (`PartLayouts`).

A descriptor is a part kept by itself: a nonempty set of records with a leader. Descriptors of at most m records of a finite set are finitely many (`SmallSubsetFamilyCount` of `iterate/nat/nat_product`), and the parts of a set T of records named apart are the one way to cut T into disjoint descriptors (`DescriptorDecomposition`).

What whole windows carry, their copies and their sockets, is `knit_catalog`'s; the contraction of a port map over its parts is `port_map/disk_value`'s.

## Definitions

| Member | Statement |
|---|---|
| `DiskWindowDef` | `disk_window`: set(num) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → (num → A) → (A → num → prod(B, B)) → bool |
| `DiskLayoutDef` | `disk_layout`: num → (A → num) → (A → num → prod(B, B)) → (A → num) → (A → num) → (B → num) → set(A) → set(num) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → (num → A) → bool |

## Members

### Windows and descriptors ([descriptor_decomposition.go](descriptor_decomposition.go), [descriptor_window.go](descriptor_window.go), [descriptor_layouts.go](descriptor_layouts.go))

| Member | Statement |
|---|---|
| `DescriptorDecomposition` | The parts of T, the sets of the records of T that share a part, are the one way to cut T into disjoint descriptors, when every descriptor has a leader whose name is the part of each of its records, distinct descriptors hold distinct records, the names are one-to-one on T and every part of T is the record set of a descriptor. |
| `PartWindow` | A connected part of an assembly whose sockets name the parts, cut at the darts leaving it, is a window of records: a connected port map whose stubs, the darts leaving it, are openings listed once each, whose other darts are joined inside it to darts carrying the reversed socket, no port of which carries the reverse of a stub's socket, and along whose stubs every pair of zero-sum lists lifts to two flows whose total is the area of the lists; a dart of the part is a stub exactly when its socket joins two parts. |
| `PartLayouts` | When a connected port map joins the darts of a one-to-one listing of the records T along reversed sockets, the own half of each socket names the part of its record, and the separator has certified the assembly, the names are one-to-one on T, and the listing maps the window of the part of each record, the vertices whose records lie in the part, one-to-one onto the part; the window has at most K vertices and a leader whose name is the part of all of them, is a window of records, and has a stub unless it is the whole assembly. |

### Layouts ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `DiskLayoutNonempty` | A layout has a vertex. |
| `DiskLayoutWindow` | A layout is a window of records. |
| `DiskLayoutListing` | A layout lists the records of its part one-to-one. |
| `DiskLayoutSize` | A layout has at most K vertices. |
| `DiskLayoutLeader` | The records of a layout belong to the part one of them names. |
| `DiskLayoutStub` | A layout that holds no terminal has a stub. |
| `DiskLayoutStubCount` | The stubs of a layout count the ports of its records whose socket's keys lie in two parts. |
