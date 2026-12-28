# knit_catalog — the knit of a catalog of alternative windows

The chapter proves what a round of the disk compression reads of the knit of a catalog. It starts from a knit of old records, in the sense of `disk_knit`, and finitely many descriptors, each a set of old records laid out one-to-one on a window whose darts off the stubs are joined along reversed sockets, the windows and descriptors of `knit_window`. A catalog gives every descriptor finitely many alternatives: new windows, nonempty and connected, with as many stubs as the descriptor's window and the same sockets at them, as many roots, and the same terminal labels and bits. A tag is a descriptor with one of its alternatives, and the vertices of the windows of the tags are the new records. Which alternatives a round takes, with their values and bounds, is the subject of `catalog_round`; here they are any windows with these properties.

The new records balance exactly when the old records they cover do, and the two have as many roots (`CatalogBalance`, on `WindowDartSum` and `WindowVertexSum` of `disk_knit`; read at the tags, `CatalogTagsBalance` and `CatalogPlacementBalance`), and finitely many descriptors have finitely many tags and records (`CatalogRecordsFinite`). A configuration of the new records is made of whole windows of distinct tags whose descriptors hold disjoint old records, and the old records it covers balance with one root (`CatalogBackBalance`) and form a configuration of the old knit (`CatalogBack`). The configurations over an old configuration T are exactly the expansions of the choices of one alternative for every part of T, one configuration for each choice, when the parts are the one way to cut T into disjoint descriptors (`CatalogExpand`, `CatalogConfigurations`).

The records of whole windows assemble only as whole windows: a multiplicity on them whose sockets balance takes one value on each window (`SocketCopies`, `WindowCopies`). Whole windows carry each socket as often as its reverse exactly when their stubs do (`WindowBalance`), and carry one-to-one sockets once their stubs do (`WindowSocketsDistinct`). The weight of an assembly cut into windows is `kit_deck`'s.

The new records form a knit when each tag keeps its descriptor's window, or both windows are terminal-free and the new one is a disk patch on the same stubs, provided each socket off the stubs of a new window is carried by one port of one new record, no port of a descriptor's window carries the reverse of one of its stub sockets, which then holds of the new windows too (`CatalogUnreversed`), and a descriptor's window lifts zero-sum lists along its stubs (`CatalogSound`). Windows copied apart are wired inside as the windows are and leave them at the copies of their stubs (`CopyWindowDarts`, `CopyWindowWires`); replacing windows of a disk patch by disks with as many stubs leaves a disk patch (`CopySubstitution`); windows copied apart list their records one-to-one and are joined by a port map once the records balance (`ListedWindowsPortMap` of `disk_knit`), so the old and the new windows of a list of tags, copied apart, are disks (`ListedWindowsDisk` of `disk_knit`, `ListedCatalogDisk`), and an assembly of new records places each record once (`CatalogAssembly`, on `KnitCountHasRoot` of `disk_knit`).

## Definitions

| Member | Statement |
|---|---|
| `DiskCatalogTagsDef` | `disk_catalog_tags`: set(C) → (C → disk_alternatives(B)) → set(prod(C, num)) |
| `DiskCatalogRecordsDef` | `disk_catalog_records`: set(C) → (C → disk_alternatives(B)) → set(prod(prod(C, num), num)) |
| `DiskCatalogDef` | `disk_catalog`: (A → num) → (A → num) → (A → num → prod(B, B)) → set(C) → (C → set(num)) → (C → num) → (C → num → prod(num, num)) → (C → num → A) → (C → disk_alternatives(B)) → bool |

## Members

### Whole windows ([whole_window_sockets.go](whole_window_sockets.go))

| Member | Statement |
|---|---|
| `SocketCopies` | A multiplicity on records whose sockets balance takes one value at two records whose ports carry reversed sockets, each carried at that port of that record only. |
| `WindowCopies` | The records of whole windows assemble only as whole windows: a multiplicity on the records whose sockets balance takes one value on each window, the windows being connected port maps with distinct open stubs and every dart off the stubs carrying a socket that no other port of a record carries. |
| `WindowBalance` | Whole windows, window x taken c(x) times, each joining every dart that is no stub to one carrying the reversed socket, carry each socket as often as its reverse exactly when their stubs do. |
| `WindowSocketsDistinct` | The records of whole windows carry one-to-one sockets once their stubs do, a dart off the stubs carrying a socket that no other port carries: two ports of records carrying one socket are one port of one record. |

### The knit of a catalog ([catalog_balance.go](catalog_balance.go), [catalog_tags_balance.go](catalog_tags_balance.go), [catalog_placement_balance.go](catalog_placement_balance.go), [catalog_finite.go](catalog_finite.go), [catalog_back.go](catalog_back.go), [catalog_expand.go](catalog_expand.go), [catalog_configurations.go](catalog_configurations.go), [sound_assembly.go](sound_assembly.go), [sound_copy_darts.go](sound_copy_darts.go), [sound_copy_wires.go](sound_copy_wires.go), [catalog_unreversed.go](catalog_unreversed.go), [sound_copy_substitution.go](sound_copy_substitution.go), [sound_listed_catalog.go](sound_listed_catalog.go), [sound_catalog.go](sound_catalog.go))

| Member | Statement |
|---|---|
| `CatalogBalance` | When each window is laid out once on the old records and once as new records, each layout pairing its darts off the stubs along reversed sockets, the stubs of the two layouts carrying the same sockets and the two layouts the same number of roots, then, window y taken c(y) times, the new records balance exactly when the old records balance, counted as often as the windows place them, and the two have as many roots. |
| `CatalogTagsBalance` | Taking the window of each tag w c(w) times, the new records balance exactly when the old records the windows place do, and have as many roots. |
| `CatalogPlacementBalance` | When the windows of a set W of tags place each old record of Q once and no other, the records of W balance exactly when Q does, and have as many roots. |
| `CatalogRecordsFinite` | Finitely many descriptors whose alternatives have finite windows have finitely many tags and records. |
| `CatalogBackBalance` | A set of new records of a catalog that balances with one root takes whole windows of distinct tags whose descriptors hold disjoint sets of old records, and the old records it covers balance and have one root. |
| `CatalogBack` | A configuration of the new knit of a catalog, whose records are the vertices of the windows of the tags, a tag being a descriptor with one of its alternatives, is made of whole windows of distinct tags whose descriptors hold disjoint sets of old records, and the old records it covers form a configuration of the old knit. |
| `CatalogExpand` | One alternative chosen for every part of an old configuration T, cut into disjoint parts whose union is T, gives a new configuration over T: the records of the chosen windows balance, have one root and show the input bits, and the old records they cover are T. |
| `CatalogConfigurations` | The configurations of the new knit over an old configuration T are exactly the expansions of the choices of one alternative for every part of T, one configuration for each choice, when the parts are the one way to cut T into disjoint descriptors. |
| `CatalogAssembly` | Over a finite knit of old records and finitely many descriptors, each laying a nonempty window out on old records with its darts off the stubs joined along reversed sockets, an assembly of the new records of a catalog places each record once, and the records it places balance and have one root. |
| `CopyWindowDarts` | Windows copied apart, vertex u of window j as u·N + j, are read back off the copies: a number is a copy exactly when its remainder by N names a window holding its quotient, division by N maps the copy of a window one-to-one onto the window, and the darts of the copy of a window are the copies of the window's darts. |
| `CopyWindowWires` | Windows copied apart, under a port map whose sockets are one-to-one and reversed along each of its pairs, are wired inside as the windows are and leave each window exactly at the copies of its stubs, once the sockets of a window reverse along its own pairs off its stubs and no port of a window carries the reverse of one of its stub sockets. |
| `CatalogUnreversed` | No port of a new window of a catalog carries the reverse of one of its stub sockets, when no port of a descriptor's window carries the reverse of one of the descriptor's stub sockets. |
| `CopySubstitution` | When old windows copied apart form a disk patch whose terminals avoid the windows to be replaced, the new windows are the old ones elsewhere and disks with as many stubs where replaced, each copy is wired inside as its windows are and leaves them exactly at the copies of their stubs, the new copy joins the copies of two new stubs where the old copy joins those of the old stubs, and a replaced old window lifts zero-sum lists along its stubs, the new copy is a disk patch with the same terminals. |
| `ListedCatalogDisk` | For descriptors and a catalog as `CatalogSound` takes them, the new windows of a list of distinct tags whose descriptors hold disjoint sets of old records, copied apart, are a disk of the new knit once the old records of the tags balance with at most one root and the new records of the tags balance: some port map joins the copies along reversed sockets, an assembly the new knit makes a disk. |
| `CatalogSound` | Over a finite knit and finitely many descriptors, each laying a window of records out one-to-one on old records (a nonempty connected port map with distinct open stubs, its darts off the stubs joined along reversed sockets, no port of it carrying the reverse of a stub socket, lifting zero-sum lists along its stubs), the records of a catalog form a knit when each alternative keeps its descriptor's window with its terminal labels, or both windows are terminal-free and the new one is a disk patch on its stubs. |

### Catalogs ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `DiskCatalogWindows` | The alternatives of a catalog are nonempty connected windows with the descriptor's number of stubs. |
| `DiskCatalogJoined` | The records of an alternative are joined along its port map off its stubs. |
| `DiskCatalogUnique` | A socket of an alternative off its stubs is carried by one port of one new record. |
| `DiskCatalogStubs` | At its stubs an alternative carries the descriptor's sockets. |
| `DiskCatalogRoots` | An alternative has as many roots as its descriptor. |
| `DiskCatalogTerminals` | An alternative carries its descriptor's terminals with their bits. |
