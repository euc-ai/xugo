# disk_knit — records, knits and their configurations

The chapter holds the vocabulary of the compression half of the disk compression: slabs and batches, records and knits, configurations, and the bundle whose value the rounds follow. A slab is the boundary value of a connected disk on at most K vertices, with s terminals and tables bounded by 2^w, as a function of the word read at the terminals (`DiskSlabDef`, on the disks of `port_map/port_map` and the boundary values of `port_map/disk_value`); a batch is finitely many slabs (`DiskBatchDef`).

A record has a terminal label, 0 for none and i + 1 for terminal i, and at each of its four ports a socket, an ordered pair of keys; the reverse of a socket is the pair in the other order, and a root is a record at the first terminal. An assembly places records on finitely many vertices. The records form a knit (`DiskKnitDef`) when every assembly of them joined dart to dart along reversed sockets by a port map, with at most one root, carries one-to-one sockets and is a disk patch whose terminals are the ports 0 of the records with terminal labels, each terminal carried once. A kit is the records kept for one slab, each with a bit, an exponent, a weight and gate charges besides; the rounds add a heat. A configuration at an input is a set of records whose sockets balance, each socket carried as often as its reverse, with exactly one root, every record at a terminal showing the input bit there.

A bundle lists occurrences, each reading one slab of the batch at its own input bits, under an exterior exponent and a gate, a slope and a limit at each of its coordinates. A row gives each record of each occurrence a multiplicity; it is attached when the socket letters balance and the terminal letters read the inputs (`DiskAttachedDef`), and the bundle is the sum, over the attached rows that the gate accepts, of two to the exterior exponent plus the exponents of the records times the product of their weights (`DiskRecordSumDef`, `DiskBundleDef`). The gate accepts a row when, at every coordinate, the exterior exponent times the slope plus the summed charges is at most the limit.

The sections follow that order. Sockets on the darts of finitely many vertices are joined by a port map exactly when they balance, and by one port map only when they are one-to-one (`SocketPairing`, `SocketPortMap`, `SocketMatchUnique`). So in a knit, records with balanced sockets and at most one root use no record twice, are joined by exactly one port map and carry each terminal once (`KnitAssembly`, `KnitNodup`, `KnitTerminals`), and a balanced multiplicity with at most one root that counts some record has exactly one root (`KnitCountHasRoot`). The attached rows of knits are the tuples of indicators of configurations, one for each occurrence (`AttachedRow`, `AttachedConfiguration`, `AttachedTuple`), so the bundle is the sum over the accepted tuples of configurations (`BundleConfigurations`). Windows copied apart, vertex u of window j as u·N + j, list their records one-to-one and are joined by a port map once the records balance, and windows of a knit's records with at most one root, so copied, are a disk of the knit (`ListedWindowsPortMap`, `ListedWindowsDisk`). A projection of upper records onto a knit, keeping terminal labels and bits and carrying matched sockets to matched sockets, maps each upper configuration one-to-one onto a lower one, and the upper configurations onto all the lower ones when listings lift in exactly one way (`ProjectConfiguration`, `ProjectBijection`). A full record lies above a record and carries at each port the socket below paired with a label; over a configuration joined by its port map, the sets of full records lying one above each record with balanced sockets weigh, in all, the contraction of the tables that total the weights of the full records above a record at given labels (`DeckWeight`, the contraction being that of `port_map/port_map`).

## Definitions

| Member | Statement |
|---|---|
| `DiskSlabDef` | `disk_slab`: num → num → num → ((num → num) → int) → bool |
| `DiskRecordSumDef` | `disk_record_sum`: (num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int |
| `DiskAttachedDef` | `disk_attached`: num → num → (num → num) → (num → num) → (num → num → num → int) → (num → num → num → int) → (num → bool) → (num → num) → (num → num → num) → (num → num → num) → bool |
| `DiskBatchDef` | `disk_batch`: num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool |
| `DiskBundleDef` | `disk_bundle`: num → num → num → num → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → int) → (num → int) → (num → bool) → (num → num) → (num → num → num) → int → real |
| `DiskBalancedDef` | `disk_balanced`: set(A) → (A → num → prod(B, B)) → (A → num) → bool |
| `DiskConfigurationsDef` | `disk_configurations`: set(A) → num → (A → num) → (A → num) → (A → num → prod(B, B)) → (num → num) → set(set(A)) |
| `SocketsJoinedDef` | `sockets_joined`: set(num) → (prod(num, num) → prod(num, num)) → (num → A) → (A → num → prod(B, B)) → bool |
| `KnitAssemblyDef` | `knit_assembly`: set(A) → (A → num) → (A → num → prod(B, B)) → set(num) → (num → A) → (prod(num, num) → prod(num, num)) → bool |
| `KnitDiskDef` | `knit_disk`: num → (A → num) → (A → num → prod(B, B)) → set(num) → (num → A) → (prod(num, num) → prod(num, num)) → bool |
| `DiskKnitDef` | `disk_knit`: set(A) → num → (A → num) → (A → num → prod(B, B)) → bool |
| `SocketLabelDef` | `socket_label`: prod(B, B) → num → prod(prod(B, num), prod(B, num)) |
| `SocketLetterDef` | `socket_letter`: (num → num → prod(B, B)) → (prod(B, B) → num) → num → num → int |
| `TerminalLetterDef` | `terminal_letter`: (num → num) → (num → num) → num → num → int |
| `KnitProjectionDef` | `knit_projection`: set(A) → (A → num) → (A → num) → (A → num → prod(B, B)) → set(C) → (C → num) → (C → num) → (C → num → prod(D, D)) → (A → C) → bool |
| `DiskGateData` | the record `disk_gate_of(size, slope, limit)` |
| `DiskGatePassesDef` | `disk_gate_passes`: disk_gate → int → (num → int) → bool |
| `DiskGateBoundedDef` | `disk_gate_bounded`: num → disk_gate → bool |
| `DiskCoordinateAppendDef` | `disk_coordinate_append`: num → (num → int) → int → num → int |
| `DiskGateAppendDef` | `disk_gate_append`: disk_gate → int → int → disk_gate |
| `DiskAcceptedTuplesDef` | `disk_accepted_tuples`: set(num) → (num → set(set(E))) → (num → E → int) → (num → E → num → int) → disk_gate → int → set(num → set(E)) |
| `DiskBundleSumDef` | `disk_bundle_sum`: set(num) → (num → set(set(E))) → (num → E → int) → (num → set(E) → int) → (num → E → num → int) → disk_gate → int → real |
| `DiskSlabKitData` | the record `disk_slab_kit_of(size, socket, terminal, bit, heat, exponent, weight, charge)` |
| `DiskSlabKitWellDef` | `disk_slab_kit_well`: num → num → num → num → num → disk_slab_kit → bool |
| `DiskLiesOverDef` | `disk_lies_over`: num → set(set(D)) → (D → int) → (D → num → int) → (set(D) → int) → (set(E) → set(D)) → set(set(E)) → (E → int) → (E → num → int) → (E → int) → bool |
| `DiskLiftsDef` | `disk_lifts`: set(D) → (D → A) → (D → num → prod(C, C)) → set(A) → set(set(D)) |
| `DiskWindowAssemblyDef` | `disk_window_assembly`: (A → num → prod(B, B)) → (C → set(num)) → (C → prod(num, num) → prod(num, num)) → (C → num) → (C → num → prod(num, num)) → (C → num → A) → set(C) → set(A) → set(num) → (num → A) → (prod(num, num) → prod(num, num)) → (num → C) → (num → num) → bool |

## Members

### Sockets, records and knits ([socket.go](socket.go), [records.go](records.go), [knit.go](knit.go), [knit_terminals.go](knit_terminals.go), [configuration_sockets.go](configuration_sockets.go))

| Member | Statement |
|---|---|
| `SocketPairing` | A finite family labelled in a set with an involution s can be paired off by an involution of the family that carries every label to its image under s exactly when its labels are balanced, each label carried by as many members as its image. |
| `SocketPortMap` | Sockets on the darts of finitely many vertices, in a set with an involution s, are realized by a port map, each dart joined to one carrying the image socket and an open dart carrying a socket fixed by s, exactly when they are balanced. |
| `SocketMatchUnique` | Two port maps on V that join every dart to one carrying the image socket are equal when the sockets are one-to-one on the darts. |
| `RecordCopies` | Every multiplicity on a finite set of records is the record count of a finite assembly: copies of the records placed on vertices, each record as often as its multiplicity. |
| `RecordDartCount` | In an assembly of records whose record j has m(j) copies, the darts whose record and port satisfy P number the sum over j of m(j) times the ports of record j that satisfy P. |
| `RecordVertexCount` | In an assembly of records whose record j has m(j) copies, the vertices whose record satisfies Q number the sum of m(j) over the records with Q. |
| `RecordCopiesBalanced` | A multiplicity on a finite set of records whose sockets balance, counted with multiplicity, and which has exactly one root is the record count of a finite nonempty assembly whose sockets balance at the darts and which has exactly one root. |
| `KnitAssembly` | In a knit, records placed on a finite nonempty set of vertices with balanced sockets and at most one root use no record twice, and exactly one port map joins their sockets, every dart to one carrying its reversed socket. |
| `KnitNodup` | In a knit, a multiplicity on its finite set of records whose sockets balance, counted with multiplicity, and which has exactly one root uses no record twice. |
| `KnitCountHasRoot` | In a knit, a multiplicity on its finite set of records whose sockets balance, counted with multiplicity, with at most one root and some record counted, has exactly one root and uses no record twice. |
| `KnitTerminals` | In a knit, a multiplicity on its finite set of records whose sockets balance, counted with multiplicity, and which has exactly one root carries each terminal on exactly one copy. |
| `WindowDartSum` | Windows laid out on a finite set of records, window y taken c(y) times, carry the ports of their records with a property as often as the records do counted with multiplicity, a record counted as often as the windows place it. |
| `WindowVertexSum` | Windows laid out on a finite set of records, window y taken c(y) times, have as many vertices whose record satisfies Q as there are records with Q counted with multiplicity, a record counted as often as the windows place it. |
| `ConfigurationSocketsOneToOne` | In a knit on numbered records, the sockets of a configuration, a finite set of records whose sockets balance and which holds exactly one root, are one-to-one on its darts. |
| `ConfigurationSocketsDistinct` | In a knit on numbered records, a record of a configuration carries four distinct sockets at its four ports. |

### Attached rows and the bundle over configurations ([socket_letters.go](socket_letters.go), [letters.go](letters.go), [indicator_row.go](indicator_row.go), [attached_row.go](attached_row.go), [attached_configuration.go](attached_configuration.go), [attached_tuple.go](attached_tuple.go), [configuration_rows.go](configuration_rows.go), [configuration_attached.go](configuration_attached.go), [bundle_configurations.go](bundle_configurations.go))

| Member | Statement |
|---|---|
| `SocketLetters` | With the sockets of r records and their reverses coded one-to-one by letters below 2^W, the letter of a socket counting its copies on a record less the copies of its reverse, a row of multiplicities has every letter balanced exactly when every socket is carried, with multiplicity, as often as its reverse. |
| `TerminalLetters` | With bits below 2 on the records and on the input, the letter 2i + b counting the copies of the records at terminal i with bit b, a row of multiplicities reads the input bits on the terminal letters exactly when each terminal is carried by one copy in all and every record carrying it with a copy shows the input bit. |
| `IndicatorRow` | The row that is the indicator of a set S of records below r weighs, counts and multiplies over the records as S does: a weighted sum over the row is the sum over S, in ℕ and in ℤ, the product of the powers g(j)^m(j) is the product over S, and the row summed over the records with a property counts the members of S with it. |
| `AttachedRow` | For a knit on records below r with bits and input bits below 2, its sockets and their reverses coded one-to-one by letters below 2^W, the socket letters and the terminal letters of a row of multiplicities hold exactly when the row takes each record at most once, its sockets balance, it has one root and every record it takes at a terminal shows the input bit there. |
| `AttachedConfiguration` | The indicator row of a set S of records below r satisfies the socket and terminal letters of a knit exactly when S is a configuration: its sockets balance, it has exactly one root, and every record of S at a terminal shows the input bit there. |
| `AttachedTuple` | For a knit of every slab an occurrence reads, with its letters, every attached row of multiplicities is the tuple of indicators of configurations, one for each occurrence and empty elsewhere. |
| `ConfigurationRows` | For a tuple of sets of records, one for each occurrence, read as rows of indicators, the record sums are the sums over the sets, the products of powers are the products over the sets, and the rows add up to the sizes of the sets. |
| `ConfigurationAttached` | For a knit of every slab an occurrence reads, with its letters, a tuple of configurations, one for each occurrence and empty elsewhere, of at most M records in all is attached through its rows of indicators. |
| `BundleConfigurations` | For a knit of every slab an occurrence reads, with its letters, and a gate whose accepted tuples of configurations take at most M records and an exponent of at least −D, the disk bundle at the gate's coordinates is the bundle sum over the accepted tuples of configurations, one for each occurrence: two to the exterior exponent plus the exponents of their records times the product of their weights. |

### Listings and projections of knits ([project_listed.go](project_listed.go), [project_configuration.go](project_configuration.go), [project_lift.go](project_lift.go), [project_lifted.go](project_lifted.go), [project_bijection.go](project_bijection.go))

| Member | Statement |
|---|---|
| `ListedPortMap` | A set of records listed one-to-one by the vertices of a finite set V has balanced sockets, each socket carried as often as its reverse over the set, exactly when a port map on V joins the sockets of the listing, every dart to one carrying the reversed socket. |
| `ListedCount` | A finite set listed one-to-one by the vertices of V has as many records with a property as V has vertices whose record has it. |
| `ListedWindowsPortMap` | Finitely many finite windows, each listing records one-to-one and no two a common record, copied apart, are finitely many copies listing the records one-to-one, and a port map joins the copies along reversed sockets once the records balance. |
| `ListedWindowsDisk` | Finitely many nonempty finite windows listing records of a knit one-to-one, no two a common record, copied apart, are a disk of the knit once their records balance with at most one root: some port map joins the copies along reversed sockets, an assembly the knit makes a disk. |
| `ProjectJoined` | When a projection carries matched sockets of the upper records to matched sockets and takes the records listed at the vertices of V to the records of a lower listing, a port map on V that joins the upper sockets of the listing joins its lower sockets. |
| `ProjectConfiguration` | A projection of upper records onto the records of a knit, keeping each record's terminal label and bit and carrying matched sockets to matched sockets, maps every configuration of the upper records one-to-one onto a configuration of the lower ones. |
| `ProjectLift` | Under a projection onto a knit, an upper configuration over a lower configuration listed one-to-one by the vertices of V, with a port map σ joining the listing's lower sockets, is read off a lift of the listing along σ: a record of the upper configuration over each listed record, the lift listing that configuration and σ joining its upper sockets too. |
| `LiftedConfiguration` | Under a projection keeping terminal labels and bits, a lift of a listing of a lower configuration T along a port map σ, its records over the listed ones and σ joining its upper sockets, lists an upper configuration over T. |
| `ProjectBijection` | A projection of upper records onto the finitely many records of a knit, keeping terminal labels and bits and carrying matched sockets to matched sockets, maps the upper configurations one-to-one onto the lower configurations when every listing of a lower configuration lifts, along any port map joining its sockets, to exactly one listing of upper records over it whose sockets that port map joins. |

### Full records over a configuration ([deck_lifts.go](deck_lifts.go), [deck_balance.go](deck_balance.go), [deck_contraction.go](deck_contraction.go), [deck_weight.go](deck_weight.go))

| Member | Statement |
|---|---|
| `LiftSections` | Over the points f(v) of vertices told apart by f, the sets of records that lie one above each point are the images of the choices of a record above f(v) at every vertex v, so a sum over such sets with a property, of the product of F over the set, is the sum over the choices whose image has the property of the product of F over the chosen records. |
| `SocketsApart` | When the sockets at the darts of V are one-to-one, the vertices carry distinct records. |
| `LiftBalance` | When σ joins every dart of V to one carrying the reversed socket, the sockets one-to-one on the darts, and each vertex is given a record above its own whose socket at each port is the socket below labelled, the sockets of the chosen records balance exactly when the labels agree along every wire of σ. |
| `ChoiceContraction` | On a port map σ on V, when each vertex chooses a record above its own, each record carrying a label below m at each port and a weight, and the record above an open dart the boundary label of that dart, the sum, over the choices whose labels agree along every wire of σ, of the product of the chosen weights is the contraction of the tables that give, at each vertex and each labelling of its ports, the total weight of the records above the vertex with those labels. |
| `DeckWeight` | When the records of a set S sit at the vertices of V, joined by a port map σ along reversed sockets that are one-to-one on the darts, and each full record lies above a record and carries at each port the socket below labelled below m, the boundary label above the vertex of an open dart, the sum, over the sets of full records lying one above each record of S whose sockets balance, of the product of their weights is the contraction on (V, σ) of the tables giving, at a vertex and labels of its ports, the total weight of the full records above its record with those labels. |

### The vocabulary of knits ([knit_assembly.go](knit_assembly.go), [balance_laws.go](balance_laws.go), [socket_label.go](socket_label.go), [knit_transport.go](knit_transport.go))

| Member | Statement |
|---|---|
| `KnitAssemblyRooted` | Records placed on vertices, joined along reversed sockets by a port map, with exactly one root form an assembly. |
| `KnitAssemblyHasRoot` | Every assembly of a knit has exactly one root. |
| `ListedAssembly` | A finite set of records whose sockets balance, with exactly one root, is listed one-to-one by an assembly of them. |
| `DiskBalancedIndicator` | A set of records balances its sockets exactly when the records it lies in balance theirs at its indicator. |
| `DiskConfigurationsFinite` | A finite set of records has finitely many configurations. |
| `SocketLabelSwap` | Reversing a labelled socket labels the reversed socket. |
| `SocketLabelEq` | Labelled sockets are equal exactly when the sockets and the labels are. |
| `KnitTransport` | A knit carried along a one-to-one map of records onto it, its sockets recoded by a map that commutes with reversal and is one-to-one on the sockets and their reverses, is a knit, and when the knit is finite the map carries its configurations one-to-one onto the old ones. |

### Gates, kits and lying over ([definitions.go](definitions.go), [gate_laws.go](gate_laws.go), [lies_over.go](lies_over.go))

| Member | Statement |
|---|---|
| `DiskGateAppendPasses` | A gate with one more coordinate passes charges exactly when the gate does and the new coordinate's test holds. |
| `DiskAcceptedTuplesAppend` | Appending a coordinate with its charges to a gate adds its one test to the accepted tuples. |
| `DiskSlabKitWellTerminals` | A well kit's slab has terminals, at most A of them. |
| `DiskSlabKitWellKnit` | The records of a well kit form a knit. |
| `DiskSlabKitWellBounds` | Each record of a well kit has a bit, a terminal label at most n, a heat at most K, an exponent and charges at most Z and a weight at most two to the heat plus one times w. |
| `DiskSlabKitWellCounted` | A well kit has at most 2^((v + 1)·w) records of heat at most v. |
| `DiskSlabKitWellSized` | Every configuration of a well kit at an input of bits has at most A records. |
| `DiskLiesOverTransfer` | Configurations lying over sets through a map carry the lying over to sets they are read off one-to-one, when each of these has the exponent, the charges and the weight of its image. |

### Assemblies read off windows ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `DiskWindowAssemblyPortMap` | An assembly read off windows is a port map. |
| `DiskWindowAssemblyRecords` | It places exactly the records it is assembled to. |
| `DiskWindowAssemblyJoined` | Its port map joins the sockets of its records. |
| `DiskWindowAssemblyOneToOne` | Its sockets are one-to-one on the darts. |
| `DiskWindowAssemblyWindows` | Its vertices come from exactly the windows it uses. |
| `DiskWindowAssemblyListing` | The vertices from one window list that window's vertices one-to-one. |
| `DiskWindowAssemblyReading` | A vertex carries the record its window places at its vertex there. |
| `DiskWindowAssemblyInside` | Inside a window the port map is the window's own. |
| `DiskWindowAssemblyStubs` | A dart leaves its window exactly at the window's stubs. |
