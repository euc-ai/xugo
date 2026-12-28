# disk_value — boundary values of port disks

The boundary value of a port disk is the contraction of its port map with the labels its boundary walk reads from a word (`disk_boundary_value`). The chapter reads a contraction over the states of its port darts, sews and splices disks, joins them at four-port pivots and two-port adapters, and writes the value of a disk with bounded tables, through signed binary digits, as a short sum of bounded disk pieces (`DiskBoundedPieceExpansion`). A bounded function of the first letters of a word is likewise a sum of disk pieces weighted by powers of two (`DiskDigitPieces`), each signed digit a table that a chain of disks reads (`DiskTablePiece`), and a piece is bounded and reads only those letters (`DiskBoundedPieceBound`, `DiskBoundedPieceLocal`). The chapter reads the port maps, walks, disks, contractions and gluing of `port_map`, and the integer bounds of `iterate/int/int_bounds`.

## Definitions

| Member | Statement |
|---|---|
| `DiskBoundaryValueDef` | `disk_boundary_value`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → num → (num → (num → num) → int) → (num → num) → int |
| `DiskBoundedPieceDef` | `disk_bounded_piece`: num → num → num → ((num → num) → int) → bool |
| `DiskTablesWithinDef` | `disk_tables_within`: (num → bool) → num → (num → (num → num) → int) → bool |

## Disks and their boundary values ([port_sewing.go](port_sewing.go), [port_boundary.go](port_boundary.go), [pivot_disk.go](pivot_disk.go), [disk_boundary_value.go](disk_boundary_value.go), [grammar_step_kit_assembly_slab_weights_four_ports.go](grammar_step_kit_assembly_slab_weights_four_ports.go))

| Member | Statement |
|---|---|
| `PortDiskSewing` | Two disks sewn at the last boundary dart of one and the first of the other give a disk along the joined walk. |
| `PortDiskSplice` | A disk sewn into another at a boundary index is a disk along the spliced walk. |
| `PortBoundaryCongruence` | Walks that agree below n have the same boundary. |
| `PortDiskCongruence` | A walk agreeing with an injective disk boundary walk is one too, with the same boundary. |
| `PortBoundaryLabels` | An injective walk labels its i-th dart x(i) and no dart off its boundary. |
| `PivotJoinedWalk` | The left join's walk, spliced at its port l + 2 with a right walk, is the joined walk. |
| `PivotDiskJoin` | Two disjoint disks sewn to ports 1 and 3 of a four-port pivot form a disk under the joined map and walk. |
| `PivotDiskValue` | The joined disk's boundary value is the double sum, over the two joint labels, of the pivot weight times the two children's values. |
| `AdapterDiskJoin` | A two-port adapter sewn to port 0 of a disk gives a disk with the same ports. |
| `AdapterDiskValue` | The boundary value of a disk joined to a two-port adapter with table F is F at x(0) applied to the disk's values. |
| `OneVertexDisk` | A single vertex with its first s ≤ 4 ports marked is a disk under the identity port map. |
| `OneVertexDiskValue` | The one-vertex disk's boundary value is its weight at the padded boundary word. |
| `OneVertexDiskTable` | A one-port vertex realizes any bounded function of its label as the value of a bounded table. |
| `DiskBoundaryValueCongruence` | The boundary value reads the weights on V and the word below n only. |
| `DiskBoundaryValueFourPorts` | A boundary value reads the table of a vertex only at words cut at its four ports: restricting every table to such words does not change it. |
| `DiskBoundaryValueWalkCongruence` | The boundary value of a disk reads its marked walk only at the marked positions. |
| `DiskBoundaryValueSplice` | A spliced disk's boundary value sums, over the seam label, the product of the two sides' values. |
| `BoundaryValueDeadStub` | A boundary value vanishes at a word whose letter at a stub reaches 2^w, where the table of the stub's vertex refuses every labelling reaching 2^w at the stub's port. |
| `BoundaryValueStubMask` | At a word whose letters lie below 2^w, tables masked to labels below 2^h, and below 2^w at the stubs, have over any wider alphabet 2^H the boundary value the tables have over 2^h. |

## Contractions and port states ([port_contraction.go](port_contraction.go), [contraction_parts.go](contraction_parts.go), [contraction_relabel.go](contraction_relabel.go), [port_sewing.go](port_sewing.go))

| Member | Statement |
|---|---|
| `PortStatesMember` | A state on a set of darts is below m on the set and zero off it. |
| `PortStatesFinite` | A finite set of darts carries finitely many states. |
| `PortContractIdentity` | Under the identity pairing, the contraction is the product of the vertex weights at the labels. |
| `PortContractSingleton` | The contraction of one vertex under the identity pairing is its table at the labels of its four ports. |
| `PortContractDisjointUnion` | The contraction of two port maps on disjoint vertex sets, combined, is the product of their contractions. |
| `PortContractSewing` | The contraction of two port maps sewn at an open dart of each sums, over the common label, the products of the two contractions. |
| `PortContractOpenLabels` | A contraction reads its labels only at the open darts. |
| `PortContractOpenCongruence` | A contraction reads each table only at the labellings that agree with the boundary at the open darts of its vertex: tables agreeing there give the same contraction. |
| `PortContractTruncate` | Tables cut to 0 wherever a port label reaches 2^h contract over any wider alphabet 2^H as the tables themselves contract over 2^h. |
| `PortContractBound` | A contraction over the alphabet below 2^h of tables bounded by 2^h is at most 2^(5h·card(V)) in size. |
| `PortContractOpenVanishing` | A contraction vanishes once the table at the vertex of an open dart reads 0 at every labelling that gives the dart its boundary label. |
| `PortContractWiden` | Tables that vanish wherever a port label reaches 2^w contract over any wider alphabet 2^h as they do over 2^w. |
| `PortContractMapCongruence` | A contraction reads its port map on the darts of its vertices only: two maps that agree on those darts have one contraction. |
| `PortContractProduct` | The contraction over a port map that keeps every part of its vertices to itself is the product over the parts of their contractions, each under the map restricted to it. |
| `PortContractParts` | The contraction over a port map factors over a partition of its vertices: it is the sum, over the labellings of the cut darts, the darts joining different parts, that agree across each cut wire, of the product over the parts of their contractions, each part under the map restricted to it and each cut dart reading its label. |
| `PortContractRelabel` | A contraction does not see the names of its vertices: when π is an isomorphism of the port map on V onto that on U, the contraction on V, each vertex v reading the table of π(v) and each open dart the label of its image, is the contraction on U. |
| `PortContractPairSewing` | Sewing two distinct open darts of one port map to each other sums, over the common label of the new pair, the contractions of the old map with both darts carrying that label. |

## Signed digits ([signed_digits.go](signed_digits.go))

| Member | Statement |
|---|---|
| `BinaryExpansion` | A number at most 2^H is the sum of the powers of two at its bits below H + 1. |
| `SgnMulAbs` | An integer is its sign times its absolute value. |
| `SignedDigitExpansion` | An integer of absolute value at most 2^H is a sum of signed binary digits below H + 1. |
| `SignedDigitChoice` | Signed digits can be chosen once for every integer: digits of size at most 1 that expand an integer below H + 1 whenever it is at most 2^H in size. |
| `DyadicProduct` | A finite product of powers of two is two to the sum of the exponents. |
| `DiskBoundedPieceExpansion` | A port disk whose integer vertex tables are bounded by powers of two and whose boundary value is a power of two times R writes R as a short sum of bounded disk pieces, each scaled by a power of two with bounded exponent. |
| `DiskDigitPieces` | A function of the first s letters of a word, at most 2^B in size on the words below 2^w, is a sum of B + 1 bounded disk pieces weighted by the powers of two: its signed digits, each read at the word as a table piece. |

## Bounds on pieces ([piece_bounds.go](piece_bounds.go))

| Member | Statement |
|---|---|
| `DiskBoundedPieceWiden` | A piece with tables bounded by 2^h is a piece at every larger bound 2^H. |
| `DiskBoundedPieceLocal` | A piece reads only the first s letters of a word. |
| `DiskBoundedPieceBound` | A piece with tables bounded by 2^h is at most 2^(15·s·h) in size. |

## Tables as pieces ([table_piece.go](table_piece.go), [tables_within.go](tables_within.go))

| Member | Statement |
|---|---|
| `DiskTableChain` | Once j·w + u ≤ h, every table bounded by 2^h, read on words of j + 1 letters whose first j lie below 2^w and whose last lies below 2^u, is the boundary value of a disk on the vertices 0, …, j with tables bounded by 2^h. |
| `DiskTablePiece` | Every integer table bounded by 2^h, read on words of s ≥ 1 letters below 2^w padded by zeros, is one bounded disk piece once s·w ≤ h. |
| `DiskTablesWithinWiden` | Tables within a width are within every larger one. |
| `IndicatorTableWithin` | Tables within width h on V stay within h on V with a new vertex c, when c takes the indicator of a condition on its labels below 2^h. |
