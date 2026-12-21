# disk_value — boundary values of port disks

The boundary value of a port disk is the contraction of its port map with the labels its boundary walk reads from a word (`disk_boundary_value`). The chapter reads a contraction over the states of its port darts, sews and splices disks, joins them at four-port pivots and two-port adapters, and writes the value of a disk with bounded tables, through signed binary digits, as a short sum of bounded disk pieces (`DiskBoundedPieceExpansion`). It reads the port maps, walks, disks, contractions and gluing of `port_map`, and the integer bounds of `iterate/int/int_bounds`.

## Definitions

| Member | Statement |
|---|---|
| `DiskBoundaryValueDef` | `disk_boundary_value`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → num → (num → (num → num) → int) → (num → num) → int |
| `DiskBoundedPieceDef` | `disk_bounded_piece`: num → num → num → ((num → num) → int) → bool |

## Disks and their boundary values ([port_sewing.go](port_sewing.go), [port_boundary.go](port_boundary.go), [pivot_disk.go](pivot_disk.go), [disk_boundary_value.go](disk_boundary_value.go))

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
| `DiskBoundaryValueWalkCongruence` | The boundary value of a disk reads its marked walk only at the marked positions. |
| `DiskBoundaryValueSplice` | A spliced disk's boundary value sums, over the seam label, the product of the two sides' values. |

## Contractions and port states ([port_contraction.go](port_contraction.go))

| Member | Statement |
|---|---|
| `PortStatesMember` | A state on a set of darts is below m on the set and zero off it. |
| `PortStatesFinite` | A finite set of darts carries finitely many states. |
| `PortContractIdentity` | Under the identity pairing, the contraction is the product of the vertex weights at the labels. |
| `PortContractDisjointUnion` | The contraction of two port maps on disjoint vertex sets, combined, is the product of their contractions. |
| `PortContractSewing` | The contraction of two port maps sewn at an open dart of each sums, over the common label, the products of the two contractions. |
| `PortContractOpenLabels` | A contraction reads its labels only at the open darts. |
| `PortContractWeightCongruence` | A contraction reads its weights only at the vertices of V. |

## Signed digits ([signed_digits.go](signed_digits.go))

| Member | Statement |
|---|---|
| `BinaryExpansion` | A number at most 2^H is the sum of the powers of two at its bits below H + 1. |
| `SgnMulAbs` | An integer is its sign times its absolute value. |
| `SignedDigitExpansion` | An integer of absolute value at most 2^H is a sum of signed binary digits below H + 1. |
| `DyadicProduct` | A finite product of powers of two is two to the sum of the exponents. |
| `DiskBoundedPieceExpansion` | A port disk whose integer vertex tables are bounded by powers of two and whose boundary value is a power of two times R writes R as a short sum of bounded disk pieces, each scaled by a power of two with bounded exponent. |

## Integer products in the reals ([int_product_bridge.go](int_product_bridge.go))

| Member | Statement |
|---|---|
| `IntProductBridge` | The real image of a finite integer product is the product of the real images. |
