# disk_compression — compression under a disk crossing rule

The chapter compresses a circuit under a disk crossing rule. Each round runs the separator and marks the boundary so that each terminal is read once; the record alphabet keeps the patch selector and both copies of every socket; each occurrence is charged by its signed window costs, and their totals are tested with the exterior exponent. Iterating the size and width bounds, with wider tables only at the ends, leaves positive final exponents that vanish modulo two, and the discarded low contributions sum after multiplication by the common exterior factor. The planning steps after `DiskGluing` are laid as cards.

`DiskGluing` handles up to four terminals with one-vertex disks. For larger boundaries it extends the noncrossing thick chords to a triangulation. A shared word records the thin-chord labels, and two row codes carry the endpoint labels of each recursive interval. Sewing the interval disks sums over the common dart label. After reindexing the root sum, the supported pairs of a thin-chord word and a full site-row assignment are in bijection with symmetric labelings. A signed binary expansion of the local tables gives the bounded disk pieces. The proof has its own file so the recursion, the code bounds, and the reduction to bounded tables can be read together.

## Definitions

| Member | Statement |
|---|---|
| `DiskDyadicDef` | `disk_dyadic`: num → real → bool |
| `DiskNearDef` | `disk_near`: num → real → real → real → bool |
| `DiskCrossDef` | `disk_cross`: (num → num) → real |
| `DiskGridDef` | `disk_grid`: num → num → (num → num → num → num → real) → (num → num) → real |
| `DiskCrossingRuleDef` | `disk_crossing_rule`: bool |
| `DiskBoundaryValueDef` | `disk_boundary_value`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → num → (num → (num → num) → int) → (num → num) → int |
| `DiskPieceDef` | `disk_piece`: num → num → num → ((num → num) → int) → bool |
| `PolygonLoadDef` | `polygon_load`: num → (prod(num, num) → num) → num → num |
| `PolygonEnergyDef` | `polygon_energy`: num → (prod(num, num) → num) → num |
| `PolygonValueDef` | `polygon_value`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → (num → num) → real |
| `PolygonStraightDef` | `polygon_straight`: num → num → (prod(num, num) → num) → bool |
| `DiskBoundedPieceDef` | `disk_bounded_piece`: num → num → num → ((num → num) → int) → bool |
| `DiskSlabDef` | `disk_slab`: num → num → num → ((num → num) → int) → bool |
| `DiskRecordsDef` | `disk_records`: num → num → num → (num → bool) → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → bool |
| `DiskRecordSumDef` | `disk_record_sum`: (num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int |
| `DiskAttachedDef` | `disk_attached`: num → num → (num → num) → (num → num) → (num → num → num → int) → (num → num → num → int) → (num → bool) → (num → num) → (num → num → num) → (num → num → num) → bool |
| `PolygonWebDef` | `polygon_web`: num → num → num → (prod(num, num) → num) → (num → num → (num → num) → real) → num → bool |
| `DiskBatchDef` | `disk_batch`: num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool |
| `DiskBundleDef` | `disk_bundle`: num → num → num → num → (num → num) → (num → num) → (num → num → int) → (num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → num → num → int) → (num → int) → (num → int) → (num → bool) → (num → num) → (num → num → num) → int → real |

## Members

| Member | Statement |
|---|---|
| `PolygonUncrossing` | Compile ordered ports on a polygon of 4K sites. A thick crossing has a common expansion for all exterior words with both errors controlled, nonincreasing loads and energy drop at least k. — card |
| `DiskGluing` | [Proof](disk_gluing.go) Each terminal polygon admits an exact sum of small disk contractions with the prescribed terminal order. The total width of thin chords is at most w. |
| `PatchWindows` | One exact dyadic expansion works for every exterior assignment. Its exponents occupy a bounded window and the interior terms use narrow local tables. — card |
| `PlanarPatch` | Under the crossing rule, for fixed K choose M first. For L,H > 2M and sufficiently large w, every nonempty prescribed order of exterior legs has an exact expansion into at most 2^(2w) disks. — card |
| `CompressionGrammar` | One replacement table serves every finite batch of ordered patches, with repeated occurrences indexed separately. The exact weighted sum preserves the exterior exponent, record width and the two end windows. — card |
| `CircuitCompression` | After T rounds the same disk records work for all bundles of at most N B(z) boundary bits. At most N B(z) B(1) records contribute, and the error modulo two after exterior scaling is at most two to the negative of that budget. — card |

### Polygons and triangulations ([triangulation.go](triangulation.go))

| Member | Statement |
|---|---|
| `MaximalAdmissibleExtension` | In a finite set, an admissible set extends to an admissible set of largest size. |
| `MaximalAdmissibleInsert` | A largest admissible set contains every point whose insertion keeps it admissible. |
| `MaximalNoncrossingExtension` | A noncrossing set of chords extends to one to which no chord can be added. |
| `TriangulationApex` | In a maximal noncrossing chord set holding the sides, every chord that is not a side has an apex. |

### Disks and their boundary values ([port_sewing.go](port_sewing.go), [port_boundary.go](port_boundary.go), [pivot_disk.go](pivot_disk.go), [disk_boundary_value.go](disk_boundary_value.go))

| Member | Statement |
|---|---|
| `PortMapDisjointUnion` | Port maps on disjoint vertex sets combine to a port map on their union. |
| `PortMapPairOpen` | Pairing two open darts of a port map with each other gives a port map. |
| `PortMapJoin` | Two disjoint port maps joined at an open dart of each give a port map on the union. |
| `PortFlowSewnRestrict` | A flow of a sewn port map restricts to flows of its two parts. |
| `PortDiskSewing` | Two disks sewn at the last boundary dart of one and the first of the other give a disk along the joined walk. |
| `PortDiskSplice` | A disk sewn into another at a boundary index is a disk along the spliced walk. |
| `PortBoundaryMember` | A dart lies on the boundary of a walk exactly when the walk visits it at an index below its length. |
| `PortBoundaryRotation` | Starting an injective walk at another index gives an injective walk on the same darts. |
| `PortDiskRotation` | A disk stays a disk when its boundary walk starts at another index. |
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

### Contractions and port states ([port_contraction.go](port_contraction.go), [boundary_area.go](boundary_area.go))

| Member | Statement |
|---|---|
| `PortContractIdentity` | Under the identity pairing, the contraction is the product of the vertex weights at the labels. |
| `PortStatesMember` | A state on a set of darts is below m on the set and zero off it. |
| `PortStatesFinite` | A finite set of darts carries finitely many states. |
| `PortDartsUnion` | The darts of a union of vertex sets are the darts of either set. |
| `PortDartsDisjoint` | Disjoint vertex sets have disjoint darts. |
| `PortContractDisjointUnion` | The contraction of two port maps on disjoint vertex sets, combined, is the product of their contractions. |
| `PortContractSewing` | The contraction of two port maps sewn at an open dart of each sums, over the common label, the products of the two contractions. |
| `PortContractOpenLabels` | A contraction reads its labels only at the open darts. |
| `PortContractWeightCongruence` | A contraction reads its weights only at the vertices of V. |
| `PortAreaCongruence` | Two pairs of lists that agree below n have the same oriented area. |
| `PortAreaZeroPadding` | Padding lists with zero entries leaves their oriented area unchanged. |
| `PortAreaSewing` | Sewing two closed walks at a cancelling pair of vectors adds their areas. |
| `PortAreaRotation` | The area of a closed list of vectors does not depend on where the list starts. |

### Assignments, codes and digits ([assignments.go](assignments.go), [signed_digits.go](signed_digits.go))

| Member | Statement |
|---|---|
| `IndexedFunctionsDisjointUnion` | Assignments on a disjoint union are the gluings of assignments on the parts. |
| `AssignmentSumFactors` | A sum over assignments on S ∪ T of f(y\|S)·g(y\|T) is the product of the two sums. |
| `AssignmentSumInsert` | A sum over assignments on insert(a, K) sums, over the values at a, the sums over assignments on K. |
| `AssignmentSumAtPivot` | A sum over assignments around a pivot whose terms factor is the sum over the pivot's values of the factored sums. |
| `BoundedAssignmentsCode` | The assignments with values below 2^u(j) are listed without repetition by the numbers below 2^Σu. |
| `PackedTripleCode` | The triples below 2^a, 2^b, 2^c are listed without repetition by the numbers below 2^(a+b+c). |
| `PackedTripleCodec` | The codes below 2^(T + M + M) and the triples below 2^T, 2^M, 2^M have a decoding and an encoding inverse to each other. |
| `IndexedFunctionsRow` | An assignment on D×D restricts, at a row, to an assignment on D. |
| `IndexedFunctionsFromRows` | Assignments on D, one per row, assemble into an assignment on D×D. |
| `IndexedFunctionsMono` | Widening each carrier widens the assignments with values in the carriers. |
| `EqNormalizeOnIff` | A function taking the value c off S agrees with f on S exactly when it is f normalized to c off S. |
| `OpenIntervalPivot` | A pivot splits an open interval into itself and two finite disjoint open intervals. |
| `IntervalLengthInduction` | Induction on the length r − l of a pair of numbers. |
| `BinaryExpansion` | A number at most 2^H is the sum of the powers of two at its bits below H + 1. |
| `SgnMulAbs` | An integer is its sign times its absolute value. |
| `SignedDigitExpansion` | An integer of absolute value at most 2^H is a sum of signed binary digits below H + 1. |
| `DyadicProduct` | A finite product of powers of two is two to the sum of the exponents. |

### Integer sums, products and kernels ([integer_bounds.go](integer_bounds.go), [integer_products.go](integer_products.go), [fibre_sums.go](fibre_sums.go))

| Member | Statement |
|---|---|
| `IntSumAbsBound` | A finite integer sum is at most the number of terms times a common bound on their absolute values. |
| `IntSumAbsDominated` | A finite integer sum is at most, in absolute value, the sum of bounds on its terms' absolute values. |
| `IntSumWeightedBound` | A weighted sum of integers bounded by B is at most the total absolute weight times B. |
| `IntSumCompositionBound` | Composing a row of absolute weight ≤ M with a kernel whose rows have absolute weight ≤ K gives a row of weight ≤ M·K. |
| `IntSumRowColumnExchange` | Pairing a row with a kernel applied to a column is pairing the composite row with the column. |
| `IntSumNestingReversed` | Three nested weighted integer sums can be taken in the reverse order. |
| `IntSumCrossProduct` | A sum over a product set of a function of the first coordinate times a function of the second is the product of the two sums. |
| `IntSumDyadicBound` | 2^m integers at most 2^h in absolute value have a sum, and a sum of absolute values, at most 2^(m + h). |
| `IntProductAbsBound` | A finite integer product of factors bounded by a nonnegative B is at most B to the number of factors. |
| `IntProductBridge` | The real image of a finite integer product is the product of the real images. |
| `IntProductPivotSplit` | The product over a pivot added to two disjoint finite sets is its factor times the two products. |
| `IntProductDyadicBound` | Integers at most 2^a and 2^b in absolute value have a product at most 2^(a + b). |
| `IntTripleProductBound` | Integers at most 2^a, 2^b and 2^c in absolute value have a product at most 2^(a + b + c). |
| `IntProductZero` | A finite integer product with a zero factor is zero. |
| `IntProductMasked` | A finite product of factors masked by P is the product of the factors, masked by whether every point passes P. |
| `IntProductJointMask` | A product of factors masked by P times a product of indicators of Q is the product of the factors, masked by P holding on all of I and Q on all of J. |
| `BoundedAssignmentsSize` | The assignments below 2^u(i) on a finite set number two to the total width. |
| `RowKernelProductBound` | Two kernels on the labels below 2^h, with rows of absolute sum at most 2^A and 2^B, compose to rows of absolute sum at most 2^(A + B). |
| `RowKernelProductApply` | Applying the composite of two kernels to a column is applying the second and then the first. |
| `RowKernelApply` | A kernel with rows of absolute sum at most 2^A, applied to a column bounded by 2^B, gives entries bounded by 2^(A + B). |
| `RowKernelIdentityBound` | The identity kernel on the labels below 2^h has rows of absolute sum one. |
| `RowKernelIdentityApply` | The identity kernel applied to a column at a label z reads the column at z. |
| `PacketKernelFold` | 2^m bounded packets with labels below 2^h form a kernel with entries at most 2^(m + A), which folds U and V to the sum over the packets. |
| `InjectivePacketRowFold` | Bounded packets placed one-to-one at their labels form a row of total weight at most 2^(m + A + D), which folds U to the sum over the packets. |
| `IntervalRecurrenceBound` | Values on intervals that obey a binary recurrence with bounded coefficients over 2^M choices are at most 2^((A + M)(b − a − 1)). |
| `IntSumFibreFold` | Summing over N the fibre sums of U along p, each weighted by V, is summing U weighted by V after p. |
| `IntSumFibreFoldPair` | Folding U and V against the double fibre sums of C along p and q gives the sum of C weighted by U after p and V after q. |
| `IntSumInjectiveFibresAbs` | Along a map one-to-one on S, the absolute values of the fibre sums of U add up to the sum of the absolute values of U. |
| `IntSumReindex` | An integer sum reindexed along a map one-to-one on S with image T is unchanged. |
| `IntSumSupportReindex` | A double integer sum over X × Y that vanishes off S is the sum of g over T, when f carries S one-to-one onto T and the summand is g after f on S. |
