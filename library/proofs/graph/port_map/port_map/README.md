# port_map — graphs with cyclically ordered ports

A port map on a finite vertex set `V` gives each vertex four ports, the darts `(v, i)` with `i < 4`, and pairs the darts by an involution `σ`; a dart that `σ` fixes is open. The chapter defines the port maps and the constants built on them, and proves the projection of a port map to its simple graph, the contraction along cut pairs, the oriented area of lists, the flows of a port map and their restriction to a set of vertices, the routing of openings, the substitution of disks for windows of a disk patch, and the isomorphisms of port maps, which carry flows, totals, connectedness and disk patches. The corner runs and potentials of a patch and the Euler criterion for a disk are `port_map/disk_euler`, the sparsity of a limited port map's quotient is `port_map/port_sparsity`, and the boundary values of port disks are `port_map/disk_value`.

The port involution reverses each step between distinct vertices, so the simple graph of a port map is symmetric (`PortSimpleSymmetric`). A stationary step becomes an empty walk in the simple graph. These two observations give symmetry of the projected edges and show that the projection preserves reachability and connected components (`PortProjection`).

In the quotient on selected cluster labels, each simple edge gives two directed arcs, and each arc comes from a crossing dart. For the full quotient, steps within a cluster become empty walks, and crossing steps become quotient edges. If the original map is connected and nonempty, a spanning tree of the full quotient bounds the number of labels by the number of crossing darts plus one. The empty map satisfies the same bound. [Cluster projection](projection.go)

Cutting a selected set of port pairs writes a contraction as a finite integer sum over the states of the cut darts. Restrict a full assignment to the cut darts and give it value zero elsewhere. Assignments with a fixed compatible restriction have exactly the cut contraction’s constraints and the same vertex weights. A compatible restriction with no full assignment contributes an empty sum. Regrouping by these fibres recovers the original contraction. [Contraction proof](contraction.go)

The oriented area of two lists is the sum of the skew products x(i)·y(j) − y(i)·x(j) over the pairs of indices i < j. One more index adds the skew product of the new entries with the sums of the earlier ones (`PortAreaSucc`), so by induction on the second block the area of a concatenation is the sum of the areas of the two blocks and a cross term, the determinant of the two blocks' sums (`PortAreaConcat`). The cross term vanishes when the first block is balanced, and reversing a list reindexes the pairs by i ↦ n − 1 − i, which exchanges the two ends of every pair, so reversing and negating a list negates its area (`PortAreaSplit`). [Area proof](area.go)

A port flow sums to zero over its openings (`PortFlowBoundaryBalance`): summed vertex by vertex its values at all the darts vanish, and off the openings σ pairs the darts with opposite values, so the interior sum is its own negative. [Boundary balance proof](boundary_balance.go)

A connected port map lists any set of its openings in an order along which every zero-sum list of values lifts linearly to a flow taking those values at the openings, the total of two lifts being the area of the two lists (`OpenRouting`). Strong induction on the vertices gives a pairing whose open darts form a disk: a larger patch is cut across a bridge, each side has a disk by induction, and the two disk orders, rotated to end at the bridge darts, are glued there (`PortBoundaryConcat`, `PortDiskGlue`), the area splitting by `PortAreaGlue`. The openings not selected are rotated last and closed one at a time, and the lift adds one routed flow for each elementary zero-sum list. [Routing proof](open_routing.go)

A window is a port map with its stubs listed once each among its open darts (`port_window`); a patch is a connected window with a stub (`PortPatchWindow`). A set of vertices of a port map is a window cut at the darts by which it leaves itself, and it lifts along a listing of its stubs when every pair of zero-sum lists is taken there by two flows with the area of the lists for total (`port_lifts`). A connected set of vertices lifts across its cut as a disk would (`WindowCutLift`, from `OpenRouting` on the pairs inside it), and a one-to-one copy of a window lifts as the window does (`PortLiftCopy`). So substituting disks for windows of a disk patch leaves a disk patch with the same terminals (`WindowSubstitution`): flows of the new map restrict to each new window, the old window lifts their values at its cut, and the old disk identity at the pasted flows, split over the kept vertices and the windows (`PortTotalParts`), is the new one. [Window substitution](grammar_substitute_window.go), [Copies](grammar_sound_lift_copy.go)

An isomorphism of port maps maps the vertices one-to-one onto those of the other map and carries each dart with its mate to a dart with its mate (`port_isomorphism`, on the dart map `port_dart_map`). Flows read through it are flows and keep their totals (`PortFlowPullback`, `PortTotalPullback`), its inverse is an isomorphism back (`PortIsomorphismInverse`) and it carries connectedness (`PortIsomorphismConnected`), so a port map isomorphic to a disk patch is a disk patch (`PortDiskIsomorphic`). [Isomorphisms](isomorphism.go)

## Definitions

| Member | Statement |
|---|---|
| `PortDartsDef` | `port_darts`: (num → bool) → (prod(num, num) → bool) |
| `PortMapOnDef` | `port_map_on`: (num → bool) → (prod(num, num) → prod(num, num)) → bool |
| `PortOpenDef` | `port_open`: (num → bool) → (prod(num, num) → prod(num, num)) → (prod(num, num) → bool) |
| `PortStepDef` | `port_step`: (prod(num, num) → prod(num, num)) → num → num → bool |
| `PortSimpleDef` | `port_simple`: (prod(num, num) → prod(num, num)) → num → num → bool |
| `PortClustersDef` | `port_clusters`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → bool |
| `PortCrossDef` | `port_cross`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num |
| `PortArcsDef` | `port_arcs`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → (num → bool) → (prod(num, num) → bool) |
| `PortStatesDef` | `port_states`: (prod(num, num) → bool) → num → ((prod(num, num) → num) → bool) |
| `PortContractDef` | `port_contract`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → (num → num) → int) → (prod(num, num) → num) → int |
| `PortAreaDef` | `port_area`: num → (num → real) → (num → real) → real |
| `PortFlowDef` | `port_flow`: (num → bool) → (prod(num, num) → prod(num, num)) → (prod(num, num) → bool) → (prod(num, num) → real) → bool |
| `PortTotalDef` | `port_total`: (num → bool) → (prod(num, num) → real) → (prod(num, num) → real) → real |
| `PortLimitedDef` | `port_limited`: (num → bool) → (prod(num, num) → prod(num, num)) → num → bool |
| `PortBoundaryDef` | `port_boundary`: num → (num → prod(num, num)) → (prod(num, num) → bool) |
| `PortDiskDef` | `port_disk`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool |
| `PortLiftDef` | `port_lift`: num → (prod(num, num) → num → real) → (num → real) → prod(num, num) → real |
| `PortRotDef` | `port_rot`: prod(num, num) → prod(num, num) |
| `PortRunDef` | `port_run`: (prod(num, num) → prod(num, num)) → (prod(num, num) → bool) → prod(num, num) → prod(num, num) → bool |
| `PortRunsDef` | `port_runs`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → ((prod(num, num) → bool) → bool) |
| `PortSparseDef` | `port_sparse`: (num → bool) → (prod(num, num) → prod(num, num)) → num → bool |
| `PortNeighboursDef` | `port_neighbours`: (prod(num, num) → bool) → num → (num → bool) |
| `PortRowFlowDef` | `port_row_flow`: (num → bool) → (prod(num, num) → bool) → (prod(num, num) → real) → bool |
| `PortRowsDef` | `port_rows`: (num → bool) → (prod(num, num) → bool) → num → (num → num → num) → bool |
| `PortDegreesOfFreedomDef` | `port_degrees_of_freedom`: (num → bool) → ((prod(num, num) → real) → bool) → num → bool |
| `CornerGradientDef` | `corner_gradient`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → (prod(num, num) → real) → bool |
| `PortInternalDef` | `port_internal`: (num → bool) → (prod(num, num) → prod(num, num)) → prod(num, num) → prod(num, num) |
| `PortPatchDef` | `port_patch`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool |
| `PortWindowDef` | `port_window`: (num → bool) → (prod(num, num) → prod(num, num)) → num → (num → prod(num, num)) → bool |
| `PortLiftsDef` | `port_lifts`: (num → bool) → (prod(num, num) → prod(num, num)) → (prod(num, num) → bool) → num → (num → prod(num, num)) → bool |
| `PortDartMapDef` | `port_dart_map`: (num → num) → prod(num, num) → prod(num, num) |
| `PortIsomorphismDef` | `port_isomorphism`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → bool |

## Members

| Member | Statement |
|---|---|
| `PortMapDart` | A port below 4 at a vertex of V is a dart: σ sends it to a vertex of V at a port below 4, and back. |
| `PortSimpleSymmetric` | The simple graph of a four-port involution is symmetric. |
| `PortProjection` | Projecting a four-port involution to its loopless simple graph preserves reachability and connected components. |
| `PortContraction` | Cutting a selected set of port pairs and summing the signed contractions over equal values on both sides recovers the original ordered contraction. |
| `ClusterProjection` | The quotient on a selected set of cluster labels has twice as many directed arcs as simple edges and at most as many arcs as crossing darts. For a connected port map the number of cluster labels is at most the number of crossing darts plus one. |
| `PortAreaSplit` | The oriented area of a concatenation whose first block is balanced is the sum of the areas of the two blocks. Reversing the order and negating both coordinates changes the sign of the area. |
| `OpenRouting` | A connected port map lists any set of its openings in an order along which every zero-sum list of values lifts linearly to a flow taking those values at the openings, and the total of the lifts of two lists is their area. |
| `PortFlowBoundaryBalance` | A port flow sums to zero over its openings. |
| `PortInnerPairCount` | The inner darts of a connected port map come in pairs, and there are at least as many pairs as vertices minus one. |

### Darts and rotation

| Member | Statement |
|---|---|
| `PortDartMember` | A pair is a dart of V exactly when its vertex lies in V and its port is below 4. |
| `PortDartAt` | The pair of a vertex v and a port i is a dart of V exactly when v lies in V and i is below 4. |
| `PortDartsFinite` | Finitely many vertices carry finitely many darts. |
| `PortDartsMonotone` | The darts over a subset of the vertices are darts over the whole set. |
| `PortRotDart` | Rotating a dart to the next port of its vertex gives a dart. |
| `PortInnerMate` | σ exchanges an inner dart, one it does not fix, with a distinct inner dart and sends that one back. |
| `PortSimpleDart` | A vertex u of V is joined to v in the simple graph exactly when some dart at u is paired with a dart at v and the two vertices differ. |
| `PortRotCycle` | Rotation runs through the four ports of a vertex in order and returns from the last to the first. |
| `PortMateOffOpenings` | Off a set of openings, σ pairs the remaining darts among themselves: the mate of a dart off the set is a dart off it, whose mate is the dart again. |
| `PortRotVertex` | Rotation keeps the vertex of a pair and lands on a port below 4. |
| `PortDartSum` | A sum over the darts of finitely many vertices is the sum, over the vertices, of the values at their four ports. |
| `PortDartsUnion` | The darts of a union of vertex sets are the darts of either set. |
| `PortDartsDisjoint` | Disjoint vertex sets have disjoint darts. |
| `PortDartCount` | Finitely many vertices carry four darts each. |
| `PortDartTally` | For finite V, the number of ports below 4 at which a property of the dart holds, summed over the vertices, is the number of darts of V with that property. |
| `PortBoundaryCount` | A boundary walk that runs one-to-one through open darts has at most four positions per vertex. |
| `PortNextDart` | The next dart of a corner run after a dart, the rotation of its mate, is a dart. |
| `PortStepPeriodic` | Rotation after pairing returns every dart to itself. |
| `PortRunEquivalence` | The corner runs are the classes of an equivalence. |
| `PortComponentClosed` | A port map pairs the darts of each component of its simple graph among themselves: the mate of a dart of a component is a dart of that component. |
| `PortMateReachable` | The vertex of a dart of V reaches, in the simple graph, the vertex of its mate when that vertex lies in V. |
| `StubCount` | A window has at most four stubs for each of its vertices. |
| `DartCountByVertex` | The darts of a finite set of vertices that have a property are counted vertex by vertex: at each vertex, the ports below 4 whose dart has the property. |
| `PortMapFinite` | A port map has finitely many vertices. |

### Edges a port map represents

| Member | Statement |
|---|---|
| `PortEdgesRepresented` | Given one representative dart from each inner pair, every edge of the simple graph is the pair of vertices of a representative d and its mate σ(d). |

### Oriented area

| Member | Statement |
|---|---|
| `PortAreaSucc` | One more index adds to the area the skew product of the new entries with the sums of the earlier ones. |
| `PortAreaConcat` | The area of a concatenation is the sum of the areas of its two blocks and a cross term, the determinant of the two blocks' sums. |
| `PortAreaPrimitive` | When x and y sum to zero and q steps by x(i) from each index i to its cyclic successor, the area of x and y is the pairing of y with 2q + x. |
| `PortAreaCongruence` | Two pairs of lists that agree below n have the same oriented area. |
| `PortAreaRotation` | The area of a closed list of vectors does not depend on where the list starts. |
| `PortAreaZeroPadding` | Padding lists with zero entries leaves their oriented area unchanged. |
| `PortAreaDropLast` | Dropping the last entry of a closed list keeps its area. |
| `PortAreaClosedSplit` | The area of a closed list is the sum of the areas of the two runs it splits into. |
| `PortAreaGlue` | Two closed lists whose last entries cancel glue, without those entries, into a closed list whose area is the sum of theirs. |
| `PortTotalUnion` | Over two disjoint finite sets of vertices, the total on the union is the sum of the totals on the two sets. |
| `PortTotalCongruence` | Two pairs of dart functions that agree on the darts of a set of vertices have the same total over it. |
| `PortTotalParts` | A labeling of finitely many vertices splits the total of two dart functions into the total over the vertices labeled outside a set J and the sum, over the labels j of J, of the totals over the vertices labeled j. |

### Walks, disks and joins

| Member | Statement |
|---|---|
| `PortBoundaryMember` | A dart lies on the boundary of a walk exactly when the walk visits it at an index below its length. |
| `PortBoundaryRotation` | Starting an injective walk at another index gives an injective walk on the same darts. |
| `PortDiskRotation` | A disk stays a disk when its boundary walk starts at another index. |
| `PortBoundaryDropLast` | The last dart of an injective walk lies on its boundary, and dropping the walk's last index drops exactly that dart. |
| `PortBoundaryConcat` | Two injective walks with disjoint boundaries concatenate to an injective walk whose boundary is the union of theirs. |
| `PortMapDisjointUnion` | Port maps on disjoint vertex sets combine to a port map on their union. |
| `PortMapPairOpen` | Pairing two open darts of a port map with each other gives a port map. |
| `PortMapJoin` | Two disjoint port maps joined at an open dart of each give a port map on the union. |
| `PortMapJoinValues` | The map joining two port maps on disjoint vertex sets at a dart of each acts as each part's own map on that part's other darts, and swaps the two joined darts. |
| `PortDiskGlue` | Two disks whose boundary walks end at a bridge glue into a disk on the union along the joined walk, once every flow on it restricts to the two disks with opposite values at the bridge. |

### Flows

| Member | Statement |
|---|---|
| `PortFlowTerminalSum` | A flow read along an injective listing of its terminals sums to zero. |
| `BalancedFlowExists` | On a connected port map, values on a set of openings that sum to zero extend to a flow. |
| `PortInternalMap` | The pairs of σ inside a set U of vertices form a port map on U, every other dart fixed. |
| `PortFlowRestrict` | A flow of a pairing μ with openings C is a flow on a subset U of the vertices for a pairing σ and openings D, when every dart over U outside D lies outside C and has the same mate under σ as under μ. |
| `PortFlowSewnRestrict` | A flow of a sewn port map restricts to flows of its two parts. |
| `PortInternalSimple` | Restricting the pairing to a set of vertices keeps every simple edge between two of its vertices. |
| `PortInternalConnected` | A set of vertices connected in the simple graph stays connected under the pairing restricted to it. |
| `PortConnectedAgree` | A pairing that agrees, off a set of open darts, with a pairing whose simple graph is connected on a set of vertices has a connected simple graph on it too. |

### Windows and substitution ([window.go](window.go), [grammar_substitute_window.go](grammar_substitute_window.go))

| Member | Statement |
|---|---|
| `PortPatchWindow` | A patch is a connected window with a stub. |
| `PortBoundaryOpenStub` | A stub among the open darts is a dart of V, at a vertex of V and a port below 4, that σ leaves fixed. |
| `WindowCutLift` | A connected set W of vertices of a port map has a listing of the darts by which it leaves itself along which W, cut there, lifts. |
| `PortLiftCopy` | When π maps W one-to-one onto U, carrying the darts of C to those of D, the pairing σ off C to the pairing τ off D and the list c to the list b, W lifts along c cut at C if U lifts along b cut at D. |
| `WindowSubstitution` | Substituting disks for windows of a disk patch leaves a disk patch with the same terminals: the windows are the vertices with a label in J, none holding a terminal and each lifting, cut at the darts by which it leaves itself, along a listing of them; the new map keeps the other vertices and the pairs among them, puts a disk patch on the vertices of each label in J, and joins that patch's terminals where the old window's listed darts were joined. |

### Maps carried along a map of the vertices ([isomorphism.go](isomorphism.go), [covering.go](covering.go), [socket_transfer.go](socket_transfer.go))

| Member | Statement |
|---|---|
| `PortFlowPullback` | A flow of U read through a map of W into U is a flow of W, once the map carries each dart off the cut of W to a dart off the cut of U, with its mate to the mate. |
| `PortTotalPullback` | Two values on the darts of U read through a one-to-one map of W onto U have over W the total they have over U. |
| `PortIsomorphismInverse` | The inverse of an isomorphism of port maps is an isomorphism back. |
| `PortIsomorphismConnected` | An isomorphism of port maps carries connectedness. |
| `PortDiskIsomorphic` | A port map isomorphic to a disk patch is a disk patch, its stubs carried to the stubs of the patch. |
| `SocketMatchTransfer` | A port map on V that joins the sockets read through a map π of V into U agrees, through π, with a port map on U joining the same sockets, once those are one-to-one on the darts of U: π carries each dart of V with its mate to a dart of U with its mate. |
| `PortCovering` | A map from the vertices of a port map into those of a connected one, carrying each dart with its mate to a dart of the base with its mate, is an isomorphism onto the base once some vertex of the base has at most one vertex above it. |

### Arcs and counting

| Member | Statement |
|---|---|
| `PortArcMember` | [Proof](arc_laws.go) A pair of labels is a quotient arc exactly when both are selected, they differ, and some dart crosses from the first cluster to the second. |
| `PortArcsFinite` | The arcs among finitely many selected labels are finitely many. |
| `PortNeighboursFinite` | In a finite set of arcs every vertex has finitely many neighbours. |
| `RealSumTranspose` | [Proof](counting.go) A weighted sum of finite linear forms is the linear form whose coefficients are the weighted column sums. |
| `FiniteSubsetOfImage` | A set of values taken on a finite set is finite. |
| `ListingInjective` | A listing of a set by as many positions as it has elements repeats none. |
