# port_map — graphs with cyclically ordered ports

A port map on a finite vertex set `V` gives each vertex four ports, the darts `(v, i)` with `i < 4`, and pairs the darts by an involution `σ`; a dart that `σ` fixes is open. The chapter proves the projection of a port map to its simple graph, the contraction along cut pairs, the oriented area of lists, the corner runs, the flows and corner potentials of a patch, the routing of openings the Euler criterion for a disk, and the counting results built on them: the slots a colouring can fill, the tests the clusters of a limited port map inherit, and the sparsity of its quotient.

The port involution reverses each step between distinct vertices, so the simple graph of a port map is symmetric (`PortSimpleSymmetric`). A stationary step becomes an empty walk in the simple graph. These two observations give symmetry of the projected edges and show that the projection preserves reachability and connected components (`PortProjection`).

In the quotient on selected cluster labels, each simple edge gives two directed arcs, and each arc comes from a crossing dart. For the full quotient, steps within a cluster become empty walks, and crossing steps become quotient edges. If the original map is connected and nonempty, a spanning tree of the full quotient bounds the number of labels by the number of crossing darts plus one. The empty map satisfies the same bound. [Cluster projection](projection.go)

Cutting a selected set of port pairs writes a contraction as a finite integer sum over the states of the cut darts. Restrict a full assignment to the cut darts and give it value zero elsewhere. Assignments with a fixed compatible restriction have exactly the cut contraction’s constraints and the same vertex weights. A compatible restriction with no full assignment contributes an empty sum. Regrouping by these fibres recovers the original contraction. [Contraction proof](contraction.go)

The oriented area of two lists is the sum of the skew products x(i)·y(j) − y(i)·x(j) over the pairs of indices i < j. One more index adds the skew product of the new entries with the sums of the earlier ones (`PortAreaSucc`), so by induction on the second block the area of a concatenation is the sum of the areas of the two blocks and a cross term, the determinant of the two blocks' sums (`PortAreaConcat`). The cross term vanishes when the first block is balanced, and reversing a list reindexes the pairs by i ↦ n − 1 − i, which exchanges the two ends of every pair, so reversing and negating a list negates its area (`PortAreaSplit`). [Area proof](area.go)

To identify each corner run, iterate rotation after pairing and halt at boundary darts. The orbits of this map of the finite dart set are the subject of `sets/function_iterate`: a periodic point chosen in each orbit is the same at both ends of any allowed step, which gives one representative for the run, and the first step at which an orbit reaches it is smaller than the number of darts, since a repeated dart would permit a shorter path. [Corner runs proof](corner_runs.go)

A port flow sums to zero over its openings (`PortFlowBoundaryBalance`): summed vertex by vertex its values at all the darts vanish, and off the openings σ pairs the darts with opposite values, so the interior sum is its own negative. [Boundary balance proof](boundary_balance.go)

A connected port map lists any set of its openings in an order along which every zero-sum list of values lifts linearly to a flow taking those values at the openings, the total of two lifts being the area of the two lists (`OpenRouting`). Strong induction on the vertices gives a pairing whose open darts form a disk: a larger patch is cut across a bridge, each side has a disk by induction, and the two disk orders, rotated to end at the bridge darts, are glued there, the area splitting by `PortAreaConcat`. The openings not selected are rotated last and closed one at a time, and the lift adds one routed flow for each elementary zero-sum list. [Routing proof](open_routing.go)

A patch (`port_patch`) is a connected port map with `n > 0` terminals, `b` listing `n` distinct open darts in order. On a patch the cyclic differences of a potential constant on the corner runs form a flow, since the run through a dart continues at the next port after its mate. `CornerPotential` is assembled from `CornerPotentialConstant` (its kernel), `CornerGradientFreedom` (the gradient space, integrated along rotation arcs spanning the run representatives) and `PortFlowFreedom` (the flow space, read off a spanning tree whose other inner pairs are opened and balanced at one terminal). [Corner potential proof](corner_potential.go)

A patch is a disk exactly when it satisfies the Euler count and each rotated terminal runs into the next (`DiskEuler`). Read through a cyclic primitive, the area of two balanced sequences is a pairing (`PortAreaPrimitive`). So the defect of a flow's primitive pairs with any flow to the total area less the boundary area. A weighting orthogonal to every flow comes from a vertex potential (`FlowAnnihilator`); on a disk it corrects the primitive into a potential constant on runs. Comparing the free coordinates of the corner gradients inside the flows (`PortFreedomNested`) turns "every flow is a corner gradient" into the Euler count. [Disk proof](disk_euler.go)

The rows of a finite set S of vertices list their neighbours along finitely many arcs. When the rows inherit k area tests, a colouring has at most 2·#S + k slots, pairs of consecutive positions of a red vertex whose neighbours are green then blue (`SlotBound`): each slot carries a weight, the weights give two lane flows whose total area is the sum of their squares, and the balances and tests are 2·#S + k linear conditions on them, so with more slots a nonzero weighting would have zero area. [Slot proof](slot_bound.go)

The rows of the arcs between selected connected clusters of a port map lift linearly to closed flows of the whole map with the same area (`RowFlowLift`): one crossing dart is chosen for each arc, each cluster cut at its crossings is a connected patch (`PortInternalConnected`) that `OpenRouting` orders and lifts, and the lifts of a row flow paste into a closed flow. A port map limited by k tests then passes them to the rows by transposing through the matrix of the lift (`ContractFlow`). Averaging `SlotBound` over the 3^#S colourings then bounds the quotient arcs by 200(#S + k) (`DiskSparse`). [Inherited tests](contract_flow.go) [Sparsity](disk_sparsity.go)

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

## Members

| Member | Statement |
|---|---|
| `PortMapDart` | A port below 4 at a vertex of V is a dart: σ sends it to a vertex of V at a port below 4, and back. |
| `PortSimpleSymmetric` | The simple graph of a four-port involution is symmetric. |
| `PortProjection` | Projecting a four-port involution to its loopless simple graph preserves reachability and connected components. |
| `PortContraction` | Cutting a selected set of port pairs and summing the signed contractions over equal values on both sides recovers the original ordered contraction. |
| `ClusterProjection` | The quotient on a selected set of cluster labels has twice as many directed arcs as simple edges and at most as many arcs as crossing darts. For a connected port map the number of cluster labels is at most the number of crossing darts plus one. |
| `CornerRuns` | Rotation after pairing, halted at the boundary darts, picks one representative dart for each corner run and gives every dart a height below four times the vertex count: zero at the representative, and one more than the height of its successor elsewhere. |
| `PortAreaSplit` | The oriented area of a concatenation whose first block is balanced is the sum of the areas of the two blocks. Reversing the order and negating both coordinates changes the sign of the area. |
| `OpenRouting` | A connected port map lists any set of its openings in an order along which every zero-sum list of values lifts linearly to a flow taking those values at the openings, and the total of the lifts of two lists is their area. |
| `CornerPotential` | The cyclic differences of run-constant potentials are flows and have the constant potentials as kernel. Their image has one fewer free coordinate than the number of runs. The full flow space has one coordinate for each inner pair left after retaining one per vertex-tree edge and one for each terminal other than the distinguished terminal. |
| `ContractFlow` | For a closed graph with k area tests, the simple adjacency lists of any selected connected clusters inherit at most k tests. |
| `DiskEuler` | A patch with n terminals is a disk exactly when its runs and vertices together number its inner pairs plus n + 1 and each rotated terminal runs into the next terminal. |
| `SlotBound` | When the rows of a finite set S along finitely many arcs inherit k area tests, any red–green–blue colouring has at most 2·#S + k slots: consecutive row positions 2i, 2i + 1 of a red vertex whose neighbours are green then blue. |
| `DiskSparse` | Every selected set S of connected clusters of a port map limited by k tests has at most 200(#S+k) directed simple quotient arcs. |
| `RowFlowLift` | The rows of selected connected clusters of a port map lift linearly to closed flows of the whole map with the same area. |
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

### Corner potentials

| Member | Statement |
|---|---|
| `PortRunStep` | A corner run continues from a dart off the boundary to the next port after its mate. |
| `CornerPotentialConstant` | On a connected port map, a potential constant on the corner runs whose rotation differences all vanish is constant. |
| `CornerGradientFreedom` | The corner gradients of a connected port map with terminals have one free coordinate fewer than there are corner runs. |

### Flows

| Member | Statement |
|---|---|
| `PortFlowTerminalSum` | A flow read along an injective listing of its terminals sums to zero. |
| `BalancedFlowExists` | On a connected port map, values on a set of openings that sum to zero extend to a flow. |
| `PortInternalMap` | The pairs of σ inside a set U of vertices form a port map on U, every other dart fixed. |
| `PortFlowRestrict` | A flow of a pairing μ with openings C is a flow on a subset U of the vertices for a pairing σ and openings D, when every dart over U outside D lies outside C and has the same mate under σ as under μ. |
| `PortInternalSimple` | Restricting the pairing to a set of vertices keeps every simple edge between two of its vertices. |
| `PortInternalConnected` | A set of vertices connected in the simple graph stays connected under the pairing restricted to it. |
| `PortFlowFreedom` | The flows of a connected port map with n terminals have one free coordinate for each inner pair and each terminal, less one for each vertex. |
| `FreeModulePointwiseHom` | A map between free real modules, the target on a finite set, that is additive and homogeneous at every coordinate and vanishes off the target set is a module homomorphism. |
| `FlowAnnihilator` | A weighting of the darts that pairs to zero with every flow comes from a potential c on the vertices: it is c at the vertex of each opening, and across each pair off the openings its difference is the difference of c at the two vertices. |
| `PortFreedomNested` | Of two families P ⊆ Q of functions on the darts, P closed under sums and scalar multiples, with p and q free coordinates, p = q exactly when every member of Q agrees on the darts with a member of P. |

### Arcs and counting

| Member | Statement |
|---|---|
| `PortArcMember` | [Proof](arc_laws.go) A pair of labels is a quotient arc exactly when both are selected, they differ, and some dart crosses from the first cluster to the second. |
| `PortArcsFinite` | The arcs among finitely many selected labels are finitely many. |
| `PortNeighboursFinite` | In a finite set of arcs every vertex has finitely many neighbours. |
| `RealSumTranspose` | [Proof](counting.go) A weighted sum of finite linear forms is the linear form whose coefficients are the weighted column sums. |
| `NatSumMonotone` | A finite sum of natural numbers grows with its summand. |
| `FiniteSubsetOfImage` | A set of values taken on a finite set is finite. |
| `ListingInjective` | A listing of a set by as many positions as it has elements repeats none. |
| `CardProductDependent` | The pairs (x, y) with x in a finite s and y in a finite t(x) number the sum of the sizes of the t(x). |
