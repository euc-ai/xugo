# port_map — graphs with cyclically ordered ports

Average over all three-colourings. Each candidate slot occurs with frequency 1/27 and each neighbour list leaves at most one unmatched entry. A75 bounds total length by #S + 54(2·#S+k).

Follow the [proof route for A55](../../../../erh_card_graph.md#a55) for prerequisites and sources.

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

## Members

| Member | Statement |
|---|---|
| `PortProjection` | [A52](../../../../erh_card_graph.md#a52) Projecting a four-port involution to its loopless simple graph preserves reachability and connected components. — card |
| `PortContraction` | [A53](../../../../erh_card_graph.md#a53) Cutting a selected set of port pairs and summing the signed contractions over equal values on both sides recovers the original ordered contraction. — card |
| `ClusterProjection` | [A54](../../../../erh_card_graph.md#a54) The simple quotient of connected clusters has twice as many directed arcs as edges. The crossing port count retains multiplicity and bounds the cluster count minus one in a connected graph. — card |
| `CornerRuns` | [A72](../../../../erh_card_graph.md#a72) Cutting the orbits of rotation after reversal at boundary marks gives each run a root, a distance to the root and a canonical label. — card |
| `PortFlow` | [A71](../../../../erh_card_graph.md#a71) The oriented double area of balanced port lists obeys concatenation and changes sign under reversal with negation. These identities govern disk flows, open lifts and limited closed flows. — card |
| `OpenRouting` | [A28](../../../../erh_card_graph.md#a28) For a connected patch with specified openings, some boundary order admits a linear area-preserving lift of every zero-sum boundary assignment. — card |
| `CornerPotential` | [A81](../../../../erh_card_graph.md#a81) For a connected patch with b > 0 terminals the cyclic differences of run-constant corner potentials are flows. Their kernel consists of constants and their image has dimension one less than the run count. Flow dimension is the inner pair count plus b minus the vertex count. — card |
| `ContractFlow` | [A74](../../../../erh_card_graph.md#a74) For a closed graph with k area tests, the simple adjacency lists of any selected connected clusters inherit at most k tests. — card |
| `DiskEuler` | [A73](../../../../erh_card_graph.md#a73) A connected patch with b > 0 distinct ordered terminals is a disk exactly when runs plus vertices equal inner pairs plus b + 1 and successive boundary marks follow the prescribed order. — card |
| `SlotBound` | [A75](../../../../erh_card_graph.md#a75) For any three-colouring of S the disjoint consecutive neighbour pairs with a red centre and green then blue neighbours number at most 2·#S + k. — card |
| `DiskSparse` | [A55](../../../../erh_card_graph.md#a55) Limited(k) implies Sparse(k). Every connected partition and subset S of its clusters have at most 200(#S+k) directed simple arcs. — card |
