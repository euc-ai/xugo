# port_tree_label — spanning-tree labels of a port map, checked at radius one

A labeling of a port map is checked at radius one: every vertex reads its own name and label and, behind its four ports, the reverse ports, the names and the labels (`port_checks`), the names being distinct and below a bound (`port_names`); a vertex passes a test on what it reads at its four ports (`port_passes`), and port i of a vertex labelled x leads one level down when the label behind it is one level deeper and names the reverse port as its parent port (`port_child`). The chapter builds the labels of a spanning tree of each component (`port_tree_test`), which certify the size of the component, and the sums such a tree carries from its leaves to its root.

`LocalNames` builds a radius-one certificate of component sizes. Each component is rooted at its vertex of least name (`simple_graph.ComponentLeastRoot`); the breadth-first distance from the root (`simple_graph.RootedDepth`) gives each vertex a depth and a parent port, the first port one level up, and the subtree totals (`simple_graph.SubtreeTotals`) add up to the size of the component. The five fields — size, root name, depth, parent port and total — pack into one label in base `(M + 2)⁴` (`TreeLabelBound`, `TreeLabelFields`, `TreeLabelOfFields`), and `PortTreeChecks` reads the radius-one checks as conditions on those fields. Some labeling passes the checks, in every base B > M with B ≥ 4 (`TreeLabelsExistAt`, and `TreeLabelsExist` in base (M + 2)⁴), and two that pass are equal (`TreeLabelsUnique`), by induction along the parent ports (`well_founded.ParentInduction`). [Labels and checks](tree_label.go), [Local names](local_names.go), [Existence](exist.go), [Uniqueness](unique.go)

A tree that passes the test also adds along its edges. Totals that add a weight at each vertex to the totals behind the ports leading down are unique (`TreeSumsUnique`), and on a connected map with distinct names a labeling that passes the tree test carries such totals, its one vertex of depth 0 (`TreeRootUnique`) holding the sum of all the weights (`TreeSumsExist`, from `TreeSums` on the tree of parent ports). [Tree sums](exist.go)

## Definitions

| Member | Statement |
|---|---|
| `PortChecksDef` | `port_checks`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num → (num → num) → (num → num) → (num → num) → bool) → (num → num) → bool |
| `PortNamesDef` | `port_names`: (num → bool) → num → (num → num) → bool |
| `PortTreeTestDef` | `port_tree_test`: num → num → num → (num → num) → (num → num) → (num → num) → bool |
| `PortChildDef` | `port_child`: num → num → (num → num) → (num → num) → num → bool |
| `PortPassesDef` | `port_passes`: (num → num → (num → num) → (num → num) → (num → num) → bool) → num → num → (num → num) → (num → num) → (num → num) → bool |

## Readings of the checks and the names ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `PortChecksPasses` | A labeling passes the checks of a test exactly when it labels V below the alphabet bound and every vertex of V passes the test (`port_passes`) on what it reads at its four ports. |
| `PortNamesOnVertices` | Two namings that agree on V are both distinct names below M or neither is. |

## Tree labels ([tree_label.go](tree_label.go))

| Member | Statement |
|---|---|
| `TreeLabelBound` | Five digits below B packed into one label give a number below B⁵. |
| `TreeLabelFields` | The five base-B fields of a packed label are read back by division. |
| `TreeLabelOfFields` | Every number is the packed label of its five base-B fields. |
| `PortTreeChecks` | A labeling passes the tree checks exactly when it vanishes off V, stays below the alphabet on V, and passes the tree test at each vertex with its ports read uncut. |
| `TreeTestPorts` | The tree test at a vertex named a reads the reverse ports and the labels behind only the ports whose far name differs from a, and the far names only by whether they do: two readings of the four ports that agree there pass it together. |

## Local names ([local_names.go](local_names.go), [unique.go](unique.go))

| Member | Statement |
|---|---|
| `LocalNames` | With distinct vertex names below M, a radius-one check over an alphabet of (M + 2)²⁰ letters is passed by exactly one labeling, and one fixed function reads the size of each vertex's component off its label. |
| `TreeLabelsUnique` | Two labelings that pass the radius-one tree checks are equal. |

## Existence of tree labels and tree sums ([exist.go](exist.go))

| Member | Statement |
|---|---|
| `PortChildrenSum` | The totals behind the ports of u that pass the child test add up to the totals of the children of u. |
| `PortNamesCard` | A finite set of vertices with distinct names below M has at most M vertices. |
| `TreeLabelsExistAt` | The spanning-tree labels of a port map with distinct names below M exist in every base B > M with B ≥ 4: some labeling passes the tree checks over B⁵ letters, its lowest field reading the size of each vertex's component. |
| `TreeLabelsExist` | With distinct names below M, some labeling passes the tree checks in base (M + 2)⁴ and records each component's size in its lowest digit. |
| `TreeSums` | A finite parent-pointer tree carries weighted subtree totals; the root's total is the sum of the weights. |
| `TreeRootUnique` | On a connected graph of ports with distinct names, a labeling passing the tree test has at most one vertex of depth 0. |
| `TreeSumsUnique` | Totals that add a weight to the totals behind the ports leading down are unique. |
| `TreeSumsExist` | On a connected map with distinct names, a labeling passing the tree test carries such totals, the depth-0 vertex holding the sum of all weights. |
