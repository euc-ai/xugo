# certified_separator — certificates for separating sets of ports

A separator round on a port map merges clusters and certifies the result with labels that each vertex checks by reading its own label and the labels behind its four ports. The chapter proves the merge rule, the progress of a sparse round, and radius-one certificates for a round and for component sizes.

The merge rule sends a cluster with candidates to its least candidate, where being a candidate depends on how the clusters processed before it were merged. `HeavyStarChoice` shows that the rule has exactly one solution: the processing order, descending load with ties broken by increasing name, is well-founded on the finitely many cluster names (`well_founded.HeavierFirstWellFounded`), and the rule at a cluster reads the map only at clusters processed before it, so well-founded recursion gives one map. A merge map sends a cluster with candidates to one of them (`MergeChoosesCandidate`), so every merge map is idempotent (`MergeIdempotent`). [Heavy stars](heavy_star.go)

`LocalNames` builds a radius-one certificate of component sizes. Each component is rooted at its vertex of least name (`simple_graph.ComponentLeastRoot`); the breadth-first distance from the root (`simple_graph.RootedDepth`) gives each vertex a depth and a parent port, the first port one level up, and the subtree totals (`simple_graph.SubtreeTotals`) add up to the size of the component. The five fields — size, root name, depth, parent port and total — pack into one label in base `(M + 2)⁴` (`TreeLabelBound`, `TreeLabelFields`, `TreeLabelOfFields`), and `PortTreeChecks` reads the radius-one checks as conditions on those fields. Some labeling passes the checks (`TreeLabelsExist`), and two that pass are equal (`TreeLabelsUnique`), by induction along the parent ports (`well_founded.ParentInduction`). [Labels and checks](tree_label.go), [Local names](local_names.go), [Existence](local_names_exist.go), [Uniqueness](local_names_unique.go)

`PanelCertificate` certifies a disk patch with a radius-one check. Each vertex is named by its panel label, its name plus M times the base-(n + 1) digits of the terminals at its four ports (`PanelNames`), so the darts get distinct codes 4·label(u) + j (`PanelCodes`). A passing label packs a tree label below L, then four dart fields below W, one for each port, each a kind bit, a tag below Γ and a height, then a total (`PanelLabelFields`, `PanelLabelOfFields`, `PanelLabelBound`, `PanelAlphabet`). The checks split into the tree checks on the lowest field and four tests at the plain ports (`PortChecksSplit`, `PanelChecksSplit`, `PanelChecksRead`). The run test asks the dart fields to meet the run conditions, `«run labels»`, at every dart (`PanelRunLabels`). A labeling meeting them exists (`RunLabelsExist`, from the end of the walk from each dart, `PortWalkEnd`) and is unique (`RunLabelsUnique`), and its darts of height 0 are exactly as many as the corner runs (`RunLabelsCount`). The sum test asks each total to add the vertex's Euler weight to the totals one level down the spanning tree, so the totals sum the Euler weights (`TreeSums`, `TreeSumsUnique`, `TreeSumsExist`, `PanelEulerSum`). The root test asks the total at the root, the one vertex of depth 0 (`TreeRootUnique`), to be the Euler count 4|V| + 2(n + 1). The chain test asks the dart after each terminal to name the next terminal (`RunLabelsChain`). The Euler count and the chain make the patch a disk (`disk_euler.DiskEuler`): a passing labeling gives both (`PanelChecksDisk`), a disk carries one (`PanelChecksExist`), and two passing labelings are equal (`PanelChecksUnique`). [Run labels](run_labels.go), [Tree sums](local_names_exist.go), [Encodings](tree_label.go), [Panel certificate](panel_certificate.go)

A heavy star joins connected fibres along its absorbed edges. The centre load pays for the leaf loads because reversing the absorbed darts puts them on the centre boundary. To bound the crossings that survive, `SeparatorProgress` applies quotient sparsity to the fixed centres at each integer load threshold and charges crossings incident with leaves to the absorbed darts. [Progress of a merge round](separator_progress.go)

`SeparatorRound` starts from injective names, so each initial cluster is a single vertex. Its label packs the selected key and the number of crossing ports in base five. A vertex can recover its candidate set from its own name and the names and labels at its four ports. The uniqueness of the merge map then gives uniqueness of the labels. [Certificate of a merge round](separator_round.go)

`ClusterRound` certifies one merge round on top of a certified clustering. A new label is the old label plus A times the code (`num_segment.DigitRowSetCode`) of the table of the vertex's cluster. A row of that table holds a vertex's name and, at each port, the name, key, load and merged key of the vertex behind it (`RowFields`, `TrueRowFields`). The test checks that the residues mod A pass the old test, that the label codes a table holding the vertex's own row and agreeing with the tables behind its ports into the cluster, and that the table has distinct names and is connected through its links; this makes it the cluster's own table (`ClusterTable`), which counts the cluster's load and merge candidates (`TableCounts`, `TableCandidates`). `RoundLabelsRead` gives soundness: a passing labeling leaves the old labels mod A, and its tables read a merge map. `RoundLabelsPass` gives completeness: the labels of the merge map pass, each vertex's label row being its true row (`LabelRowTrue`). The merge map is unique (`HeavyStarChoice`), so exactly one labeling passes, and it is the merge map's labels. [Cluster round](cluster_round.go)

The separator itself (`CertifiedSeparator`) is proved from the certified rounds (`CertifiedRounds`), and the certificate of a disk patch (`PanelCertificate`) from the panel checks; the remaining cards cover the parameters and encodings of the growing tables (`GrowingTables`, `FastSeparator`). [Certified separator](certified_separator.go), [Cluster round](cluster_round.go)

## Definitions

| Member | Statement |
|---|---|
| `PortMultiplicityDef` | `port_multiplicity`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num |
| `PortLoadDef` | `port_load`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num |
| `PortCandidatesDef` | `port_candidates`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num) → num → (num → bool) |
| `PortMergeDef` | `port_merge`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num) → bool |
| `PortChecksDef` | `port_checks`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num → (num → num) → (num → num) → (num → num) → bool) → (num → num) → bool |
| `PortNamesDef` | `port_names`: (num → bool) → num → (num → num) → bool |
| `PortSchemeDef` | `port_scheme`: num → num → num → num → (num → num → (num → num) → (num → num) → (num → num) → bool) → (num → num) → bool |
| `PortTestInputDef` | `port_test_input`: num → num → num → (num → num) → (num → num) → (num → num) → num |
| `PortTreeTestDef` | `port_tree_test`: num → num → num → (num → num) → (num → num) → (num → num) → bool |

## Members

| Member | Statement |
|---|---|
| `TreeLabelFields` | The five base-B fields of a packed label are read back by division. |
| `TreeLabelOfFields` | Every number is the packed label of its five base-B fields. |
| `PortTreeChecks` | A labeling passes the tree checks exactly when it vanishes off V, stays below the alphabet on V, and passes the tree test at each vertex with its ports read uncut. |
| `TreeLabelsUnique` | Two labelings that pass the radius-one tree checks are equal. |
| `TreeLabelBound` | Five digits below B packed into one label give a number below B⁵. |
| `TreeLabelsExist` | With distinct names below M, some labeling passes the tree checks in base (M + 2)⁴ and records each component's size in its lowest digit. |
| `LocalNames` | With distinct vertex names below M, a radius-one check over an alphabet of (M + 2)²⁰ letters is passed by exactly one labeling, and one fixed function reads the size of each vertex's component off its label. |
| `HeavyStarChoice` | Descending load with increasing cluster name as tie-breaker determines a unique merge map. |
| `MergeChoosesCandidate` | A merge map sends a cluster with candidates to one of its candidates. |
| `MergeIdempotent` | Every merge map is idempotent: port_merge(V, σ, p, Q, f) ⇒ f(f(i)) = f(i). |
| `SeparatorProgress` | With loads at most m₀, merging gives connected fibres with loads at most 1025m₀; and wherever the map is sparse at k, with x and y the old and new Q-scaled crossing counts, x + 4096y ≤ 4096x + #V + m₀k, so y < x whenever x > #V + m₀k. |
| `SeparatorRound` | With distinct names below M, one merge round has unique radius-one labels over an alphabet of (M + 2)^4000 letters, and a fixed reader recovers from each passing label the key a merge map gives its vertex's name. |
| `PortWalkEnd` | The walk from a dart by rotation after pairing has exactly one end, its first terminal or else its dart of least code, and a step off the boundary keeps it. |
| `RunLabelsConstant` | Along a corner run, a labeling meeting the run conditions keeps its kind and tag. |
| `RunLabelsDescend` | The heights lead from every dart along its run to a dart of height 0. |
| `RunLabelsZeros` | A dart has height 0 exactly on the boundary or with kind 0 and its own code as tag; no run holds two such darts. |
| `RunLabelsUnique` | Two labelings meeting the run conditions agree on every dart. |
| `RunLabelsCount` | A labeling meeting the run conditions has as many darts of height 0 as there are corner runs. |
| `RunLabelsChain` | The run after a terminal ends at the next terminal exactly when the dart after it has kind 1 and the next index as tag. |
| `RunLabelsExist` | A port map with one-to-one dart codes below A, its terminals among the darts, β one more than the index at each terminal, and n ≤ A carries a labeling meeting the run conditions, with kinds that are bits, tags below A and heights below 4\|V\|. |
| `PortChildrenSum` | The totals behind the ports of u that pass the child test add up to the totals of the children of u. |
| `TreeSums` | A finite parent-pointer tree carries weighted subtree totals; the root's total is the sum of the weights. |
| `TreeSumsUnique` | Totals that add a weight to the totals behind the ports leading down are unique. |
| `TreeSumsExist` | On a connected map with distinct names, a labeling passing the tree test carries such totals, the depth-0 vertex holding the sum of all weights. |
| `PanelNames` | The patch labels are distinct names below M·(n+1)⁴ whose base n+1 digits mark the terminals at each port. |
| `PanelLabelFields` | The fields of a packed panel label are read back by division. |
| `PanelLabelOfFields` | Every number is the panel label of its fields. |
| `PortNamesCard` | A finite set of vertices with distinct names below M has at most M vertices. |
| `TreeRootUnique` | On a connected graph of ports with distinct names, a labeling passing the tree test has at most one vertex of depth 0. |
| `PortChecksSplit` | A radius-one test that adds a port-local condition to the tree test on the lowest field splits into the tree checks, the bound, and the condition at the plain ports. |
| `PanelChecksSplit` | The panel checks split into the tree checks on the lowest fields and the run, chain, sum and root tests at the plain ports. |
| `PanelRunLabels` | The run tests at every port are the run conditions on the dart fields, read dart by dart with the codes and boundary digits. |
| `PanelCodes` | The dart codes 4·label(u)+j are distinct and below 4M(n+1)⁴, and each terminal's digit is its index plus one. |
| `PanelEulerSum` | With as many darts of height 0 as runs, the weights sum to 4\|V\| + 2(n+1) exactly when the disk's Euler count holds. |
| `PanelPatchFacts` | A named patch has its terminals among the darts, a vertex at its first terminal, and positive M and n. |
| `PanelChecksRead` | A labeling passing the panel checks has spanning-tree lowest fields, dart fields meeting the run conditions, totals summing the weights, and passes the root and chain tests. |
| `PanelLabelBound` | A tree label below A, four fields below E and a total below E pack below A·E⁵. |
| `RunLabelsTransfer` | Labelings that agree on the darts meet the run conditions together. |
| `PanelChecksDisk` | A patch whose panel checks some labeling passes is a disk. |
| `PanelChecksUnique` | At most one labeling passes the panel checks. |
| `PanelChecksExist` | A disk carries a labeling that passes the panel checks. |
| `PanelAlphabet` | With P = M+n+2, dart codes and indices fit below P⁶, fields and totals below P¹⁰, and a panel label below P¹⁰⁰⁰. |
| `PanelTreeLabels` | On a patch with names below M, the tree bases B and L are positive, and some labeling passes the tree checks over the panel labels with every vertex reading the number of vertices. |
| `PanelCertificate` | For a connected patch with n > 0 marked terminals and at most M vertices, disk validity is equivalent to a unique radius-one certificate over an alphabet of size at most (M+n+2)^1000. |
| `MergedKeysAreNames` | If every cluster key names a vertex of its cluster, the same holds after a merge. |
| `PortLabelsOnVertices` | Two labelings that agree on V have the same keys, clusters, crossing number and loads. |
| `PortCrossBound` | A labeling crosses at most 4·#V darts. |
| `PortLoadByDarts` | A cluster's load is its size plus Q times the number of darts leaving it. |
| `NameClusters` | Distinct names cluster a port map into single vertices, each of load at most 1 + 4Q. |
| `ClusterTable` | A set of rows holding the rows of a connected cluster is the cluster's table exactly when its names are distinct and it is connected through its links. |
| `TableCounts` | A cluster's table counts its load and its multiplicities. |
| `TableCandidates` | A cluster's table whose rows record the far loads and merged keys reads off its merge candidates. |
| `RowFields` | A row built from a name and port fields reads them back, and is zero from field 17 on. |
| `RowCongruence` | Rows whose port fields agree below 4 are equal. |
| `RowBound` | A row of fields below W lies below W in its first 17 fields and is zero beyond. |
| `LabelAlphabet` | A labeling lies in the indexed functions with alphabet {j < A} exactly when it is below A on V and 0 off V. |
| `PortClusterConnected` | Under a clustering every vertex's cluster is connected. |
| `TrueRowFields` | A vertex's true row records its name and, at each port, the far end's name, key, load and merged key. |
| `LabelRowTrue` | A vertex's label row is its true row once every label reads its vertex's key, a table counting that key's load, and the merge map at that key. |
| `RoundLabelsRead` | Soundness of the cluster-round test: a passing labeling leaves the old labeling mod A, and its tables are the true tables of a merge map. |
| `RoundLabelsPass` | Completeness of the cluster-round test: the labels of a merge map (old label plus A times the code of the cluster's table) pass. |
| `ClusterRound` | A radius-one certified clustering with keys that are member names and loads at most m extends, over an alphabet larger by (M + 2)^c, to a certificate of its merge round. |
| `CertifiedRounds` | After n certified cluster rounds over an alphabet (M + 2)^e, one labeling passes; its clusters are connected and keyed by names, have load at most 1025ⁿ(1 + 4Q), and Q·cross is at most (4095/4096)ⁿ·4Q·#V + (1 − (4095/4096)ⁿ)·(#V + 1025ⁿ(1 + 4Q)·k) wherever the map is sparse at k. |
| `CertifiedSeparator` | For each compression factor a there are fixed K,e giving unique radius-one certificates for injectively named vertices. Clusters are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk. |
| `GrowingTables` | Growing separator tables admit explicit contraction and round parameters, representative keys and bounded fields for local tests. — card |
| `FastSeparator` | The second-stage separator, representative key and radius-one check have uniform encodings of width at most B(1000) and evaluation cost at most B(10^100). — card |
