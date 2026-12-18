# certified_separator — certificates for separating sets of ports

A separator round on a port map merges clusters and certifies the result with labels that each vertex checks by reading its own label and the labels behind its four ports. The chapter proves the merge rule, the progress of a sparse round, and radius-one certificates for a round and for component sizes.

The merge rule sends a cluster with candidates to its least candidate, where being a candidate depends on how the clusters processed before it were merged. `HeavyStarChoice` shows that the rule has exactly one solution: the processing order, descending load with ties broken by increasing name, is well-founded on the finitely many cluster names (`well_founded.HeavierFirstWellFounded`), and the rule at a cluster reads the map only at clusters processed before it, so well-founded recursion gives one map. A merge map sends a cluster with candidates to one of them (`MergeChoosesCandidate`), so every merge map is idempotent (`MergeIdempotent`). [Heavy stars](heavy_star.go)

`LocalNames` builds a radius-one certificate of component sizes. Each component is rooted at its vertex of least name (`simple_graph.ComponentLeastRoot`); the breadth-first distance from the root (`simple_graph.RootedDepth`) gives each vertex a depth and a parent port, the first port one level up, and the subtree totals (`simple_graph.SubtreeTotals`) add up to the size of the component. The five fields — size, root name, depth, parent port and total — pack into one label in base `(M + 2)⁴` (`TreeLabelBound`, `TreeLabelFields`, `TreeLabelOfFields`), and `PortTreeChecks` reads the radius-one checks as conditions on those fields. Some labeling passes the checks (`TreeLabelsExist`), and two that pass are equal (`TreeLabelsUnique`), by induction along the parent ports (`well_founded.ParentInduction`). [Labels and checks](tree_label.go), [Local names](local_names.go), [Existence](local_names_exist.go), [Uniqueness](local_names_unique.go)

A heavy star joins connected fibres along its absorbed edges. The centre load pays for the leaf loads because reversing the absorbed darts puts them on the centre boundary. To bound the crossings that survive, `SeparatorProgress` applies quotient sparsity to the fixed centres at each integer load threshold and charges crossings incident with leaves to the absorbed darts. [Progress of a merge round](separator_progress.go)

`SeparatorRound` starts from injective names, so each initial cluster is a single vertex. Its label packs the selected key and the number of crossing ports in base five. A vertex can recover its candidate set from its own name and the names and labels at its four ports. The uniqueness of the merge map then gives uniqueness of the labels. [Certificate of a merge round](separator_round.go)

The remaining cards cover the certificate of a disk patch (`PanelCertificate`), the separator itself (`CertifiedSeparator`), and the parameters and encodings of the growing tables (`GrowingTables`, `FastSeparator`).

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
| `SeparatorProgress` | Under Sparse(k) with loads at most m₀, merging gives loads at most 1025m₀. The merged fibres are connected. With x and y the old and new Q-scaled crossing counts, x + 4096y ≤ 4096x + #V + m₀k, so y < x whenever x > #V + m₀k. |
| `SeparatorRound` | With distinct names below M, one merge round has unique radius-one labels over an alphabet of (M + 2)^4000 letters, and a fixed reader recovers from each passing label the key a merge map gives its vertex's name. |
| `PanelCertificate` | For a connected patch with b > 0 marked terminals and at most M vertices, disk validity is equivalent to a unique radius-one certificate over an alphabet of size at most (M+b+2)^1000. — card |
| `CertifiedSeparator` | For each compression factor a there are fixed K,e giving unique radius-one certificates for injectively named vertices. Clusters are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk. — card |
| `GrowingTables` | Growing separator tables admit explicit contraction and round parameters, representative keys and bounded fields for local tests. — card |
| `FastSeparator` | The second-stage separator, representative key and radius-one check have uniform encodings of width at most B(1000) and evaluation cost at most B(10^100). — card |
