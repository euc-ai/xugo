# certified_separator — certificates for separating sets of ports

A separator round on a port map merges clusters and certifies the result with labels that each vertex checks by reading its own label and the labels behind its four ports (`port_tree_label`'s `port_checks`). The chapter proves the merge rule, the progress of a sparse round, the radius-one certificate of a round and the separator the certified rounds give.

The merge rule sends a cluster with candidates to its least candidate, where being a candidate depends on how the clusters processed before it were merged. `HeavyStarChoice` shows that the rule has exactly one solution: the processing order, descending load with ties broken by increasing name, is well-founded on the finitely many cluster names (`well_founded.HeavierFirstWellFounded`), and the rule at a cluster reads the map only at clusters processed before it, so well-founded recursion gives one map. A merge map sends a cluster with candidates to one of them (`MergeChoosesCandidate`), so every merge map is idempotent (`MergeIdempotent`). [Heavy stars](heavy_star.go)

A heavy star joins connected fibres along its absorbed edges. The centre load pays for the leaf loads because reversing the absorbed darts puts them on the centre boundary. To bound the crossings that survive, `SeparatorProgress` applies quotient sparsity to the fixed centres at each integer load threshold and charges crossings incident with leaves to the absorbed darts. [Progress of a merge round](separator_progress.go)

`SeparatorRound` starts from injective names, so each initial cluster is a single vertex. Its label packs the selected key and the number of crossing ports in base five. A vertex can recover its candidate set from its own name and the names and labels at its four ports. The uniqueness of the merge map then gives uniqueness of the labels. [Certificate of a merge round](separator_round.go)

`ClusterRound` certifies one merge round on top of a certified clustering. A new label is the old label plus A times the code (`num_segment.DigitRowSetCode`) of the table of the vertex's cluster. A row of that table holds a vertex's name and, at each port, the name, key, load and merged key of the vertex behind it (`RowFields`, `TrueRowFields`). The test checks that the residues mod A pass the old test, that the label codes a table holding the vertex's own row and agreeing with the tables behind its ports into the cluster, and that the table has distinct names and is connected through its links; this makes it the cluster's own table (`ClusterTable`), which counts the cluster's load and merge candidates (`TableCounts`, `TableCandidates`). `RoundLabelsRead` gives soundness: a passing labeling leaves the old labels mod A, and its tables read a merge map. `RoundLabelsPass` gives completeness: the labels of the merge map pass, each vertex's label row being its true row (`LabelRowTrue`). The merge map is unique (`HeavyStarChoice`), so exactly one labeling passes, and it is the merge map's labels. [Cluster round](cluster_round.go)

The certified rounds (`CertifiedRounds`), run 4096·b times at a Q with 2a ≤ Q and 4Q ≤ 2^b, give the separator with its parameters written out (`ExplicitSeparator`): unique radius-one certificates whose clusters are connected, keyed by names and of size at most $K = 1025^{4096 b} (4Q + 1)$, with a·cross ≤ #V + K·k wherever the map is sparse at k (the cut, `port_cut`), the scheme read off the invariants the rounds leave (`SchemeFromRounds`). The separator itself (`CertifiedSeparator`) is its corollary at Q = 2a and b = 4Q. The cluster round above codes a whole cluster table into each label, so its alphabet grows with the load cap and its test is not written out. [Certified separator](certified_separator.go), [Cluster round](cluster_round.go) `quantile_separator` certifies the same rounds with a record of fixed width, and `fast_separator` compiles its test to programs.

## Definitions

| Member | Statement |
|---|---|
| `PortMultiplicityDef` | `port_multiplicity`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num |
| `PortLoadDef` | `port_load`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num |
| `PortCandidatesDef` | `port_candidates`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num) → num → (num → bool) |
| `PortMergeDef` | `port_merge`: (num → bool) → (prod(num, num) → prod(num, num)) → (num → num) → num → (num → num) → bool |
| `PortCutDef` | `port_cut`: set(num) → (prod(num, num) → prod(num, num)) → num → num → (num → num) → (num → num) → bool |
| `PortSchemeDef` | `port_scheme`: num → num → num → num → (num → num → (num → num) → (num → num) → (num → num) → bool) → (num → num) → bool |
| `PortRoundsInvariantDef` | `port_rounds_invariant`: set(num) → (prod(num, num) → prod(num, num)) → (num → num) → num → num → num → (num → num) → bool |

## The cut a separator promises ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `PortCutClusters` | The parts of a cut are clusters of the map. |
| `PortCutLeaders` | Each part of a cut holds a vertex named by the part's key, and has at most K vertices. |
| `PortCutCross` | On a k-sparse map, a times the darts a cut crosses is at most #V + K·k. |
| `PortCutOnVertices` | On a port map, names and parts that agree on V cut it together or not at all. |

## Heavy stars ([heavy_star.go](heavy_star.go))

| Member | Statement |
|---|---|
| `MergeChoosesCandidate` | A merge map sends a cluster with candidates to one of its candidates. |
| `MergeIdempotent` | Every merge map is idempotent: port_merge(V, σ, p, Q, f) ⇒ f(f(i)) = f(i). |
| `HeavyStarChoice` | Descending load with increasing cluster name as tie-breaker determines a unique merge map. |

## Progress of a merge round ([separator_progress.go](separator_progress.go))

| Member | Statement |
|---|---|
| `SeparatorProgress` | With loads at most m₀, merging gives connected fibres with loads at most 1025m₀; and wherever the map is sparse at k, with x and y the old and new Q-scaled crossing counts, x + 4096y ≤ 4096x + #V + m₀k, so y < x whenever x > #V + m₀k. |

## Certificate of a merge round ([separator_round.go](separator_round.go))

| Member | Statement |
|---|---|
| `SeparatorRound` | With distinct names below M, one merge round has unique radius-one labels over an alphabet of (M + 2)^4000 letters, and a fixed reader recovers from each passing label the key a merge map gives its vertex's name. |

## Cluster round ([cluster_round.go](cluster_round.go))

| Member | Statement |
|---|---|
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

## Certified separator ([certified_separator.go](certified_separator.go))

| Member | Statement |
|---|---|
| `MergedKeysAreNames` | If every cluster key names a vertex of its cluster, the same holds after a merge. |
| `PortLabelsOnVertices` | Two labelings that agree on V have the same keys, clusters, crossing number and loads. |
| `PortCrossBound` | A labeling crosses at most 4·#V darts. |
| `PortLoadByDarts` | A cluster's load is its size plus Q times the number of darts leaving it. |
| `NameClusters` | Distinct names cluster a port map into single vertices, each of load at most 1 + 4Q. |
| `CertifiedRounds` | After n certified cluster rounds over an alphabet (M + 2)^e, one labeling passes, and its keys satisfy `port_rounds_invariant` at load cap 1025ⁿ(1 + 4Q): its clusters are connected and keyed by names, have load at most 1025ⁿ(1 + 4Q), and Q·cross is at most (4095/4096)ⁿ·4Q·#V + (1 − (4095/4096)ⁿ)·(#V + 1025ⁿ(1 + 4Q)·k) wherever the map is sparse at k. |
| `SchemeFromRounds` | For 2a ≤ Q and 4Q ≤ 2^b, a test and key reader with one passing labeling, whose keys satisfy `port_rounds_invariant` after 4096·b rounds at load cap $1025^{4096 b} (1 + 4Q)$, form the separator scheme of compression factor a with clusters of at most $K = 1025^{4096 b} (4Q + 1)$ vertices. |
| `ExplicitSeparator` | For 2a ≤ Q and 4Q ≤ 2^b, 4096·b certified rounds give unique radius-one certificates whose clusters are connected, keyed by names and of size at most $K = 1025^{4096 b} (4Q + 1)$, with a·cross ≤ #V + K·k wherever the map is sparse at k. |
| `CertifiedSeparator` | For each compression factor a there are fixed K,e giving unique radius-one certificates for injectively named vertices. Clusters are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk. |
| `SchemeClusterPositive` | The cluster bound K of a separator scheme (`port_scheme`) whose name bound M is positive is positive. |
