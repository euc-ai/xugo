# certified_separator — certificates for separating sets of ports

Compile the fields of A82 into key extraction, comparisons, accumulation and tests. Multiply A80 costs by the operation counts. Include decoding, counting and selection via A90. Verify that the local bit table agrees with every integer test.

Follow the [proof route for A58](../../../../erh_card_graph.md#a58) for prerequisites and sources.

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

## Members

| Member | Statement |
|---|---|
| `LocalNames` | [A56](../../../../erh_card_graph.md#a56) With distinct vertex names and a size bound, radius-one checks uniquely certify connected-component data and local subtree totals. — card |
| `HeavyStarChoice` | [A69](../../../../erh_card_graph.md#a69) Descending load with increasing cluster name as tie-breaker determines a unique idempotent merge. Each noncentre joins a heavy neighbour and links between centres are light at both ends. — card |
| `SeparatorProgress` | [A70](../../../../erh_card_graph.md#a70) Under Sparse(k) with loads at most m₀, merging gives loads at most 1025m₀. With x and y the old and new Q-scaled crossing counts, x + 4096y ≤ 4096x + #V + m₀k. — card |
| `SeparatorRound` | [A57](../../../../erh_card_graph.md#a57) A single merge round has unique radius-one labels recording the new key, cluster size, boundary multiplicities and quantile decisions. — card |
| `PanelCertificate` | [A68](../../../../erh_card_graph.md#a68) For a connected patch with b > 0 marked terminals and at most M vertices, disk validity is equivalent to a unique radius-one certificate over an alphabet of size at most (M+b+2)^1000. — card |
| `CertifiedSeparator` | [A30](../../../../erh_card_graph.md#a30) For each compression factor a there are fixed K,e giving unique radius-one certificates for injectively named vertices. Clusters are connected of size at most K and Sparse(k) implies a·cross ≤ #V + Kk. — card |
| `GrowingTables` | [A82](../../../../erh_card_graph.md#a82) Growing separator tables admit explicit contraction and round parameters, representative keys and bounded fields for local tests. — card |
| `FastSeparator` | [A58](../../../../erh_card_graph.md#a58) The second-stage separator, representative key and radius-one check have uniform encodings of width at most B(1000) and evaluation cost at most B(10^100). — card |
