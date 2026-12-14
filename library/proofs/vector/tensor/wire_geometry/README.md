# wire_geometry — bilinear comparisons and the metric defined by wires

Assume a plane table is missing. Insert a point on xy at distance (xz−yz+xy)/2 from x. Apply the tripod alternatives of G21 to z and w separately. The triangle inequality contradicts the strict four-point violation.

Follow the [proof route for G20](../../../../erh_card_graph.md#g20) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `OccupationCountDef` | `occupation_count`: real → num |
| `CrossingMatricesDef` | `crossing_matrices`: num → num → num → num → bool |
| `WireCrossingDef` | `wire_crossing`: num → (num → num → real) → bool |
| `WireFamilyDef` | `wire_family`: (num → (num → num → real) → bool) → bool |
| `WireFlatDef` | `wire_flat`: (num → (num → num → real) → bool) → bool |
| `MarkedWiresDef` | `marked_wires`: (num → (num → num → real) → bool) → (num → (num → num → real) → (A → num) → bool) → bool |
| `FockWeightDef` | `fock_weight`: set(num) → num |
| `FockSignDef` | `fock_sign`: num → set(num) → int |
| `FockCutDef` | `fock_cut`: num → set(set(num)) |
| `FockEvalDef` | `fock_eval`: (set(num) → int → set(num) → set(num) → int) → set(num) → set(num) → set(num) → int |
| `FockModesDef` | `fock_modes`: (set(num) → int → set(num) → set(num) → int) → bool |
| `FockMinorDef` | `fock_minor`: (set(num) → set(num) → int) → bool |

## Members

| Member | Statement |
|---|---|
| `FermionFactors` | [G18](../../../../erh_card_graph.md#g18) On finite occupation states the Laurent supercommutator and the truncated mode sum recover the signed binomial minor coefficient by coefficient. The two shifted channels factor the identity over the integers. — card |
| `EnergyRates` | [G19](../../../../erh_card_graph.md#g19) For singly occupied levels i+1/2 the cumulative state count D(H) satisfies log D(H)/√H → 2√A, where A is the integral of log(1+exp(−x)) over the positive half-line. — card |
| `ShiftedCrossing` | [G15](../../../../erh_card_graph.md#g15) Two wires with positive input bit rates t and u admit integral decompositions with intermediate bit rates tending to √(t²+u²+δ) and √(t²+u²−δ) whenever ∣δ∣<t²+u². — card |
| `TightSector` | [G21](../../../../erh_card_graph.md#g21) A wire-distance family obeys the squared CAT(0) comparison. If some finite planar table is absent, distances from a segment point to a third point satisfy the tripod equality. — card |
| `WireMetricLaws` | [G16](../../../../erh_card_graph.md#g16) Spectral wire prices obey the shifted crossing inequality. In a closed family admitting segment insertions, squared distance satisfies the quadratic segment bound. — card |
| `ConstrainedKirszbraun` | [G17](../../../../erh_card_graph.md#g17) A marked wire table dominated by a scaled planar distance extends along any finite injection with the same bound and all marked entries preserved. — card |
| `NonTreeFlat` | [G20](../../../../erh_card_graph.md#g20) A wire-distance family with a strict violation of the tree four-point condition realizes every finite Euclidean plane distance table. — card |
