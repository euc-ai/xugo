# tensor_cube — discrete cubes in spectral metric spaces

An expensive scaffold gives the bound immediately. Otherwise A85 anchors the hidden points. Insert finitely many midpoints by A41. Apply A86 on the core. Each translation is injective, and joint midpoint convexity bounds the smoothed core sum by the original full sum. Account for the core fraction and the baseline error.

Follow the [proof route for A22](../../../../erh_card_graph.md#a22) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TensorCubePointsDef` | `tensor_cube_points`: num → num → set(num → num) |
| `CubeRelabelDef` | `cube_relabel`: set(num → real) → ((num → real) → num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) |
| `CubeBoundaryNearDef` | `cube_boundary_near`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → set(site_tensor(complex, num → real)) → real → (site_tensor(complex, num → real) → real) → bool |
| `CubeBoundaryDef` | `cube_boundary`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → set(site_tensor(complex, num → real)) → real → bool |
| `CubePriceDef` | `cube_price`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → bool → bool |
| `CubeNormalizedDef` | `cube_normalized`: set(num → real) → (site_tensor(complex, num → real) → real) → bool |
| `CubeExtendsDef` | `cube_extends`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → (site_tensor(complex, num → real) → real) → bool |
| `CubeScaffoldDef` | `cube_scaffold`: set(num → real) → set(num → real) → num → num → num → set(num → real) → site_tensor(complex, num → real) → (num → (num → real) → num → real) → bool |
| `CubeUpperDef` | `cube_upper`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → set(site_tensor(complex, num → real)) → real → set(num → real) → site_tensor(complex, num → real) → set(site_tensor(complex, num → real)) → real → num → num → num → set(num → real) → site_tensor(complex, num → real) → (num → (num → real) → num → real) → bool |
| `CubeLowerDef` | `cube_lower`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → set(site_tensor(complex, num → real)) → real → set(num → real) → site_tensor(complex, num → real) → set(site_tensor(complex, num → real)) → real → num → num → num → set(num → real) → site_tensor(complex, num → real) → (num → (num → real) → num → real) → bool |
| `CubePositionDef` | `cube_position`: num → (num → (num → real)) → num → (num → num) → (num → real) |
| `CubeShiftDef` | `cube_shift`: (num → num) → num → num → (num → num) |
| `CubeCellDef` | `cube_cell`: num → (num → num) → (num → num) |
| `CubeBeaconDef` | `cube_beacon`: num → (num → real) → (num → real) |
| `CubeDistanceDef` | `cube_distance`: (site_tensor(complex, num → real) → real) → (num → real) → (num → real) → real |
| `CubeExtentDef` | `cube_extent`: num → (num → (num → real)) → real |
| `CubePaddingDef` | `cube_padding`: num → num → (num → num) → set(num → num) |
| `CubePinsDef` | `cube_pins`: num → (num → (num → real)) → num → (num → num) → set(num → real) |
| `CubeRegularDef` | `cube_regular`: set(A) → (A → A → real) → num → (num → (num → real)) → num → num → num → real → (num → A) → ((num → num) → A) → bool |
| `CubeBillDef` | `cube_bill`: (A → A → real) → num → (num → (num → real)) → num → ((num → num) → A) → ((num → num) → num → A) → (num → num) → real |
| `CubeBeaconRadiusDef` | `cube_beacon_radius`: num → (num → (num → real)) → real → num → real |
| `CubeSmoothingDef` | `cube_smoothing`: set(A) → (A → A → real) → num → num → num → num → ((num → num) → A) → (num → num → num) → (num → num) → (num → ((num → num) → A)) → bool |
| `CubeBaselineDef` | `cube_baseline`: num → (num → (num → real)) → num → (site_tensor(complex, num → real) → real) → real |
| `CubeMeshDef` | `cube_mesh`: set(num → real) → set(num → real) → num → (num → (num → real)) → num → num → num → num → num → set(num → real) → site_tensor(complex, num → real) → (num → ((num → real) → num → real)) → ((num → num) → num → real) → bool |
| `CubePotentialErrorDef` | `cube_potential_error`: num → (num → (num → real)) → real → num → real |
| `CubeChordLossDef` | `cube_chord_loss`: num → (num → (num → real)) → real → num → real |
| `CubeAverageBoundDef` | `cube_average_bound`: num → (num → (num → real)) → real → real |

## Members

| Member | Statement |
|---|---|
| `FinitePriceTest` | [A84](../../../../erh_card_graph.md#a84) For a nonzero tile T and a finite test list, enlarge the sites and tests and choose 0 < η ≤ 1/4. Any blocked modular price with wire errors at most η and test prices within η above reference satisfies p(T) ≥ H(T)−1/8. — card |
| `CubeScaffold` | [A85](../../../../erh_card_graph.md#a85) One coarse boundary and neighbourhood serve every refinement. The mesh carries NJ translated tiles and a binary scaffold with bounded support, a lower baseline, pointwise anchor control for cheap modular extensions and a collapsing ordinary extension. — card |
| `DyadicSmoothing` | [A42](../../../../erh_card_graph.md#a42) Halving each axis to unit step gives an explicit tree of translated midpoints. All intermediate maps retain the padded domain and the scaled step bounds. The final map satisfies the step, beacon and far-distance tests. — card |
| `BeaconDisplacement` | [A43](../../../../erh_card_graph.md#a43) One family of beacon chords controls the mean step displacement and the mean squared error of every pairwise distance. Their explicit total bound tends to zero independently of the fine mesh. — card |
| `StencilPrices` | [A86](../../../../erh_card_graph.md#a86) On the same smoothed configuration nonnegative cell errors of mean at most 1/2 control the ordinary upper estimates for the entire test list and the modular lower estimate for the target. — card |
| `OrdinaryCubeUpper` | [A83](../../../../erh_card_graph.md#a83) Every ordinary boundary price in the neighbourhood has a full extension of scaffold cost at most J(β+1). All tests simultaneously satisfy Np(Wₓ) ≤ H(W)+eₓ with nonnegative errors totalling at most NJ. — card |
| `ModularCubeLower` | [A22](../../../../erh_card_graph.md#a22) For the common reference boundary and every refinement, all nearby blocked modular extensions satisfy p(G_N) ≥ J(β+H(T)−1), where G_N multiplies the scaffold and NJ target tiles. — card |
