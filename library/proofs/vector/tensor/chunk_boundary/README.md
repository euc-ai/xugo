# chunk_boundary — boundary errors in block simulation

Apply finite generation to the integer weight inequality. Compare the nonzero generator products strictly at every ordinary spectral point and fix a common batch size. Use exact restrictions on batches and a finite list of entry expansions for remainders. Regroup by permutations without splitting chunks. Clear all component and matrix denominators into the external field scalar and bound its conjugates exponentially. The table is chosen before the order and the embedding.

Follow the [proof route for A46](../../../../erh_card_graph.md#a46) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TensorSplitDef` | `tensor_split`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → bool |
| `TensorArchCounterexampleDef` | `tensor_arch_counterexample`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → (site_tensor(complex, num → real) → real) → bool |
| `CubeGridProductDef` | `cube_grid_product`: set(num → real) → site_tensor(complex, num → real) → num → num → set(num → real) → site_tensor(complex, num → real) → (num → (num → real) → num → real) → site_tensor(complex, num → real) |
| `CubeBondDef` | `cube_bond`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → bool |
| `CubePricesSeparatedDef` | `cube_prices_separated`: field_ops(complex) → set(num → real) → (site_tensor(complex, num → real) → real) → set(site_tensor(complex, num → real)) → real → real → real → num → site_tensor(complex, num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → bool |
| `ChunkTableDef` | `chunk_table`: field_ops(complex) → set(num → real) → set(((num → real) → (num → num) → (num → num) → complex)) → real → bool |
| `ChunkLabelDef` | `chunk_label`: num → (num → num) → num → (num → num) → (num → num) |
| `ChunkCoarsensDef` | `chunk_coarsens`: num → (num → num) → (num → num) → bool |
| `ChunkMapsDef` | `chunk_maps`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → site_tensor(complex, num → real) → num → num → (num → num) → set(((num → real) → (num → num) → (num → num) → complex)) → real → real → (((num → real) → num → num) → complex) → bool |
| `ChunkProductDef` | `chunk_product`: (num → site_tensor(complex, num → real)) → num → (num → num) → site_tensor(complex, num → real) → bool |
| `ChunkPlanDef` | `chunk_plan`: num → num → (num → num) → (num → num) → bool |
| `ChunkComparisonDef` | `chunk_comparison`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → (num → bool) → (num → site_tensor(complex, num → real)) → (num → num) → (num → int) → bool |
| `TensorAffordableDef` | `tensor_affordable`: field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → (site_tensor(complex, num → real) → real) → set(set(complex)) → (set(complex) → real) → real → bool |
| `HeightComparisonDef` | `height_comparison`: field_ops(complex) → (site_tensor(complex, num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `DyadicTile` | [A45](../../../../erh_card_graph.md#a45) One split over E works at all infinite places. With r = ⌊m/3⌋ the tile 2ʳT₀^⊗m is divisible by 2ʳ. For fixed rational α > 0 and large m, cheap frequency t ≤ α gives mean log norm at most −100 and t ≥ α gives mean price at most H(T)−100W★. — card |
| `ChunkPriceBudget` | [A87](../../../../erh_card_graph.md#a87) For each normalized ordinary boundary price and refinement, one extension bounds every nonzero closure of length l > 0 and nonnegative total weight by Jl(p(C)+m₀(κ−10)) nearby and Jl(p(C)+m₀M) outside, where κ = β+H(T) and M is uniform. — card |
| `BoundaryComparison` | [A23](../../../../erh_card_graph.md#a23) With the coarse scale fixed there are common integral boundary tensors C,D,Y and m₀ ≥ 1 with H(Y) < H(D) and Dᴶ ≼ G_N^m₀ Cᴶ for every allowed refinement. Matching powers of Y strictly dominate nonzero closures of nonnegative total weight. — card |
| `FiniteChunkMaps` | [A46](../../../../erh_card_graph.md#a46) Every nonnegative-weight product from a finite table of bounded chunks admits at most C exp(εn) terms from a matching power of Y. A single finite integral map table works for all orders, preserving each chunk and its preassigned seeds. — card |
