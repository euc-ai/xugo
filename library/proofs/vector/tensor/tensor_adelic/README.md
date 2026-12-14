# tensor_adelic — adelic comparison and residue prices

Construct Jᵥ by A14. The upper estimate follows from Fᵥ(T) ≤ 1. To fix a single residue price, choose the sample using the integral unit tensor and transport it along the residue-field isomorphism.

Follow the [proof route for A07](../../../../erh_card_graph.md#a07) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TensorPriceTopologyDef` | `tensor_price_topology`: set(set((site_tensor(complex, num → real) → real))) |

## Members

| Member | Statement |
|---|---|
| `Descent` | [A05](../../../../erh_card_graph.md#a05) Comparison descends from a finite extension, and the local weights above each place sum to its base-field weight. — card |
| `CompactTestProjection` | [A79](../../../../erh_card_graph.md#a79) For a fixed test (K,T,S,λ), projecting the closed relation of local witnesses onto the common price space gives a closed subset. — card |
| `AdelicComparison` | [A06](../../../../erh_card_graph.md#a06) One geometric price on the algebraic numbers works for every number field K, nonzero integral tensor T, finite set of finite places S and λ > 0. Each test admits explicit local samples satisfying the global cost bounds and the finite product inequality. — card |
| `ResiduePrice` | [A07](../../../../erh_card_graph.md#a07) For the price and local samples of A06 a nonzero locally integral tensor T satisfies Pᵥ(T) ≤ H★(T). A nonzero reduction also satisfies Jᵥ(T̄) ≤ Pᵥ(T). — card |
