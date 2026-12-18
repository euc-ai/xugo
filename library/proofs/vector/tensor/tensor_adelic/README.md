# tensor_adelic — adelic comparison and residue prices

Construct Jᵥ by `ResidueSlope`. The upper estimate follows from Fᵥ(T) ≤ 1. To fix a single residue price, choose the sample using the integral unit tensor and transport it along the residue-field isomorphism.

`HomogeneousAdelicComparison` gives a price of the same comparison that is homogeneous in the sense of `price_average.tensor_price_homogeneous`: its value is multiplied by r when every site is dilated by r.

## Definitions

| Member | Statement |
|---|---|
| `TensorPriceTopologyDef` | `tensor_price_topology`: set(set((site_tensor(complex, num → real) → real))) |

## Members

| Member | Statement |
|---|---|
| `Descent` | Comparison descends from a finite extension, and the local weights above each place sum to its base-field weight. — card |
| `CompactTestProjection` | For a fixed test (K,T,S,λ), projecting the closed relation of local witnesses onto the common price space gives a closed subset. — card |
| `AdelicComparison` | One geometric price on the algebraic numbers works for every number field K, nonzero integral tensor T, finite set of finite places S and λ > 0. Each test admits explicit local samples satisfying the global cost bounds and the finite product inequality. — card |
| `ResiduePrice` | For the price and local samples of `AdelicComparison` a nonzero locally integral tensor T satisfies Pᵥ(T) ≤ H★(T). A nonzero reduction also satisfies Jᵥ(T̄) ≤ Pᵥ(T). — card |
| `HomogeneousAdelicComparison` | The adelic comparison holds for a geometric price that is homogeneous of degree one: dilating every site of a tensor by r > 0 multiplies its price by r. The price satisfies the comparison of `AdelicComparison` as stated there, so it can stand wherever that price does. — card |
