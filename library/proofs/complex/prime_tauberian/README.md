# prime_tauberian — Newman’s Tauberian argument for prime sums

Check the p^(1−s) normalization of the Frobenius series. Apply the centered series argument and the two monotone block estimates at integer cutoffs, then replace x by its integer part.

Follow the [proof route for H19](../../../erh_card_graph.md#h19) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TauberianSumDef` | `tauberian_sum`: (num → real) → real → real |
| `TauberianCenterDef` | `tauberian_center`: (num → real) → real → num → real |
| `TauberianExtensionDef` | `tauberian_extension`: (num → real) → real → bool |

## Members

| Member | Statement |
|---|---|
| `WeightedSeries` | [H30](../../../erh_card_graph.md#h30) For 0 ≤ a(p) ≤ B, if the prime series with coefficients a(p) log p extends across Re s ≥ 1 after subtraction of r/(s−1), then S(n) ≤ 5Bn and the series with coefficients S(n)/n − r extends there holomorphically. — card |
| `CenteredBlocks` | [H31](../../../erh_card_graph.md#h31) Under the weighted prime-series hypotheses, the sum of (S(n)/n − r)/n converges and S(n)/n tends to r. — card |
| `PrimeTauberian` | [H19](../../../erh_card_graph.md#h19) For bounded nonnegative prime weights with the specified analytic continuation, the logarithmically weighted sum satisfies S(x) = rx + o(x) for real cutoffs. — card |
