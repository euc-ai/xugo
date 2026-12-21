# price_distance_crossing — the wire crossing law of spectral price distances

The price distances among the sites of a spectral price system over a field
obey the crossing law `wire_crossing` of `vector/wire_geometry`. The chapter is
that one theorem, `PriceDistanceCrossing`. Its channels are the integral
crossings of `vector/price_crossing` (`ShiftedCrossing` and `crossing_matrices`),
whose intermediate bit rates tend to √(t² + u² ± δ); its tensors are placed at
sites and priced by the chapters of `vector/tensor/` it reads — `site_tensor`,
`index_placement`, `placed_networks`, `placement_convexity`, `spectral_prices`
and `tensor_spectrum/tensor_restriction`. It is the one part of the price
crossing that reads tensors, which is why it stands under `vector/tensor/` and
`vector/price_crossing` does not.

## The price distance crossing

`PriceDistanceCrossing` builds two channels from the shifted crossing matrices. Restriction and movement of placed legs bound each channel price. The shared-bit price stays fixed across the samples and vanishes after division by the index. The bit-rate limits give the shifted crossing inequality. [Price distance crossing](price_distance_crossing.go)

| Member | Statement |
|---|---|
| `PriceDistanceCrossing` | Spectral wire prices obey the shifted crossing inequality. |
