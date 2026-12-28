# prime_tauberian — Newman’s Tauberian argument for prime sums

Check the p^(1−s) normalization of the Frobenius series. Apply the centered series argument and the two monotone block estimates at integer cutoffs, then replace x by its integer part.

A prime weight w has the Tauberian density r when `tauberian_sum(w, x)`, the sum of w(p)·log p over the primes p ≤ x, is r·x + o(x). It has the density r on bands, `prime_band_density(w, r)`, when for every δ > 0, past some point, the sum of w(p)·log(p)/p over the primes of a band (A, B] differs from r·log(B/A) by at most δ·(2 + log(B/A)), uniformly in the length of the band. `TauberianBandDensity` passes from the first to the second by summation by parts, for every weight and every r.

## Definitions

| Member | Statement |
|---|---|
| `TauberianSumDef` | `tauberian_sum`: (num → real) → real → real |
| `PrimeBandDensityDef` | `prime_band_density`: (num → real) → real → bool |
| `TauberianCenterDef` | `tauberian_center`: (num → real) → real → num → real |
| `TauberianExtensionDef` | `tauberian_extension`: (num → real) → real → bool |

## Members

| Member | Statement |
|---|---|
| `WeightedSeries` | For 0 ≤ a(p) ≤ B, if the prime series with coefficients a(p) log p extends across Re s ≥ 1 after subtraction of r/(s−1), then S(n) ≤ 5Bn and the series with coefficients S(n)/n − r extends there holomorphically. — card |
| `CenteredBlocks` | Under the weighted prime-series hypotheses, the sum of (S(n)/n − r)/n converges and S(n)/n tends to r. — card |
| `PrimeTauberian` | For bounded nonnegative prime weights with the specified analytic continuation, the logarithmically weighted sum satisfies S(x) = rx + o(x) for real cutoffs. — card |
| `TauberianBandDensity` | A prime weight w whose sum of w(p)·log p over the primes p ≤ x is r·x + o(x) has the density r on bands. Nothing is asked of the sign or the size of w, or of r: on a band the passage is a summation by parts over finitely many primes, and the limit bounds its three error terms. The weight is read at the primes alone on both sides. — card |
