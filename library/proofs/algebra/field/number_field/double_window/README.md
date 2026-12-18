# double_window — the scalar double-window model: the Frobenius-weighted prime sum between two frequency bands, its error, and the unequal tree

The chapter fixes the scalar side of a comparison between two frequency bands. Its data are a Galois number field K with group Γ and degree m, a width b, a truncation k, an element c of Γ and a height x. The near band holds the frequencies from 1 to exp(b) at the identity of Γ, the far band those from exp(x) to exp(x + b) at c.

The kernel `window_kernel(b, v)` is exp(−∣v∣/2)·(1 − exp(−(b − ∣v∣)₊)), the correlation of a band with its translate by v. The weight `frob_power_weight(K, c, p, j)` is the probability that the j-th power of an element drawn uniformly from the Frobenius class of p equals c. A prime power p^j with p above the truncation contributes the term `window_term(K, b, c, x, p, j)`, which is log p · p^(−j/2) times that weight times the kernel at x − j·log p. Their sum is `window_prime_sum(K, b, k, c, x)`, and `window_coeff(K, k, c, n)` is its Dirichlet coefficient at n. The error `window_error(K, b, k, c, x)` subtracts b·(1 − exp(−b))/m times exp(x/2) + 2 + exp(−x/2); the centered sum `window_centered_sum` subtracts the exp(x/2) part alone. The hypothesis `window_error_bound(K, b, k, C)` says that C bounds the error at every element of Γ and every height above b.

The tree has one near leaf of share 1/2 and M = `window_far_leaves(x)` far leaves of share 1/(2·M), where M is the least power of two that is at least exp(x/2), `window_tree_depth(x)` its exponent and `window_rounding(x)` the ratio M/exp(x/2). Over a Galois field E containing K a slot is a label g of the group of E with a positive frequency u. A double window is a value 𝒲 of the record `double_window`, `double_window_of(K, E, b, c, x)`, with the parts `𝒲.base`, `𝒲.host`, `𝒲.width`, `𝒲.frobenius` and `𝒲.offset`. `window_band` is the indicator of a band on the slots, `window_mark` says where each leaf of the two packets of a double window is marked, and `window_order` is its order profile: the near band plus M times the far band. `window_profile_width` and `window_profile_mass` integrate a profile against du/u and du/u² and sum over the labels; `window_order_width`, `window_order_mass` and `window_depth_drop` are their values at the order profile, the last divided by the degree of E. The marks, the order profile and its width, mass and depth drop are read at a double window; the prime sum, its error and its coefficients take K, b, the truncation, c and x apart, being read as functions of the height and summed over the elements of Γ.

The members come in four groups. The first states the kernel's support and the correlation identity of two bands, the weights as a probability, and the prime sum as a locally finite, continuous sum that is bounded by Chebyshev's ψ, is empty below the first prime above the truncation, and is a series in its Dirichlet coefficients. The second compares two truncations: the discarded primes change the sum by a convergent series, so a uniform bound of the error passes from one truncation to another. The third evaluates the tree: the rounding ratio, the leaf shares, the marks, and the width and mass of the bands and of the order profile. The last turns the scalar comparison of the tree model into a bound of the error that does not depend on the height.

## Definitions

| Member | Statement |
|---|---|
| `DoubleWindowData` | the record `double_window_of(base, host, width, frobenius, offset)` |
| `WindowKernelDef` | `window_kernel`: real → real → real |
| `FrobPowerWeightDef` | `frob_power_weight`: field_ops(complex) → permutation(complex) → num → num → real |
| `WindowTermDef` | `window_term`: field_ops(complex) → real → permutation(complex) → real → num → num → real |
| `WindowPrimeSumDef` | `window_prime_sum`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowCoeffDef` | `window_coeff`: field_ops(complex) → num → permutation(complex) → num → real |
| `WindowErrorDef` | `window_error`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowCenteredSumDef` | `window_centered_sum`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowErrorBoundDef` | `window_error_bound`: field_ops(complex) → real → num → real → bool |
| `WindowTreeDepthDef` | `window_tree_depth`: real → num |
| `WindowFarLeavesDef` | `window_far_leaves`: real → num |
| `WindowRoundingDef` | `window_rounding`: real → real |
| `WindowLeafShareDef` | `window_leaf_share`: real → num → real |
| `WindowBandDef` | `window_band`: field_ops(complex) → real → permutation(complex) → real → permutation(complex) → real → real |
| `WindowMarkDef` | `window_mark`: double_window → num → num → permutation(complex) → real → real |
| `WindowOrderDef` | `window_order`: double_window → permutation(complex) → real → real |
| `WindowProfileWidthDef` | `window_profile_width`: field_ops(complex) → (permutation(complex) → real → real) → real |
| `WindowProfileMassDef` | `window_profile_mass`: field_ops(complex) → (permutation(complex) → real → real) → real |
| `WindowOrderWidthDef` | `window_order_width`: double_window → real |
| `WindowOrderMassDef` | `window_order_mass`: double_window → real |
| `WindowDepthDropDef` | `window_depth_drop`: double_window → real |

## Members

| Member | Statement |
|---|---|
| `WindowKernelSupport` | The window kernel of width b vanishes at every shift of absolute value at least b, so a prime power on the edge of a band contributes nothing. — card |
| `WindowBandCorrelation` | The reciprocal-frequency mass du/u² of the overlap of the bands of width b at heights w and x is exp(−(x + w)/2) times the window kernel at x − w. — card |
| `FrobPowerWeightTotal` | At a prime unramified in a Galois field the Frobenius power weights are nonnegative and sum to one over the group, for every power j. — card |
| `FrobPowerWeightFirst` | The first Frobenius power weight of a group element is its Frobenius weight. — card |
| `WindowPrimeSumFinite` | At a height x only the finitely many prime powers p^j with j·log p < x + b can contribute, and the prime sum is the sum of their terms. — card |
| `WindowPrimeSumBound` | The prime sum is nonnegative and at most ψ(N) wherever exp(x + b) ≤ N, so it is bounded on every compact interval, uniformly in the group element and the truncation. — card |
| `WindowPrimeSumContinuous` | The prime sum is a continuous function of the height. — card |
| `WindowPrimeSumEmpty` | Where no prime above the truncation has logarithm below x + b the prime sum is empty, and the double-window error is negative. — card |
| `WindowPrimeSumSeries` | The prime sum is the sum over n of its Dirichlet coefficient at n, divided by √n, times the kernel at x − log n. — card |
| `WindowCoeffPrimePower` | The Dirichlet coefficient at a power p^j, j ≥ 1, of a prime p above the truncation is the Frobenius power weight times log p, and the coefficient at every other number is zero. — card |
| `WindowTruncationChange` | Raising the truncation from k to k' lowers the prime sum by at most the sum over the primes k < p ≤ k' of log p/(√p − 1), uniformly in the height and the group element. — card |
| `WindowErrorBoundTruncation` | A uniform bound of the double-window error at one truncation gives one at every other: the same constant at a larger truncation, and the constant plus the discarded primes' series at a smaller one. — card |
| `WindowTreeRounding` | At a positive height the tree has positive depth, and the number of far leaves divided by exp(x/2) lies in [1, 2). — card |
| `WindowLeafShares` | The leaf shares sum to one: the near leaf holds one half and the far leaves share the other half equally, each holding 1/2^(n + 1) at tree depth n. — card |
| `WindowBandsDisjoint` | At a height at least the width no slot lies in both the near band and the far band, so at most one of the two rows is active at a slot. — card |
| `WindowMarkOrders` | The marks of the first packet add up to the near band and those of the second to the number of far leaves times the far band, so all marks together are the order profile. — card |
| `WindowBandWidthMass` | Over a Galois field E containing K a band of width b at height x has logarithmic width [E:K]·b and reciprocal-frequency mass [E:K]·exp(−x)·(1 − exp(−b)). — card |
| `WindowOrderWidthMass` | The order profile has logarithmic width [E:K]·b·(1 + M) and reciprocal-frequency mass [E:K]·(1 − exp(−b))·(1 + M·exp(−x)), M the number of far leaves, and the depth drop is that mass over [E:ℚ]. — card |
| `WindowErrorFromComparison` | The scalar comparison of the tree model, for a cover of degree s and an archimedean constant κ ≥ 0, bounds the double-window error by terms in the rounding ratio alone, hence by a constant free of the height. — card |
