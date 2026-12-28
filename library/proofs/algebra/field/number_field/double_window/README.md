# double_window — the scalar double-window model: the Frobenius-weighted prime sum between two frequency bands, its error, and the unequal tree

The chapter fixes the scalar side of a comparison between two frequency bands. Its data are a Galois number field K with group Γ and degree m, a width b, a truncation k, an element c of Γ and a height x. The near band holds the frequencies from 1 to exp(b) at the identity of Γ, the far band those from exp(x) to exp(x + b) at c.

The kernel `window_kernel(b, v)` is exp(−∣v∣/2)·(1 − exp(−(b − ∣v∣)₊)), the correlation of a band with its translate by v. The weight `frob_power_weight(K, c, p, j)` is the probability that the j-th power of an element drawn uniformly from the Frobenius class of p equals c. A prime power p^j with p above the truncation contributes the term `window_term(K, b, c, x, p, j)`, which is log p · p^(−j/2) times that weight times the kernel at x − j·log p. Their sum is `window_prime_sum(K, b, k, c, x)`, and `window_coeff(K, k, c, n)` is its Dirichlet coefficient at n. The error `window_error(K, b, k, c, x)` subtracts b·(1 − exp(−b))/m times exp(x/2) + 2 + exp(−x/2). The hypothesis `window_error_bound(K, b, k, C)` says that C bounds the error at every element of Γ and every height above b. `window_first_sum(K, b, k, c, x)` keeps the terms of the prime sum at the first powers alone.

The same sum is read at any weight on the prime powers. For w : num → num → real, `weighted_window_sum(w, b, k, x)` is the sum over the powers p^j, j ≥ 1, of the primes above the truncation of log p · p^(−j/2) · w(p, j) times the kernel at x − j·log p, and `weighted_window_coeff(w, k, n)` is its Dirichlet coefficient at n; the prime sum of K at c and its coefficient are the case w = `frob_power_weight(K, c)`. The hypothesis `window_budget(w, b, k, C, r)` says that the window sum of w, less the main term b·(1 − exp(−b))·exp(x/2), is at most C·(1 + x)^r at every height above b: a one-sided bound, polynomial in the height, for a weight of mean one.

The tree has one near leaf of share 1/2 and M = `window_far_leaves(x)` far leaves of share 1/(2·M), where M is the least power of two that is at least exp(x/2), `window_tree_depth(x)` its exponent and `window_rounding(x)` the ratio M/exp(x/2). Over a Galois field E containing K a slot is a label g of the group of E with a positive frequency u. A double window is a value 𝒲 of the record `double_window`, `double_window_of(K, E, b, c, x)`, with the parts `𝒲.base`, `𝒲.host`, `𝒲.width`, `𝒲.frobenius` and `𝒲.offset`. `window_band` is the indicator of a band on the slots, `window_mark` says where each leaf of the two packets of a double window is marked, and `window_order` is its order profile: the near band plus M times the far band. A leaf is marked at one element of the group of the base field, `window_leaf_class(𝒲, l)`, the identity on the leaf 0 and the Frobenius element of the window on every other leaf, and `window_leaf_labels(𝒲, l)` is its marked fibre, the labels of the group of the host that restrict to that element. `window_profile_width` and `window_profile_mass` integrate a profile against du/u and du/u² and sum over the labels; `window_order_width`, `window_order_mass` and `window_depth_drop` are their values at the order profile, the last divided by the degree of E. The marks, the order profile and its width, mass and depth drop are read at a double window; the prime sum, its error and its coefficients take K, b, the truncation, c and x apart, being read as functions of the height and summed over the elements of Γ.

The members come in five groups. The first states the kernel's support and the correlation identity of two bands, the weights as a probability, and the prime sum as a locally finite, continuous sum that is bounded by Chebyshev's ψ, is empty below the first prime above the truncation, and is a series in its Dirichlet coefficients. The second compares two truncations: the discarded primes change the sum by a convergent series, so a uniform bound of the error passes from one truncation to another. The third evaluates the tree: the rounding ratio, the leaf shares, the marks, and the width and mass of the bands and of the order profile. The fourth holds the window sum of a weight: it is a locally finite sum, bounded on compact intervals where the weight is bounded at the pairs it reads, continuous in the height and linear in the weight; its coefficients sit at the prime powers; the prime sum is its case at the Frobenius power weights; and in a Galois field the powers j ≥ 2 add to the first-power sum a nonnegative amount of at most 10·(exp(b) − 1). The last turns the comparison of the first prime sum of the tree model into a bound of the error that does not depend on the height, the higher powers costing that amount.

## Definitions

| Member | Statement |
|---|---|
| `DoubleWindowData` | the record `double_window_of(base, host, width, frobenius, offset)` |
| `WindowKernelDef` | `window_kernel`: real → real → real |
| `FrobPowerWeightDef` | `frob_power_weight`: field_ops(complex) → permutation(complex) → num → num → real |
| `WindowTermDef` | `window_term`: field_ops(complex) → real → permutation(complex) → real → num → num → real |
| `WindowPrimeSumDef` | `window_prime_sum`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowFirstSumDef` | `window_first_sum`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowCoeffDef` | `window_coeff`: field_ops(complex) → num → permutation(complex) → num → real |
| `WeightedWindowSumDef` | `weighted_window_sum`: (num → num → real) → real → num → real → real |
| `WeightedWindowCoeffDef` | `weighted_window_coeff`: (num → num → real) → num → num → real |
| `WindowErrorDef` | `window_error`: field_ops(complex) → real → num → permutation(complex) → real → real |
| `WindowErrorBoundDef` | `window_error_bound`: field_ops(complex) → real → num → real → bool |
| `WindowBudgetDef` | `window_budget`: (num → num → real) → real → num → real → num → bool |
| `WindowTreeDepthDef` | `window_tree_depth`: real → num |
| `WindowFarLeavesDef` | `window_far_leaves`: real → num |
| `WindowRoundingDef` | `window_rounding`: real → real |
| `WindowLeafShareDef` | `window_leaf_share`: real → num → real |
| `WindowBandDef` | `window_band`: field_ops(complex) → real → permutation(complex) → real → permutation(complex) → real → real |
| `WindowMarkDef` | `window_mark`: double_window → num → num → permutation(complex) → real → real |
| `WindowLeafClassDef` | `window_leaf_class`: double_window → num → permutation(complex) |
| `WindowLeafLabelsDef` | `window_leaf_labels`: double_window → num → set(permutation(complex)) |
| `DoubleWindowOnDef` | `double_window_on`: double_window → bool |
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
| `WindowPrimeSumEmpty` | Where no prime above the truncation has logarithm below x + b the prime sum is empty, and the double-window error is negative. — card |
| `WindowTruncationChange` | Raising the truncation from k to k' lowers the prime sum by at most the sum over the primes k < p ≤ k' of log p/(√p − 1), uniformly in the height and the group element. — card |
| `WindowErrorBoundTruncation` | A uniform bound of the double-window error at one truncation gives one at every other: the same constant at a larger truncation, and the constant plus the discarded primes' series at a smaller one. — card |
| `WindowTreeRounding` | At a positive height the tree has positive depth, and the number of far leaves divided by exp(x/2) lies in [1, 2). — card |
| `WindowLeafShares` | The leaf shares sum to one: the near leaf holds one half and the far leaves share the other half equally, each holding 1/2^(n + 1) at tree depth n. — card |
| `WindowBandWidthMass` | Over a Galois field E containing K a band of width b at height x has logarithmic width [E:K]·b and reciprocal-frequency mass [E:K]·exp(−x)·(1 − exp(−b)). — card |
| `WindowOrderWidthMass` | The order profile has logarithmic width [E:K]·b·(1 + M) and reciprocal-frequency mass [E:K]·(1 − exp(−b))·(1 + M·exp(−x)), M the number of far leaves, and the depth drop is that mass over [E:ℚ]. — card |
| `WeightedWindowSumFinite` | At a height x only the finitely many prime powers p^j with j·log p < x + b can contribute, and the window sum of a weight is the sum of their terms. Nothing is asked of the weight or of the width. — card |
| `WeightedWindowSumBound` | Where the weight is at most M in absolute value on the powers of the primes above the truncation, the window sum is at most M·ψ(N) in absolute value wherever exp(x + b) ≤ N, so it is bounded on every compact interval of heights. The bound is asked at the pairs the sum reads and nowhere else, and it makes M nonnegative. — card |
| `WeightedWindowSumContinuous` | The window sum of a weight is a continuous function of the height, whatever the weight. — card |
| `WeightedWindowSumLinear` | The window sum is linear in the weight and reads it only at the powers p^j, j ≥ 1, of the primes above the truncation: a weight that is s·u + t·v at those pairs has the window sum s times that of u plus t times that of v. With s = 1 and t = 0 it says that two weights that agree at those pairs have the same window sum. No bound is asked of the weights, each sum being finite at every height. — card |
| `WeightedWindowCoeffPrimePower` | The coefficient of a weight at a power p^j, j ≥ 1, of a prime p above the truncation is w(p, j)·log p, and the coefficient at every other number is zero. — card |
| `WindowPrimeSumWeighted` | The prime sum of K at c is the window sum of the weight frob_power_weight(K, c), and its Dirichlet coefficient is the coefficient of that weight. Both hold for every K, c, width and truncation: they are the definitions read side by side. — card |
| `WindowHigherPowersBound` | For a Galois field and a width b ≥ 0 the powers j ≥ 2 add to the first-power sum a nonnegative amount of at most 10·(exp(b) − 1), at every height, truncation and group element. The Galois hypothesis is what puts every power weight between 0 and 1, and at b = 0 the two sums and the bound are zero. — card |
| `WindowErrorFromComparison` | The comparison of the first prime sum of the tree model, for a cover of degree s and an archimedean constant κ ≥ 0, bounds the double-window error by a remainder in the rounding ratio and the height, hence by a constant free of the height. — card |
