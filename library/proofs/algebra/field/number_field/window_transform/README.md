# window_transform — from a uniform bound of the double-window error to holomorphy of the Laplace transforms of the centered prime sums

The chapter converts a one-sided bound into analytic information. Its subject is the centered prime sum q of the double-window model at an element c of the group of a Galois field K, and its one-sided Laplace transform, the integral of q(x)·exp(−z·x) over x ≥ 0: `laplace_integrable(q, z)` says that the integral converges absolutely and `laplace_transform(q, z)` is its value, both read on the Lebesgue measure of the line.

The window kernel has the bilateral transform `window_transform(b, z)`, the product of the entire factors `window_factor(b, w)` = (1 − exp(−w·b))/w at w = 1/2 + z and at w = 1/2 − z. `WindowKernelTransform` is that integral and `WindowTransformStrip` its three properties: it is entire, its value at 1/2 is b·(1 − exp(−b)), and it has no zero in the open strip of real part between −1/2 and 1/2.

On Re z > 1/2 everything converges absolutely. `WindowCenteredSumTransform` computes the transform at one group element as the window transform times a Dirichlet series in z + 1/2, minus the main coefficient over z − 1/2, and `WindowGroupSumTransform` adds these over the group: the weights sum to one, so the series becomes the logarithmic derivative series of the Riemann zeta function without the Euler terms of the truncated primes. `ZetaNegativeOnRealSegment` shows from the regularized series that zeta is negative on the real segment between 0 and 1, and `WindowGroupSumContinuation` continues the group sum to a neighbourhood of every positive real point, the pole at 1 cancelling against the main term.

The passage to the right half-plane is Landau's. `log_bucket(R, n)` is the integral of a function R over the bucket from log n to log(n + 1), and `LogBucketComparison` compares the Dirichlet series of the buckets with the Laplace integral of R: they converge at the same real points and differ by a function holomorphic on Re z > −1/2. `WindowErrorBoundHolomorphy` applies this to the sum over the group of the nonnegative deficits that a uniform bound of the error provides. A real singularity is excluded by the continuation, so the transform of each centered sum converges and is holomorphic on Re z > 0.

## Definitions

| Member | Statement |
|---|---|
| `WindowFactorDef` | `window_factor`: real → complex → complex |
| `WindowTransformDef` | `window_transform`: real → complex → complex |
| `LaplaceIntegrableDef` | `laplace_integrable`: (real → real) → complex → bool |
| `LaplaceTransformDef` | `laplace_transform`: (real → real) → complex → complex |
| `LogBucketDef` | `log_bucket`: (real → real) → num → real |

## Members

| Member | Statement |
|---|---|
| `WindowKernelTransform` | For a positive width the integral over the line of the window kernel at v times exp(−z·v) converges for every complex z and is the window transform at z. — card |
| `WindowTransformStrip` | The window transform of a positive width b is entire, takes the value b·(1 − exp(−b)) at 1/2, and has no zero whose real part lies strictly between −1/2 and 1/2. — card |
| `WindowCenteredSumTransform` | On Re z > 1/2 the Laplace transform of the centered prime sum at a group element converges and is the window transform times the Dirichlet series of the coefficients at z + 1/2, minus the main coefficient over z − 1/2. — card |
| `WindowGroupSumTransform` | On Re z > 1/2 the transforms of the centered prime sums, added over the group, are the window transform times the logarithmic derivative series of the zeta function at z + 1/2 less the Euler terms of the primes up to the truncation, minus b·(1 − exp(−b))/(z − 1/2). — card |
| `ZetaNegativeOnRealSegment` | At a real σ strictly between 0 and 1 the Riemann zeta function is real and at most −σ/(1 − σ), so it has no zero on that segment. — card |
| `WindowGroupSumContinuation` | The group sum of the transforms of the centered prime sums, defined on Re z > 1/2, has a holomorphic continuation to an open set that contains every positive real point. — card |
| `LogBucketComparison` | For a measurable R with 0 ≤ R(x) ≤ u + v·exp(x/2) on x ≥ 0 the bucket series converges at a real point exactly where the Laplace integral does, and on Re z > −1/2 the series minus the transform is a holomorphic function. — card |
| `WindowErrorBoundHolomorphy` | If the double-window error of a Galois field is bounded above uniformly over the group and the heights, the Laplace transform of the centered prime sum at each group element converges absolutely and is holomorphic on the right half-plane. — card |
