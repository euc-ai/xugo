# normal_distribution — the normal density and the law it gives the line: total mass, affine images, the exponential tilt, and the standard distribution function Φ with its tails

`normal_density(m, v, x)` is $e^{-(x-m)^2/(2v)}/\sqrt{2\pi v}$, the density of mean m and variance v, and `normal_distribution(m, v)` is the measure it gives the line against the Lebesgue measure, a density measure of measure/density_measure. The second parameter is the variance, not the standard deviation. For v ≤ 0 the formula gives the zero measure, not a point mass, so a statement about the law's total mass or its integrals asks 0 < v; the pointwise facts about the density, and the law's null points, hold at every variance. The chapter has three parts: the density and the law it gives, the exponential tilt, and the standard distribution function Φ, `standard_normal_cdf`. The moments of the distribution are probability/normal_moments, and the sums of independent normal variables probability/normal_convolution.

## The density and the law

The density is continuous everywhere, nonnegative for 0 < v, and even about a mean of 0. For 0 < v the law is a probability on the Borel sets, by the Gaussian integral of real/lebesgue_riemann. Expectations under it are Lebesgue integrals against the density. A closed window ⟦l, u⟧ carries the Riemann integral of the density over it, and a point carries no mass. The law is the image of the standard law `normal_distribution(0, 1)` under y ↦ m + √v·y, stated as a change of variable in the expectation.

## The exponential tilt

Tilting the law by $e^x$ shifts its mean by its variance: $e^x\cdot N(m, v)(dx)$ is $e^{m+v/2}\cdot N(m + v, v)(dx)$. Pointwise this is completing the square in the density, which holds at every variance. For the expectation of a Borel function it holds for 0 < v, and at h = 1 it gives the lognormal mean $e^{m+v/2}$.

## The standard distribution function

Φ(t) is the standard mass of the points at most t, so Φ(b) − Φ(a) is the integral of the standard density φ from a to b. Φ is therefore differentiable everywhere with derivative φ, by the fundamental theorem of calculus on a window about each point. Φ is nondecreasing, since the rays are nested, and takes values in [0, 1]: the standard mass beyond s is 1 − Φ(s).

Along t + n, Φ tends to 1 and along t − n to 0, by continuity of a probability from below on the rays (probability/probability_space). With the monotonicity this makes Φ tend to 1 at +∞ and to 0 at −∞. The standard density is even, so Φ(−t) = 1 − Φ(t): the windows on either side of 0 carry the same integral, and the limits along t ± n fix the constant.

The law of mean m and variance v gives the points at most t the mass Φ((t − m)/√v), by the affine image, and the points beyond c the mass Φ((m − c)/√v), its complement read through the symmetry. Measures converging weakly to the standard law have distribution functions converging to Φ at every point, since it gives no point mass.

## Members

| Entry | Statement |
| --- | --- |
| `NormalDensityDef` | `normal_density(m, v, x) = exp(-((x - m) ^ 2 / (&2 * v))) / real_sqrt(&2 * π * v)` |
| `NormalDistributionDef` | `normal_distribution(m, v, E)`: the density measure of `normal_density(m, v)` against the Lebesgue measure, at E |
| `StandardNormalCdfDef` | `standard_normal_cdf(t) = extended_to_real(normal_distribution(&0, &1, {y \| y ≤ t}))`, the standard distribution function Φ |
| `NormalDensityContinuous` | `real_continuous_on(J, normal_density(m, v))`, on every set J, at every mean and variance |
| `NormalDensityNonneg` | `&0 < v ⇒ &0 ≤ normal_density(m, v, x)` |
| `NormalDensityEven` | `normal_density(&0, v, -x) = normal_density(&0, v, x)`: a normal density of mean 0 is even |
| `NormalDistributionNoAtom` | `normal_distribution(m, v, {t}) = &0` |
| `NormalDistributionIntervalMass` | `&0 < v ∧ l ≤ u ⇒ normal_distribution(m, v, ⟦l, u⟧) = extended_of_real(real_integral(normal_density(m, v), l, u))` |
| `NormalDistributionLebesgueIntegral` | for `&0 < v` and a Borel h: h is integrable against `normal_distribution(m, v)` exactly when `λx. normal_density(m, v, x) * h(x)` is against the Lebesgue measure, and the expectation is that Lebesgue integral |
| `NormalDistributionProbability` | `&0 < v ⇒ probability_on(𝕌, borel_sets(real_topology), normal_distribution(m, v))` |
| `NormalDistributionAffine` | for `&0 < v` and a Borel h: h is integrable against `normal_distribution(m, v)` exactly when `λy. h(m + real_sqrt(v) * y)` is against `normal_distribution(&0, &1)`, and the two expectations agree |
| `NormalDensityExpTilt` | `exp(x) * normal_density(m, v, x) = exp(m + v / &2) * normal_density(m + v, v, x)`, at every variance |
| `NormalDistributionExpTilt` | for `&0 < v` and a Borel h: `λx. exp(x) * h(x)` is integrable against `normal_distribution(m, v)` exactly when h is against `normal_distribution(m + v, v)`, and its expectation is `exp(m + v / &2)` times that of h |
| `StandardNormalCdfIntegral` | `a ≤ b ⇒ standard_normal_cdf(b) - standard_normal_cdf(a) = real_integral(normal_density(&0, &1), a, b)` |
| `StandardNormalCdfDerivative` | `real_derivative_at(standard_normal_cdf, t, normal_density(&0, &1, t))`: Φ′ = φ at every t |
| `StandardNormalCdfMono` | `a ≤ b ⇒ standard_normal_cdf(a) ≤ standard_normal_cdf(b)` |
| `StandardNormalUpperRay` | `extended_to_real(normal_distribution(&0, &1, {y \| s < y})) = &1 - standard_normal_cdf(s)`: the standard mass beyond s is 1 − Φ(s) |
| `StandardNormalCdfBounds` | `&0 ≤ standard_normal_cdf(t) ∧ standard_normal_cdf(t) ≤ &1` |
| `StandardNormalCdfReflect` | `standard_normal_cdf(-t) = &1 - standard_normal_cdf(t)` |
| `StandardNormalCdfLimits` | `standard_normal_cdf ⟶ &1 (at +∞) ∧ standard_normal_cdf ⟶ &0 (at -∞)` |
| `NormalDistributionLowerTail` | `&0 < v ⇒ extended_to_real(normal_distribution(m, v, {z \| z ≤ t})) = standard_normal_cdf((t - m) / real_sqrt(v))`: the distribution function of N(m, v) at t is Φ((t − m)/√v) |
| `NormalDistributionUpperTail` | `&0 < v ⇒ extended_to_real(normal_distribution(m, v, {z \| c < z})) = standard_normal_cdf((m - c) / real_sqrt(v))`: the upper tail of N(m, v) beyond c is Φ((m − c)/√v) |
| `StandardNormalDistributionFunctionLimit` | measures ν(n) converging weakly to `normal_distribution(&0, &1)`: their masses of `{y \| y ≤ t}` tend to `standard_normal_cdf(t)`, at every t |

The framework mechanics are the standard ones — see
`library/chapter_constitution.md`.
