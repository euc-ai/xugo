# gamma_factors — the gamma integral, its reciprocal and functional equations

Control both tails uniformly on compact sets, absorbing log t for differentiation. Use the Euler approximants to exclude zeros in the right half-plane. Continue the reciprocal by the recurrence.

The chapter is in four parts: the rising factorials of s, Euler's approximants, the gamma integral on the right half-plane, and Γ with its reciprocal on the whole plane.

## Definitions

| Member | Statement |
|---|---|
| `GammaPartialDef` | `gamma_partial`: complex → num → complex |
| `GammaCutoffDef` | `gamma_cutoff`: complex → num → complex, the gamma integral of s over ⟦1/(n + 1), n + 1⟧ |
| `GammaMellinDef` | `gamma_mellin`: complex → complex |
| `EulerGammaDef` | `euler_gamma`: complex → complex |
| `GammaRealPlaceDef` | `gamma_real_place`: complex → complex |
| `GammaComplexPlaceDef` | `gamma_complex_place`: complex → complex |

## Rising factorials (shifted_products.go)

The rising factorial `complex_rising(s, n)` = s(s + 1)…(s + n − 1) is
`complex_field`'s, with its recursions (`ComplexRisingZero`,
`ComplexRisingSucc`, `ComplexRisingShift`) and its nonvanishing when no
factor vanishes (`ComplexRisingNonzero`). Here: a bound for its modulus on
the right half-plane, that it does not vanish there, and that it is entire
in s.

| Member | Statement |
|---|---|
| `RisingBound` | For Re s > 0 and n ≥ 1, ∣s(s+1)…(s+n)∣ ≤ ∣s∣·n!·n^σ·e^(σ+∣s∣²). |
| `RisingNonzero` | For Re s > 0 no rising factorial s(s+1)…(s+n−1) is zero. |
| `RisingHolomorphic` | z(z + 1)…(z + n − 1) is entire. |

## Euler approximants (euler_approximants.go)

Euler's approximant Γₙ(s) is, to within c^σ/σ, the integral of t^(s−1)(1 − t/n)ⁿ over ⟦c, n⟧, by repeated integration by parts; it is bounded below in modulus, and it lies within a vanishing rate of the cut-off gamma integral, so it tends to the gamma integral.

| Member | Statement |
|---|---|
| `CpowWeightIntegrable` | t^w times a differentiable real weight is integrable on an interval to the right of 0. |
| `CpowWeightAdditive` | ∫ t^w·g is additive over adjacent intervals to the right of 0. |
| `WeightPowerDerivative` | The weight (1 − t/N)^k has derivative −k(1 − t/N)^(k−1)/N. |
| `EulerIntegralRecursion` | One integration by parts in Euler's integral ∫_c^N t^(s−1)(1−t/N)^(k+1) dt. |
| `EulerCutoffBound` | ∫_c^N t^(s−1)(1 − t/N)^k dt is within B·c^σ of k!N^s/(s(s+1)…(s+k)). |
| `EulerCutoffError` | Γₙ(s) is within c^σ/σ of ∫_c^n t^(s−1)(1 − t/n)^n dt. |
| `EulerApproximantBound` | For Re s > 0 and n ≥ 1, 1 ≤ ∣Γₙ(s)∣·∣s∣·e^(σ+∣s∣²). |
| `EulerApproximantShift` | Γₙ(s + 1) = n/(s + n + 1)·sΓₙ(s) for Re s > 0. |
| `EulerWeightGap` | t^(s−1)(1 − t/n)^n and t^(s−1)e^(−t) differ by at most (2(σ+1))^(σ+1)e^(−t/2)/n on (0, n]. |
| `EulerMellinGap` | Γₙ₊₁(s) is within (n+1)^(−σ)/σ + 2(2(σ+1))^(σ+1)/(n+1) of the cut-off gamma integral. |
| `EulerGammaBound` | For σ = Re s > 0 the Euler approximants tend to the gamma integral and their reciprocal moduli are bounded by ∣s∣ exp(σ + ∣s∣²). |

## The gamma integral (mellin_integral.go)

The integrand t^(s−1)e^(−t) is bounded by t^(σ−1) near 0 and by a multiple of e^(−t/2) beyond 1, so the cut-off integrals over ⟦1/(n+1), n+1⟧ converge, uniformly on compact sets; the limit has no zero on the right half-plane, satisfies Γ(s + 1) = sΓ(s), and is holomorphic there.

| Member | Statement |
|---|---|
| `MellinIntegrable` | The gamma integrand t^(s−1)e^(−t) is integrable on intervals to the right of 0. |
| `MellinIntegrandBound` | ∣t^(s−1)e^(−t)∣ ≤ t^(σ−1), and ≤ (2(σ+1))^(σ+1)e^(−t/2) for t ≥ 1. |
| `MellinTailBound` | A gamma integral over ⟦a, b⟧ ⊇ ⟦1/(k+1), k+1⟧ is within (k+1)^(−σ)/σ + 4(2(σ+1))^(σ+1)/(k+1) of the cut-off one. |
| `MellinIntegralConverges` | For Re s > 0 the cut-off gamma integrals converge. |
| `MellinNonzero` | For Re s > 0 the gamma integral is not zero. |
| `MellinRecurrence` | Γ(s + 1) = sΓ(s) for the gamma integral, Re s > 0. |
| `MellinPieceEntire` | ∫_a^b t^(z−1)e^(−t) dt is an entire function of z for 0 < a ≤ b. |
| `MellinDifferenceBound` | Consecutive cut-off gamma integrals differ by at most (1 + 2(2(τ+1))^(τ+1)(2(σ+1))^(σ+1))(n+1)^(−σ−1) for 0 < σ < Re s ≤ τ. |
| `MellinHolomorphic` | The gamma integral is holomorphic on Re s > 0. |

## Γ and 1/Γ (gamma_factors.go)

Γ on the whole plane is the gamma integral at s + n divided by s(s + 1)…(s + n − 1), for any n with Re s + n > 0: it satisfies the recurrence, vanishes exactly at 0, −1, −2, …, and its reciprocal is entire. The complex place's factor 2(2π)^(−s)Γ(s) is a Gaussian integral, by the substitution u = 2πt².

| Member | Statement |
|---|---|
| `MellinQuotientShift` | Γ(s + n)/(s(s + 1)…(s + n − 1)) does not depend on n once Re s + n > 0. |
| `EulerGammaValue` | Γ(s) is that quotient at every n with Re s + n > 0. |
| `EulerGammaMellin` | For Re s > 0 the cut-off gamma integrals tend to Γ(s). |
| `EulerGammaRecurrence` | Γ(s + 1) = sΓ(s) wherever Γ(s) ≠ 0. |
| `EulerGammaZeros` | Γ vanishes exactly at 0, −1, −2, …. |
| `ReciprocalGammaQuotient` | 1/Γ(s) = s(s + 1)…(s + n − 1)/Γ(s + n) when Re s + n > 0. |
| `ReciprocalGammaContinuation` | 1/Γ is entire. |
| `GaussianMellinIntegrand` | 4e^(−2πt²)t^(2s−1) = 2(2π)^(−s)(2πt²)^(s−1)e^(−2πt²)·4πt for t > 0. |
| `GammaComplexPlaceMellin` | For Re s > 0 the Gaussian integrals ∫_{1/(n+1)}^{n+1} 4e^(−2πt²)t^(2s−1) dt tend to 2(2π)^(−s)Γ(s). |
| `GammaFactors` | The gamma function has the Mellin integral, the recurrence and an entire reciprocal; as a total function it is 0 exactly at 0, −1, −2, …, its poles. The complex factor is 2(2π)^(−s)Γ(s). |
