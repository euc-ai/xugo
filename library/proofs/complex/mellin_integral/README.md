# mellin_integral — entire Mellin integrals, zero-mode line integrals and exponential decay bounds

The chapter holds the complex analysis a theta-function argument reads off its Mellin integrals. A Mellin integral of a(x)·q(x)^s over a measure space is entire once every exponent has an integrable majorant, its kernel being differentiated under the integral by `complex/holomorphic_integral`; with q = exp(r) this gives the entire integral of a(x)·exp(r(x)·s), measurable by `euclidean_integral.ComplexMeasurableExponentialOfReal`, and halving a radial tail's weight where the radius vanishes keeps it entire. On the line, the integral of exp(t·c) over an interval and the difference of the two zero modes exp(t⁻z) − exp(t⁻w), integrable with integral 1/z − 1/w, are computed through the path integrals of `complex/path_integral`. The estimates are real: a weighted sum against a centre, a polynomial against an exponential, a double exponential against every Gaussian, and exp(−a∣t∣) against the Cauchy kernel. `ComplexAddPow` reads the n-th power in the additive monoid of ℂ as n·x.

## Mellin integrals, line integrals and estimates ([mellin_integral.go](mellin_integral.go), [line_integrals.go](line_integrals.go), [estimates.go](estimates.go), [complex_algebra.go](complex_algebra.go))

| Member | Statement |
|---|---|
| `MellinKernelDerivative` | The Mellin kernel a·q^s has derivative a·q^s·log q, with the moduli summing to ∣a∣·exp(Re s·log q)·(1 + ∣log q∣). |
| `HolomorphicMellinIntegral` | A Mellin integral of a(x)·q(x)^s with integrable majorants for every exponent is entire. |
| `EntireExponentialMellinIntegral` | If r ≥ 0 wherever a ≠ 0 and every exponential weight of a has an integrable majorant, the integral of a(x)·exp(r(x)·s) is defined for every s and is entire. |
| `HalfWeightedTailEntire` | Halving the radial tail's weight where the radius vanishes keeps it integrable with an entire Mellin integral. |
| `ComplexIntegralSub` | The integral over [a, b] of a difference of complex functions with continuous parts is the difference of the integrals. |
| `ComplexExpIntervalIntegral` | For c ≠ 0, the integral of exp(t·c) over [a, b] is (exp(b·c) − exp(a·c))/c. |
| `ExpNegativeMultiplesTendToZero` | For re z > 0, exp(−n·z) tends to 0. |
| `ZeroModeLineIntegral` | For re z, re w > 0, the difference of the zero modes exp(t⁻z) − exp(t⁻w) is integrable on the line with integral 1/z − 1/w. |
| `WeightedSumUpperBound` | A nonnegatively weighted sum of values within R of x(v) is at most the total weight times x(v) + R. |
| `PolynomialMinusExponentialBounded` | A polynomial minus a positive multiple of exp(c r) is bounded above on r ≥ 0. |
| `DoubleExponentialDecayBound` | exp(−d·exp(c r))·exp(A r)·(1 + r) decays faster than any Gaussian on r ≥ 0. |
| `ExponentialDecayCauchyBound` | For a > 0, exp(−a·∣t∣) is at most (1 + 4/a²)/(1 + t²). |
| `ComplexAddPow` | The n-th power of x in the additive monoid of ℂ is n·x. |
