# complex_measure_integral — complex integration over arbitrary measure spaces

A complex function is measurable when its real and imaginary parts are measurable. Integration reads these two real integrals, with absolute integrability giving linearity and estimates independent of representatives.

## Members

| Entry | Statement |
| --- | --- |
| `ComplexMeasurableDef` | complex_measurable |
| `ComplexIntegrableDef` | complex_integrable |
| `ComplexIntegralDef` | complex_measure_integral |
| `ComplexMeasurableAdd` | complex_measurable(Ω, S, λx:A. f(x) + g(x)) |
| `ComplexMeasurableSub` | complex_measurable(Ω, S, λx:A. f(x) - g(x)) |
| `ComplexMeasurableMul` | complex_measurable(Ω, S, λx:A. f(x) * g(x)) |
| `ComplexMeasurableScale` | complex_measurable(Ω, S, λx:A. c * f(x)) |
| `ComplexMeasurableConj` | complex_measurable(Ω, S, λx:A. conj(f(x))) |
| `ComplexMeasurableAbs` | real_measurable(Ω, S, λx:A. \|f(x)\|) |
| `ComplexMeasurableLimitOffNull` | measurable complex functions that converge at every point of `Ω` off a measurable set `N` have a measurable limit there, zero outside `Ω` |
| `ComplexSimpleApproximation` | a measurable complex f is the pointwise limit on `Ω` of measurable s(n) with finitely many values on `Ω`, zero off `Ω`, and `\|f(x) − s(n, x)\| ≤ 2\|f(x)\|` |
| `ComplexIntegrableParts` | The real and imaginary parts of a complex integrable function are integrable. |
| `ComplexIntegralParts` | The real and imaginary parts of the complex integral are the respective real integrals. |
| `ComplexIntegralLinear` | complex_integrable(Ω, S, μ, λx:A. c * f(x) + g(x)) ∧ complex_measure_integral(Ω, S, μ, λx:A. c * f(x) + g(x)) = c * complex_measure_integral(Ω, S, μ, f) + complex_measure_integral(Ω, S, μ, g) |
| `ComplexIntegralScale` | complex_integrable(Ω, S, μ, λx:A. c * f(x)) ∧ complex_measure_integral(Ω, S, μ, λx:A. c * f(x)) = c * complex_measure_integral(Ω, S, μ, f) |
| `ComplexIntegralAdd` | complex_integrable(Ω, S, μ, λx:A. f(x) + g(x)) ∧ complex_measure_integral(Ω, S, μ, λx:A. f(x) + g(x)) = complex_measure_integral(Ω, S, μ, f) + complex_measure_integral(Ω, S, μ, g) |
| `ComplexIntegralConjugate` | complex_integrable(Ω, S, μ, λx:A. conj(f(x))) ∧ complex_measure_integral(Ω, S, μ, λx:A. conj(f(x))) = conj(complex_measure_integral(Ω, S, μ, f)) |
| `ComplexIntegralBound` | \|complex_measure_integral(Ω, S, μ, f)\| ≤ measure_integral(Ω, S, μ, λx:A. \|f(x)\|) |
| `ComplexIntegralAE` | (complex_integrable(Ω, S, μ, f) ⇔ complex_integrable(Ω, S, μ, g)) ∧ complex_measure_integral(Ω, S, μ, f) = complex_measure_integral(Ω, S, μ, g) |
| `SquareProductIntegrable` | complex_integrable(Ω, S, μ, λx:A. f(x) * conj(g(x))) |
| `ComplexRealEmbedding` | complex_integrable(Ω, S, μ, λx:A. complex_of_real(f(x))) ∧ complex_measure_integral(Ω, S, μ, λx:A. complex_of_real(f(x))) = complex_of_real(measure_integral(Ω, S, μ, f)) |
| `ComplexDominatedConvergenceAE` | complex_integrable(Ω, S, μ, g) ∧ (∀n:num. complex_integrable(Ω, S, μ, f(n))) ∧ real_converges_to(λn:num. \|complex_measure_integral(Ω, S, μ, f(n)) - complex_measure_integral(Ω, S, μ, g)\|, &0) |
