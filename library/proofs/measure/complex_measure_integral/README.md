# complex_measure_integral — complex integration over arbitrary measure spaces

A complex function is measurable when its real and imaginary parts are measurable. Integration reads these two real integrals, with absolute integrability giving linearity and estimates independent of representatives.

## Members

| Entry | Statement |
| --- | --- |
| `ComplexMeasurableDef` | `complex_measurable`: set(A) → set(set(A)) → (A → complex) → bool |
| `ComplexIntegrableDef` | `complex_integrable`: set(A) → set(set(A)) → (set(A) → extended_nonneg_real) → (A → complex) → bool |
| `ComplexIntegralDef` | `complex_measure_integral`: set(A) → set(set(A)) → (set(A) → extended_nonneg_real) → (A → complex) → complex |
| `ComplexMeasurableAdd` | The sum of two measurable complex functions is measurable. |
| `ComplexMeasurableSub` | The difference of two measurable complex functions is measurable. |
| `ComplexMeasurableMul` | The product of two measurable complex functions is measurable. |
| `ComplexMeasurableScale` | A constant multiple of a measurable complex function is measurable. |
| `ComplexMeasurableConj` | The conjugate of a measurable complex function is measurable. |
| `ComplexMeasurableAbs` | The modulus of a measurable complex function is a measurable real function. |
| `ComplexMeasurableLimitOffNull` | Measurable complex functions that converge at every point of Ω off a measurable set N have a measurable limit there, zero outside Ω. |
| `ComplexSimpleApproximation` | A measurable complex function f is the pointwise limit on Ω of measurable functions with finitely many values on Ω, zero off Ω, whose errors stay below 2∣f∣. |
| `ComplexIntegrableParts` | The real and imaginary parts of a complex integrable function are integrable. |
| `ComplexIntegralParts` | The real and imaginary parts of the complex integral are the respective real integrals. |
| `ComplexIntegralLinear` | If f and g are integrable, so is c·f + g, and its integral is c times the integral of f plus the integral of g. |
| `ComplexIntegralScale` | A complex multiple of an integrable function is integrable, and the factor moves through the integral. |
| `ComplexIntegralAdd` | A sum of two integrable functions is integrable, and its integral is the sum of their integrals. |
| `ComplexIntegralConjugate` | The conjugate of an integrable function is integrable, and its integral is the conjugate of the integral. |
| `ComplexIntegralBound` | The modulus of the integral is at most the integral of the modulus. |
| `ComplexIntegralAE` | Measurable complex functions equal almost everywhere are integrable together and have the same integral. |
| `SquareProductIntegrable` | For measurable f and g with square-integrable moduli, f times the conjugate of g is integrable. |
| `ComplexRealEmbedding` | A real integrable function, read in ℂ, is integrable, and its integral is the real integral read in ℂ. |
| `ComplexDominatedConvergenceAE` | Measurable functions converging almost everywhere to a measurable limit under an integrable real bound are integrable, and their integrals converge to the integral of the limit. |
| `RealIntegralFiniteSum` | The integral of a finite sum of integrable real functions is the sum of their integrals. |
| `ComplexIntegralFiniteSum` | The integral of a finite sum of integrable complex functions is the sum of their integrals. |
| `ComplexIntegrableEqOn` | A function agreeing on Ω with an integrable complex function is integrable with the same integral. |
| `ComplexIntegrableOnEvent` | An integrable complex function cut down to a measurable set is integrable. |
| `UnorderedSumIntegral` | Over a countable index set with dominated finite sums of moduli, the integrals are summable and sum to the integral of the pointwise unordered sum, which is integrable. |
| `ComplexIntegralPushforward` | A measurable map carrying μ to ν carries integrals: a measurable F is ν-integrable exactly when F∘φ is μ-integrable, with the same integral. |
| `ComplexProductIntegral` | For σ-finite measures and complex integrable g, h, g(x)·h(y) is integrable on the product with integral ∫g·∫h. |
