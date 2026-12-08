# lp_space — the Lebesgue spaces defined, and the Lᵖ seminorm on functions and its completeness

For every finite real exponent p ≥ 1 the p-integrable functions form a submodule of the measurable function module, and `lp_seminorm` is a seminorm on it whose kernel is the null functions. The quotient is by those same null functions for every p, so each Lᵖ carrier, and L∞, is a subset of one class space, `ae_module(Ω, S, μ)` of measure/almost_everywhere_function. This chapter defines the spaces, their norms and the constants the chapters cut from it read, and proves the function layer: the essential supremum, ‖f‖ₚᵖ as an integral, Hölder, Minkowski, the seminorm and its kernel, the density of simple functions, and completeness. Completeness is proved with a sub-sigma algebra G ⊆ S carried along (`FastCauchyLimit`): a Cauchy sequence of G-measurable Lᵖ functions has a G-measurable limit, built on a G-measurable convergence set and set to zero off it, so G need not be complete. Fatou's lemma for the seminorm (`LpFatou`) carries the Cauchy bounds to the limit. The same statement at G = S is the completeness of Lᵖ, and at a smaller G it shows that the classes with a G-measurable representative form a closed subspace (`LpMeasurableRepresentative`, `LpMeasurableClosed` of analysis/lp_quotient), the subspace conditional expectation projects onto. The rest is carried by analysis/lp_quotient (the Lᵖ class layer and the G-measurable subspace) and analysis/linfinity_space (the L∞ seminorm, its completeness, its classes and L∞ ⊆ Lᵖ).

## Files

- `definitions.go` — the constants of Lᵖ and L∞: the functions, their modules and the class spaces, the norms, the essential supremum, the G-measurable subspace, the integral on L¹ and the real submodule.
- `essential_sup.go` — the essential supremum: least essential bound, attained when finite, zero exactly for functions vanishing almost everywhere.
- `seminorm.go` — the function layer: powers, ‖f‖ₚᵖ as an integral, Hölder, Minkowski, the seminorm and its kernel.
- `density.go` — simple functions are dense in Lᵖ.
- `completeness.go` — Fatou's lemma for the seminorm and the fast Cauchy limit.

## Members

| Entry | Statement |
| --- | --- |
| `LpSeminormDef` | Definition of `lp_seminorm` |
| `LpFunctionsDef` | Definition of `lp_functions` |
| `LpFunctionModuleDef` | Definition of `lp_function_module` |
| `LpModuleDef` | Definition of `lp_module` |
| `LpNormDef` | Definition of `lp_norm` |
| `LpMeasurableSubspaceDef` | Definition of `lp_measurable_subspace` |
| `LpIntegralDef` | Definition of `lp_integral` |
| `EssentialSupDef` | Definition of `essential_sup` |
| `LInfinityFunctionsDef` | Definition of `linfinity_functions` |
| `LInfinityFunctionModuleDef` | Definition of `linfinity_function_module` |
| `LInfinityModuleDef` | Definition of `linfinity_module` |
| `LInfinityNormDef` | Definition of `linfinity_norm` |
| `LpRealModuleDef` | Definition of `lp_real_module` |
| `EssentialSupLeast` | the essential supremum of f is at most every nonnegative C bounding \|f\| almost everywhere |
| `EssentialSupBound` | on a measure space a finite essential supremum bounds \|f\| almost everywhere |
| `EssentialSupZeroIffAE` | on a measure space the essential supremum of f is zero exactly when f vanishes almost everywhere |
| `RealMeasurableRpow` | a positive power of a measurable real function is measurable |
| `LpSeminormNonneg` | `&0 ≤ lp_seminorm(Ω, S, μ, p, f)` |
| `LpPowerIntegral` | for p > 0 and f in Lᵖ, \|f\|ᵖ is integrable with integral ‖f‖ₚᵖ |
| `LpFunctionsOfIntegrablePower` | a measurable function vanishing off Ω whose pth power of modulus is integrable lies in Lᵖ |
| `LpPowerNonnegIntegral` | for p > 0 and f in Lᵖ, \|f\|ᵖ in ⟦0, ∞⟧ is measurable with integral ‖f‖ₚᵖ |
| `LpSeminormZeroIffAE` | on a measure space, for p > 0 and f in Lᵖ, ‖f‖ₚ = 0 exactly when f vanishes almost everywhere |
| `LpHolder` | Hölder's inequality: for conjugate exponents p, q > 1, f in Lᵖ and g in L^q, f·g is integrable and ∫\|f·g\| ≤ ‖f‖ₚ‖g‖_q |
| `LpMinkowski` | Minkowski's inequality: for p ≥ 1 the sum of f and g in Lᵖ lies in Lᵖ, and ‖f + g‖ₚ ≤ ‖f‖ₚ + ‖g‖ₚ |
| `LpSeminorm` | on a measure space, for p ≥ 1, Lᵖ is a submodule of the measurable functions, `lp_seminorm` is a seminorm on it, and its kernel is the null functions |
| `LpDistance` | the distance `lp_seminorm` induces on the functions of Lᵖ is d(f, g) = ‖f − g‖ₚ |
| `SimpleDenseInLp` | on a measure space, for p ≥ 1, every f in Lᵖ is within any ε > 0 of an Lᵖ function taking finitely many values |
| `LpFatou` | Fatou's lemma for the seminorm: a measurable almost-everywhere limit of Lᵖ functions whose seminorms are eventually at most B lies in Lᵖ with seminorm at most B |
| `FastCauchyLimit` | on a measure space, for p ≥ 1 and a sub-sigma algebra G, a Cauchy sequence in Lᵖ of G-measurable functions has a G-measurable limit g in Lᵖ, a subsequence converging to g almost everywhere, and ‖fₙ − g‖ₚ → 0 |
