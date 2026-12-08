# lp_quotient — the Lᵖ classes in the almost everywhere quotient

The quotient is by the null functions for every p, so each Lᵖ carrier, and L∞, is a subset of one class space, `ae_module(Ω, S, μ)` of measure/almost_everywhere_function. This chapter is the Lᵖ class layer and the G-measurable subspace: what analysis/lp_space proves for functions is carried to classes through the seminorm quotient of analysis/hilbert_space. The seminorm is the norm of a class and every class has a representative; the integral descends to L¹; on a finite measure the Lᵖ spaces are nested; completeness passes to the quotient; and the classes with a G-measurable representative form a closed subspace (`LpMeasurableRepresentative`, `LpMeasurableClosed`), the subspace conditional expectation projects onto. The classes of L∞, and its inclusion in Lᵖ, are analysis/linfinity_space's.

## Files

- `quotient.go` — the class layer: representatives, norms of classes, completeness of Lᵖ, the integral on L¹, the nesting of Lᵖ spaces, the real submodule.
- `measurable_subspace.go` — the classes with a G-measurable representative.

## Members

| Entry | Statement |
| --- | --- |
| `LpNormClass` | on a measure space, for p ≥ 1, the class of f in Lᵖ lies in the Lᵖ class space with norm ‖f‖ₚ |
| `LpClassDistance` | on a measure space, for p ≥ 1 and f, g in Lᵖ, the classes of f and g lie ‖f − g‖ₚ apart in the Lᵖ class space |
| `LpClassRepresentative` | on a measure space, for p ≥ 1, every class of Lᵖ is the almost-everywhere class of a p-integrable function |
| `LpBanach` | on a measure space, for p ≥ 1, the Lᵖ classes form a complex Banach space inside `ae_module` |
| `IntegralOnClasses` | on a measure space the integral descends to a module homomorphism from L¹ to ℂ, agreeing with the integral of a representative and bounded by the L¹ norm |
| `LpSeminormNested` | on a finite measure space, for 0 < p ≤ q, every f in L^q lies in Lᵖ and ‖f‖ₚ ≤ μ(Ω)^(1/p − 1/q)·‖f‖_q |
| `LpNested` | on a finite measure space, for 1 ≤ p ≤ q, the L^q classes lie in Lᵖ with ‖Q‖ₚ ≤ μ(Ω)^(1/p − 1/q)·‖Q‖_q |
| `LpMeasurableRepresentative` | on a measure space, for p ≥ 1 and a sub-sigma algebra G, a class lies in the G-measurable subspace exactly when it has a G-measurable p-integrable representative |
| `LpMeasurableClosed` | on a measure space, for p ≥ 1 and a sub-sigma algebra G, the classes with a G-measurable representative form a closed submodule of Lᵖ |
| `LpRealSubmodule` | on a measure space, for p ≥ 1, the Lᵖ classes form a module over the reals |
