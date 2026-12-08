# linfinity_space — L∞: the essential-supremum seminorm, its classes and the inclusion into Lᵖ

The essentially bounded functions, the measurable functions of finite essential supremum, are the function layer of L∞, quotiented, as every Lᵖ is, by the null functions. On a measure space they form a submodule of the measurable functions, and the essential supremum of |f|, read as a real number, is a seminorm on it whose kernel is the null functions (`LInfinitySeminorm`). A sequence Cauchy for that seminorm converges in it to an essentially bounded function (`LInfinityCauchyLimit`): its countably many Cauchy bounds hold together off one null set, where the sequence is uniformly Cauchy. Their classes form a Banach space inside `ae_module` (`LInfinityBanach`), each class the class of an essentially bounded function whose essential supremum is its norm, and on a finite measure L∞ lies in each Lᵖ (`LInfinityToLp`, read against the Lᵖ class layer of analysis/lp_quotient).

## Files

- `linfinity.go` — the L∞ seminorm and its Cauchy limits.
- `classes.go` — the class layer: completeness of L∞, representatives and norms of classes, and the inclusion of L∞ in Lᵖ on a finite measure.

## Members

| Entry | Statement |
| --- | --- |
| `LInfinitySeminorm` | on a measure space the essential supremum is a seminorm on the essentially bounded functions, its kernel is the null functions, and its Cauchy sequences converge in it |
| `LInfinityCauchyLimit` | a sequence Cauchy for the essential-supremum seminorm converges in it to an essentially bounded function |
| `LInfinityBanach` | on a measure space the L∞ classes form a complex Banach space inside `ae_module` |
| `LInfinityClassRepresentative` | on a measure space every class of L∞ is the almost-everywhere class of an essentially bounded function |
| `LInfinityNormClass` | on a measure space the class of an essentially bounded f lies in L∞, with norm the essential supremum of f |
| `LInfinityToLp` | on a finite measure space, for p ≥ 1, L∞ lies in Lᵖ with ‖Q‖ₚ ≤ μ(Ω)^(1/p)·‖Q‖∞ |
