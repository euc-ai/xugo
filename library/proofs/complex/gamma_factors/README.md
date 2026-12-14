# gamma_factors — the gamma integral, its reciprocal and functional equations

Control both tails uniformly on compact sets, absorbing log t for differentiation. Use the Euler approximants to exclude zeros in the right half-plane. Continue the reciprocal by the recurrence.

Follow the [proof route for Z07](../../../erh_card_graph.md#z07) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `GammaPartialDef` | `gamma_partial`: complex → num → complex |
| `GammaMellinDef` | `gamma_mellin`: complex → complex |
| `EulerGammaDef` | `euler_gamma`: complex → complex |
| `GammaRealPlaceDef` | `gamma_real_place`: complex → complex |
| `GammaComplexPlaceDef` | `gamma_complex_place`: complex → complex |

## Members

| Member | Statement |
|---|---|
| `EulerGammaBound` | [Z20](../../../erh_card_graph.md#z20) For σ = Re s > 0 the Euler approximants tend to the gamma integral and their reciprocal moduli are bounded by ∣s∣ exp(σ + ∣s∣²). — card |
| `GammaFactors` | [Z07](../../../erh_card_graph.md#z07) The gamma function has the Mellin integral, recurrence, meromorphic continuation, no zeros and an entire reciprocal. The real and complex factors are π^(−s/2)Γ(s/2) and 2(2π)^(−s)Γ(s). — card |
