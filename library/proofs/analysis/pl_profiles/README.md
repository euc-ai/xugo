# pl_profiles — piecewise linear profiles and their convolutions

Write each input as a finite minimum of convex affine maxima. Each pair is bounded below, so apply G25 and take the finite minimum. Use the same split in each direction to compare perturbations. Only the finite minimum needs to commute with the infimum.

Follow the [proof route for G26](../../../erh_card_graph.md#g26) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TapMaximumDef` | `tap_maximum`: set(num → real) → (num → real) → real |
| `PlProfileDef` | `pl_profile`: ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `LatticeProfile` | [G24](../../../erh_card_graph.md#g24) Finite piecewise-linear profiles are globally Lipschitz and closed under addition, negation, translation, reflection and scalar changes of argument. — card |
| `MatchingTaps` | [G25](../../../erh_card_graph.md#g25) A bounded-below infimal convolution of two finite affine maxima is a finite affine maximum. Each output slope has matching barycentric representations on the two input tables, with the two weighted intercepts added. — card |
| `ProfileConvolution` | [G26](../../../erh_card_graph.md#g26) A convolution of piecewise-linear profiles bounded below at one point is everywhere finite, attained and piecewise linear. Uniform perturbations add their error bounds. — card |
