# local_norm_index — norm subgroups of local fields

For n = ef and m > v_F(p)/(p−1), write a in n𝔭ᵐ as nx. The norm of the embedded exp(x) is exp(a), giving an open subgroup. The local Herbrand quotient gives the index. When e = 1 the valuation quotient accounts for it all.

Follow the [proof route for H12](../../../../../erh_card_graph.md#h12) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `AdicSeriesDef` | `adic_series`: field_ops(complex) → (complex → int) → (num → complex) → complex → bool |
| `AdicExponentialDef` | `adic_exponential`: field_ops(complex) → complex → num → complex |
| `AdicLogarithmDef` | `adic_logarithm`: field_ops(complex) → complex → num → complex |
| `AdicDeepDef` | `adic_deep`: field_ops(complex) → set(complex) → num → bool |
| `AdicPrincipalDef` | `adic_principal`: field_ops(complex) → set(complex) → num → set(complex) |

## Members

| Member | Statement |
|---|---|
| `CyclicNormalBasis` | [H44](../../../../../erh_card_graph.md#h44) A cyclic extension of degree n in characteristic zero has a normal basis consisting of the n conjugates of one element. — card |
| `UltrametricSubstitution` | [H50](../../../../../erh_card_graph.md#h50) In a complete discretely valued field with v(p) = e, the exponential addition law and both inverse compositions can be evaluated at depth m > e/(p−1). — card |
| `DeepPrincipalUnits` | [H25](../../../../../erh_card_graph.md#h25) With v(p) = e and n > e/(p−1), exponential and logarithm are inverse equivariant group isomorphisms between 𝔭ⁿ and 1 + 𝔭ⁿ in the completion. — card |
| `LocalHerbrand` | [H26](../../../../../erh_card_graph.md#h26) For a finite cyclic local extension the Herbrand quotient is one on units and the extension degree on the multiplicative group. The norm kernel is the image of σ−1. — card |
| `LocalNorm` | [H12](../../../../../erh_card_graph.md#h12) In a cyclic local extension the norm image is open, has index ef and contains all base units as unit norms in the unramified case. — card |
