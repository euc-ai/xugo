# tensor_envelope — local envelopes, shared labels and finite sampling

Use A13 to obtain the price laws with the original cost bound at every place. Choose the samples after fixing the test, so different tests may use different families.

Follow the [proof route for A04](../../../../erh_card_graph.md#a04) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TensorMinorantDef` | `tensor_minorant`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → (site_tensor(complex, num → real) → real) → bool |
| `TensorHullCostsDef` | `tensor_hull_costs`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → set(num → real) → real → site_tensor(complex, num → real) → set(real) |
| `TensorHullDef` | `tensor_hull`: field_ops(complex) → set(complex) → real → (site_tensor(complex, num → real) → real) → set(num → real) → real → site_tensor(complex, num → real) → real |
| `TensorTightDef` | `tensor_tight`: (site_tensor(complex, num → real) → real) → (site_tensor(complex, num → real) → real) → num → bool |
| `CapZeroMaskDef` | `cap_zero_mask`: num → num → (num → num) → (num → num) → (num → num) → (num → num) → bool |

## Members

| Member | Statement |
|---|---|
| `CapZeroSumMask` | [A92](../../../../erh_card_graph.md#a92) A zero-sum mask encodes n copies of a label. With equal side labels its zero sum requires precisely equality at the added point and equality at both wire ends. This gives an algebraic three-site shared-label certificate. — card |
| `IntegralCapRelay` | [A50](../../../../erh_card_graph.md#a50) One cap relay has an integral kernel and restriction with a controlled algebraic price and arbitrarily small loss per copy. — card |
| `SubadditiveHull` | [A18](../../../../erh_card_graph.md#a18) A local candidate p₀ and positive width w define a subadditive envelope u of exponential costs over ordinary sums and a normalized orbit cone. — card |
| `OrbitExtraction` | [A19](../../../../erh_card_graph.md#a19) For a target X the normalized orbit cone contains a multiplicative q such that q(X) < b implies u(Xⁿ) < bⁿ eventually. — card |
| `EnvelopeMinorant` | [A12](../../../../erh_card_graph.md#a12) For each nonzero X there is a minorant m = w log q ≤ p₀ additive on products, monotone under integral restrictions and satisfying a soft upper bound on ordinary sums. Every B > m(X) is eventually attainable by finite decompositions of Xⁿ. — card |
| `LocalAffordableSplit` | [A93](../../../../erh_card_graph.md#a93) For a nonzero integral test, a finite set of finite places and λ > 0 there are local samples bounded by the original costs with an ordinary-sum bound and nonnegative product score on the test. — card |
| `WireConcatenationTight` | [A48](../../../../erh_card_graph.md#a48) For any fixed nonzero integral test all wires can attain their H prices simultaneously while the score including its archimedean term remains nonnegative. — card |
| `CapRelaySharedTight` | [A49](../../../../erh_card_graph.md#a49) For cost-dominated local samples attaining all wire prices, a shared label on any nonempty finite configuration S has price exactly W(S) log #I. — card |
| `UpgradeLocalPrice` | [A13](../../../../erh_card_graph.md#a13) The same samples satisfying wire and shared-label equality obey the exact local direct-sum law and integral monotonicity while retaining the placewise upper bounds and the finite weighted comparison. — card |
| `LocalSelection` | [A04](../../../../erh_card_graph.md#a04) Given H over a field containing i, a positive λ, finitely many finite places and a nonzero integral test, one family of local samples satisfies the finite product inequality. — card |
