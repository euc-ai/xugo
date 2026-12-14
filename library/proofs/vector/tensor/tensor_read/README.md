# tensor_read — the incremental price of reading a signal

Induct on the least relation closed under the rules. Pass to a common lower profile for addition. Expand a biadditive operation share by share, use G10 to replace each infimal convolution of supports by the support of the intersection and commute finite minima with the infimum. Merge two certificates for one signal by maximum using R06. Carry each projection along the successive share products and telescope the independent costs.

Follow the [proof route for R07](../../../../erh_card_graph.md#r07) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ReadCoverDef` | `read_cover`: num → (num → set(num → real)) → ((num → real) → real) → bool |
| `SharedSignalDef` | `shared_signal`: group_ops(B) → set(num) → ((num → real) → num → num → num) → (num → B) → num → (num → set(num → real)) → set(num) → ((num → real) → num → num → num) → bool |
| `ReadCostDef` | `read_cost`: ring_ops(A) → (site_tensor(A, num → real) → real) → group_ops(B) → set(num) → ((num → real) → num → num → num) → (num → B) → ((num → real) → real) → real |
| `KnowledgeDef` | `knowledge`: ring_ops(A) → (site_tensor(A, num → real) → real) → group_ops(B) → set(num) → ((num → real) → num → num → num) → (num → B) → ((num → real) → real) → bool |
| `LinearViewDef` | `linear_view`: num → num → (num → num → num) → set(num) → (num → num → real) → (num → num → num) → num → num → num |
| `ReadGroupDef` | `read_group`: num → group_ops(B) → bool |
| `ReadableProfileDef` | `readable_profile`: ((num → real) → real) → bool |
| `JointReadDef` | `joint_read`: set(num) → ((num → real) → num → num → num) → (num → group_ops(B)) → (num → num → B) → (num → (num → real) → real) → num → (num → set(num)) → (num → ((num → real) → num → num → num)) → (num → num → num) → (num → num) → (num → num → set(num → real)) → bool |
| `JointBillDef` | `joint_bill`: ring_ops(A) → (site_tensor(A, num → real) → real) → (num → group_ops(B)) → (num → num → B) → (num → (num → real) → real) → num → (num → set(num)) → (num → ((num → real) → num → num → num)) → (num → num → num) → (num → num) → (num → num → set(num → real)) → real |
| `LinearCopiesDef` | `linear_copies`: set(num) → ((num → real) → num → num → num) → num → num → (num → num → num) → set(num) → (num → num → real) → (num → num → num) → ((num → real) → num → num → num) → bool |
| `ReadDerivationDef` | `read_derivation`: num → set(num) → ((num → real) → num → num → num) → (group_ops(B) → (num → B) → ((num → real) → real) → bool) → bool |
| `ReadProvableDef` | `read_provable`: num → set(num) → ((num → real) → num → num → num) → group_ops(B) → (num → B) → ((num → real) → real) → bool |
| `DepthRulesDef` | `depth_rules`: ring_ops(A) → num → (A → ((num → real) → real) → bool) → bool |
| `SignalRingDef` | `signal_ring`: ring_ops(A) → ring_ops(num → A) |
| `FormalDepthDef` | `formal_depth`: ring_ops(A) → num → (A → ((num → real) → real) → bool) → A → ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `MarginalRead` | [R06](../../../../erh_card_graph.md#r06) For two finite lists of linear forms on a tuple modulo a prime power, the cost of adding the second list after the first is largest for a freely ranging central tuple. — card |
| `ReadBaseline` | [R03](../../../../erh_card_graph.md#r03) For additive shares of the zero signal in a finite abelian group G, the baseline is log(card G) times the half-arc integral of the sum of the supports minus their minimum. — card |
| `FiniteRead` | [R04](../../../../erh_card_graph.md#r04) The baseline-subtracted read increment is nonnegative, depends only on the profile and increases by at most log(card G) times the integral of the positive profile difference. — card |
| `FreshRead` | [R05](../../../../erh_card_graph.md#r05) Reading a fresh group label held on U at profile f costs log(card G) times the half-arc integral of the positive part of f−h_U. — card |
| `Knowledge` | [R07](../../../../erh_card_graph.md#r07) Every finite family certified by the holding, constant, additive, biadditive, weakening and merging rules has zero joint normalized read cost in every extension preserving the original labels. — card |
| `FormalDepth` | [R24](../../../../erh_card_graph.md#r24) Formal depth is closed under the depth rules and transports along ring maps preserving the seeds. Adjoining a polynomial variable u realizes the exact split x=u+(x−u). — card |
