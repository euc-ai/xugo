# ordered_windows — ordered factors in noncommutative rings with square-zero slots

Compile the polarized bit identity into insertion templates. Apply C02 only to whole commuting letters. Preserve the fast pad syntactically by C14. Sum the templates, track the low and pad counts separately and bound leaves by exp(B^30) and mass by exp(m B^30). The window test leaves full credit plus a slow remainder.

Follow the [proof route for C04](../../../../erh_card_graph.md#c04) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ClockBlockDef` | `clock_block`: ring_ops(A) → num → (num → num → A) → bool |
| `SlotProductDef` | `slot_product`: ring_ops(A) → (set(num) → A) → (set(num) → A) → set(num) → A |
| `SlotUnitDef` | `slot_unit`: ring_ops(A) → set(num) → (set(num) → A) → bool |
| `SlotWindowDef` | `slot_window`: ring_ops(A) → set(num) → (set(num) → A) → set(set(num)) → bool |
| `ForcesPadDef` | `forces_pad`: set(set(num)) → set(num) → bool |
| `MatrixAgreeDef` | `matrix_agree`: num → (num → num → A) → (num → num → A) → bool |
| `ClockIdentityDef` | `clock_identity`: ring_ops(A) → num → set(num) → num → num → A |
| `ClockConvolutionDef` | `clock_convolution`: ring_ops(A) → num → (set(num) → num → num → A) → (set(num) → num → num → A) → set(num) → num → num → A |
| `SlotCountsDef` | `slot_counts`: (num → num) → set(num) → num → num |
| `ClockScalarDef` | `clock_scalar`: ring_ops(A) → int → A → A |
| `ClockPartitionDef` | `clock_partition`: num → (num → real → bool) → bool |
| `EndSlotDef` | `end_slot`: ring_ops(A) → num → set(num) → (set(num) → num → num → A) → num → bool → (num → num → A) → set(num) → num → num → A |
| `BitCoefficientDef` | `bit_coefficient`: num → num → int |
| `ClockTreeDef` | `clock_tree`: num → num → (num → num → num) → num → bool |
| `ClockMetricsDef` | `clock_metrics`: num → (num → real) → real → (num → num → num) → num → (num → num) → (num → num) → (num → num) → (num → num) → set(num) → bool |
| `ClockHomogeneousDef` | `clock_homogeneous`: (num → num → num) → num → num → bool |
| `ClockZDef` | `clock_z`: (num → num → num) → num → int |
| `ClockUpdateDef` | `clock_update`: ring_ops(A) → num → set(num) → (num → real) → (set(num) → num → num → A) → real → bool → set(num) → num → num → A |
| `ClockParametersDef` | `clock_parameters`: num → num → num → num → num → real → real → bool |
| `ClockSeriesDef` | `clock_series`: ring_ops(A) → num → set(num) → (set(num) → num → num → A) → bool |
| `ClockEqualDef` | `clock_equal`: ring_ops(A) → num → set(num) → (set(num) → num → num → A) → (set(num) → num → num → A) → bool |
| `ClockGradingDef` | `clock_grading`: ring_ops(A) → num → (num → num → (num → num → A) → bool) → bool |
| `ClockEvaluationDef` | `clock_evaluation`: ring_ops(A) → num → (num → num → num) → num → (num → num → num → A) → (num → num → num → A) → bool |
| `SlopeSupportDef` | `slope_support`: ring_ops(A) → num → set(num) → (num → real) → (set(num) → num → num → A) → (real → bool) → bool |
| `PolarizedWordDef` | `polarized_word`: ring_ops(A) → num → set(num) → (num → num → num → A) → (set(num) → num → num → A) → bool |
| `WindowInverseDef` | `window_inverse`: ring_ops(A) → num → set(num) → (set(num) → num → num → A) → (set(num) → num → num → A) → bool |
| `ClockTestDef` | `clock_test`: ring_ops(A) → num → num → num → (num → real) → real → real → (num → num → num → A) → (num → num → (num → num → A) → bool) → bool |
| `ClockValueDef` | `clock_value`: ring_ops(A) → num → (num → num → num) → num → (num → num → num → A) → (num → num → A) |
| `ClockFactorsDef` | `clock_factors`: ring_ops(A) → num → set(num) → (num → real) → (set(num) → num → num → A) → num → (num → real → bool) → (num → (set(num) → num → num → A)) → (num → (set(num) → num → num → A)) → bool |
| `ClockCriterionDef` | `clock_criterion`: ring_ops(A) → num → num → num → (num → real) → real → real → (num → num → num → A) → num → (num → num → A) → bool |
| `ClockFormulaDef` | `clock_formula`: ring_ops(A) → num → num → num → num → num → num → real → real → (num → real) → (num → num → num) → num → bool |

## Members

| Member | Statement |
|---|---|
| `BlockOperators` | [C11](../../../../erh_card_graph.md#c11) Finite block products and ordered square-zero convolutions are associative over a unital ring. Equal slot colors reduce convolution to multiplicities weighted by the number of subset choices. — card |
| `OrderedFactorization` | [C01](../../../../erh_card_graph.md#c01) Every unit series has a unique descending factorization by slope intervals. Inverses retain their support and a common interval has the same factor in any two partitions. — card |
| `ForcedExpression` | [C13](../../../../erh_card_graph.md#c13) Integer diagonals, single blocks, addition and composition admit a unique matrix evaluation with syntactic costs and fast-pad witnesses. Homogeneity controls central rescaling of every low and pad letter. — card |
| `SlotCancellation` | [C02](../../../../erh_card_graph.md#c02) For a chosen slot of a polarized commuting word, discard every block strictly on one chosen side of a window without changing its inverse factor. If no block survives, the full coefficient vanishes. — card |
| `FastSlowNewton` | [C16](../../../../erh_card_graph.md#c16) The two-sided noncommutative Newton iteration doubles the correct degree at each step. Beyond twice the truncation parameter it gives both threshold factors and their inverses. — card |
| `BitIdentity` | [C03](../../../../erh_card_graph.md#c03) An idempotent bit is the sum of the prescribed binomial slow terms and inverse fast coefficients of orders k through 2k−1. The scalar coefficients are bounded by 2·3^(2k−1). — card |
| `PackedNewton` | [C14](../../../../erh_card_graph.md#c14) A middle-window coefficient with a designated pad has a packed expression forcing a fast pad. Its leaves grow at most linearly in degree times the round budget and its mass at most exponentially in degree with that base. — card |
| `CorrectionFormula` | [C04](../../../../erh_card_graph.md#c04) One correction expression passes the multiplicity test for every assignment of letters in the ring. It forces a fast pad, has degree at most 2k, low degree at most d−m, scaled degree d, and satisfies both exponential budgets. — card |
