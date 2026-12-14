# formal_composition — coefficientwise substitution and inversion of formal series

Compose zero-constant series degree by degree. Identify factorial and alternating coefficients, then apply the binomial formula, the formal chain rule and comparison of constants.

Follow the [proof route for H49](../../../../erh_card_graph.md#h49) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `FormalLagrangeTermDef` | `formal_lagrange_term`: (num → real) → (num → real) → num → real |
| `SeriesExpTailDef` | `series_exp_tail`: num → real |
| `SeriesLogTailDef` | `series_log_tail`: num → real |
| `RationalSeriesLiftDef` | `rational_series_lift`: (num → real) → (num → num) → real |
| `FormalSeriesRingDef` | `formal_series_ring`: ring_ops(A) → set(num) → ring_ops((num → num) → A) |
| `FormalTruncationDef` | `formal_truncation`: ring_ops(A) → set(num) → num → ((num → num) → A) → (num → num) → A |
| `FormalComposeDef` | `formal_compose`: ring_ops(A) → set(num) → set(num) → ((num → num) → A) → (num → (num → num) → A) → (num → num) → A |

## Members

| Member | Statement |
|---|---|
| `FiniteVariableSeries` | [R32](../../../../erh_card_graph.md#r32) Formal series in finitely many variables over a commutative ring admit coefficient convolution, variable extension, truncation and substitution by series with zero constant term. — card |
| `FormalExpLog` | [H49](../../../../erh_card_graph.md#h49) Over rational formal series the exponential obeys the addition formula, and exp(X)−1 and log(1+X) are inverse under composition in both orders. — card |
