# diagonal_scale — the common scale of the diagonal construction

The common scale the sizes of the diagonal construction are measured in. At scale `T` the budget of `i` units is `diag_budget(T, i) = 2 ^ (i * T)`, and `diagonal_scale_at(a, T, n, L, N, D)` says that the exponent `a` is past `10^5000` and below `T`, that `T^a` lies below the budget of one unit, and that the four sizes are the ones read off `T`: `n` the budget of `10^1000` units, `L` the budget of `10^6` units, `N = 2^L` and `D = N^2`. `DiagonalScale` proves that every exponent `a` past `10^5000` admits the scales `diagonal_scale_at` at every large `T`: cutting `T` into blocks of size `2(a + 1)` bounds `T^a` below `2^T`. A budget whose index is at most `T` is at most `2^(T^2)` (`DiagBudgetDoublyExponential`). [Scale](scale.go)

## Definitions

| Member | Statement |
|---|---|
| `DiagBudgetDef` | `diag_budget`: num → num → num |
| `DiagonalScaleAtDef` | `diagonal_scale_at`: num → num → num → num → num → num → bool |

## Members

### Scale ([scale.go](scale.go))

| Member | Statement |
|---|---|
| `DiagonalScale` | The diagonal construction has a common scale: every exponent past 10^5000 admits the scales at every large T. |

### The budget against T ([budget_doubly_exponential.go](budget_doubly_exponential.go))

| Member | Statement |
|---|---|
| `DiagBudgetDoublyExponential` | The budget 2^(i·T) of a scale is at most 2^(T²) once its index i is at most T. |
