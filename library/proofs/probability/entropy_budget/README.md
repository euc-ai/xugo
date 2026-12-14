# entropy_budget — entropy bounds for perturbations

Take the tangent at k = D exp(−u). Use Jensen for finite weighted means and infima of tangent bounds for integrals. A linear bound avoids having to select a measurable optimizing partition.

Follow the [proof route for P11](../../../erh_card_graph.md#p11) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `EntropyCostDef` | `entropy_cost`: real → real → real → real |

## Members

| Member | Statement |
|---|---|
| `EntropyBudget` | [P11](../../../erh_card_graph.md#p11) For D > 0 the cost kh + k log(eD/k) extends continuously by zero at k = 0, is concave on k ≥ 0 and is at most (h+u)k + D exp(−u) for every u. — card |
