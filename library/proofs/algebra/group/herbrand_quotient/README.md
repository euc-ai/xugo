# herbrand_quotient — cyclic modules and Herbrand quotients

Join the degree-zero Tate quotient and norm-kernel quotient to cyclic cohomology using the connecting maps. Check finiteness along the periodic exact sequence and take alternating products of orders. Compute each transitive orbit separately.

Follow the [proof route for H20](../../../../erh_card_graph.md#h20) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `HerbrandActionDef` | `herbrand_action`: group_ops(A) → A → group_ops(B) → (A → B → B) → bool |
| `HerbrandQuotientDef` | `herbrand_quotient`: group_ops(A) → A → group_ops(B) → (A → B → B) → real → bool |

## Members

| Member | Statement |
|---|---|
| `HerbrandQuotient` | [H20](../../../../erh_card_graph.md#h20) The cyclic Herbrand quotient is multiplicative in short exact sequences with finite cohomology quotients. It equals one on finite modules and has the permutation lattice formula. — card |
