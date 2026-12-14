# tensor_blocked_spectrum — blocked comparison and finite modular geometry

Check wires, shared labels, local restrictions, finite sums and powers. Put all algebraic matrices and degeneration coefficients in one finite extension. Apply G02 for invariance and G03 for degeneration. Use the algebraic subfield of the complex numbers with its inclusion to keep the coefficient type fixed.

Follow the [proof route for A51](../../../../erh_card_graph.md#a51) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `ModularSeedDef` | `modular_seed`: num → num → (num → num) → bool |
| `ModularPieceDef` | `modular_piece`: (num → num) → num → num → (num → num) → (num → num) |
| `ModularBlockWordDef` | `modular_block_word`: (num → num) → num → num → (num → num) → (num → num) |
| `ModularBlockMapDef` | `modular_block_map`: set(B) → num → num → (num → num) → set((B → (num → num) → (num → num) → complex)) → (B → (num → num) → (num → num) → complex) → bool |
| `BlockedPreorderDef` | `blocked_preorder`: field_ops(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool |
| `BlockedPointDef` | `blocked_point`: field_ops(complex) → set(B) → (site_tensor(complex, B) → real) → bool |
| `BlockedPlaneDef` | `blocked_plane`: field_ops(complex) → (site_tensor(complex, num → real) → real) → bool |
| `BlockedMinimalDef` | `blocked_minimal`: field_ops(complex) → (site_tensor(complex, num → real) → real) → bool |
| `AlgebraicTensorRingDef` | `algebraic_tensor_ring`: ring_ops(complex) |
| `AlgebraicTensorQuoteDef` | `algebraic_tensor_quote`: set(num → real) → site_tensor(complex, num → real) → real → bool |

## Members

| Member | Statement |
|---|---|
| `BlockedComparison` | [A20](../../../../erh_card_graph.md#a20) The seeded blocked preorder over E preserves direct sums, site mergers and trivial legs. On rational tensors blocked comparison over E implies unblocked rational modular comparison. — card |
| `ExtendModularPoint` | [A40](../../../../erh_card_graph.md#a40) Blocked comparison over E is equivalent to the inequalities at all blocked modular points. Every rational modular point extends to E, coherently on finite unions. — card |
| `ModularMidpoints` | [A41](../../../../erh_card_graph.md#a41) Every finite sequence of dyadic midpoint requests admits a blocked modular extension preserving all old prices, including repeated sites. — card |
| `MinimalModularPlane` | [A21](../../../../erh_card_graph.md#a21) Every number field E containing i admits a pointwise minimal homogeneous modular plane with H_E(T) = W(S) log φ_S(T) on nondegenerate configurations. — card |
| `AlgebraicTPUpper` | [A51](../../../../erh_card_graph.md#a51) For a nonzero tensor over E, a finite algebraic tensor-price certificate costing p bits implies H_E(T) ≤ p log 2. — card |
