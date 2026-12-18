# tensor_blocked_spectrum — blocked comparison and finite modular geometry

Check wires, shared labels, local restrictions, finite sums and powers. Put all algebraic matrices and degeneration coefficients in one finite extension. Apply `ScalarExtension` for invariance and `Degeneration` for degeneration. Use the algebraic subfield of the complex numbers with its inclusion to keep the coefficient type fixed.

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
| `BlockedComparison` | The seeded blocked preorder over E preserves direct sums, site mergers and trivial legs. On rational tensors blocked comparison over E implies unblocked rational modular comparison. — card |
| `ExtendModularPoint` | Blocked comparison over E is equivalent to the inequalities at all blocked modular points. Every rational modular point extends to E, coherently on finite unions. — card |
| `ModularMidpoints` | Every finite sequence of dyadic midpoint requests admits a blocked modular extension preserving all old prices, including repeated sites. — card |
| `MinimalModularPlane` | Every number field E containing i admits a pointwise minimal homogeneous modular plane with H_E(T) = W(S) log φ_S(T) on nondegenerate configurations. — card |
| `AlgebraicTPUpper` | For a nonzero tensor over E, a finite algebraic tensor-price certificate costing p bits implies H_E(T) ≤ p log 2. — card |
