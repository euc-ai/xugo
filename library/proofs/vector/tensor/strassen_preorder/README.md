# strassen_preorder — asymptotic comparison in preordered semirings

Compactness gives a uniform relative gap. Choose a favorable power with one natural-number factor. Keep only one copy of that factor through iteration and use a natural-number bound on x for the remaining exponents.

Follow the [proof route for G35](../../../../erh_card_graph.md#g35) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `StrassenOrderDef` | `strassen_order`: set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → bool |
| `StrassenCharacterDef` | `strassen_character`: set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → (A → real) → bool |
| `SubexpCopiesDef` | `subexp_copies`: set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → A → A → bool |

## Members

| Member | Statement |
|---|---|
| `AsymptoticCancellation` | [G33](../../../../erh_card_graph.md#g33) Subexponential-copy comparison is an idempotent compatible preorder allowing cancellation of common summands and nonzero common factors. — card |
| `SeparatingCharacter` | [G34](../../../../erh_card_graph.md#g34) If a fails subexponential-copy comparison with b, a monotone semiring character takes a strictly larger value on a. — card |
| `StrassenPreorder` | [G14](../../../../erh_card_graph.md#g14) For a Strassen preorder on a commutative semiring, comparison by every monotone character is equivalent to power comparison with a subexponential number of copies. — card |
| `StrictCopies` | [G35](../../../../erh_card_graph.md#g35) Strict comparison at every normalized spectral point yields one positive copy bound C with xᵏ ≤ C yᵏ for every positive k. — card |
