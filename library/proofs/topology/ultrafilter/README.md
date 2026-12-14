# ultrafilter — extension and compact limits of ultrafilters

Intersect the closures of the large sets. Use disjoint neighbourhoods for uniqueness. For a refinement, combine inverse images with the new constraints and check finite satisfiability before extending. Distinguish a directed tail filter from a fixed free ultrafilter on the naturals.

Follow the [proof route for P02](../../../erh_card_graph.md#p02) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `UltraOnDef` | `ultra_on`: set(set(I)) → bool |
| `UltraLimitDef` | `ultra_limit`: set(set(I)) → set(set(A)) → (I → A) → A → bool |

## Members

| Member | Statement |
|---|---|
| `FilterExtension` | [P01](../../../erh_card_graph.md#p01) Every family with the finite intersection property extends to an ultrafilter. In particular there is a free ultrafilter on the natural numbers containing every tail. — card |
| `CompactLimit` | [P02](../../../erh_card_graph.md#p02) An ultrafilter in a compact Hausdorff space has a unique limit. Closed conditions, continuous operations and refinements along projections preserve the limit. — card |
