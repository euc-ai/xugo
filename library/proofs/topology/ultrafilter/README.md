# ultrafilter — extension and compact limits of ultrafilters

Extend a family with the finite intersection property to a maximal such family. Its maximality gives the ultrafilter laws. Finitely many tails of the natural numbers share every number beyond the largest of their cutoffs, so the tails have the finite intersection property and extend to an ultrafilter containing every tail.

In a compact space, intersect the closed sets whose inverse images lie in the ultrafilter. Compactness gives a common point. Applying the ultrafilter alternative to the preimage of each closed complement shows that every open neighbourhood of this point has large preimage. Disjoint neighbourhoods give uniqueness in a Hausdorff space. Continuous maps and refinements transport the neighbourhood condition by inverse image.

## Definitions

| Member | Statement |
|---|---|
| `UltraOnDef` | `ultra_on`: set(set(I)) → bool |
| `UltraLimitDef` | `ultra_limit`: set(set(I)) → set(set(A)) → (I → A) → A → bool |

## Members

| Member | Statement |
|---|---|
| `FilterExtension` | Every family with the finite intersection property extends to an ultrafilter. In particular some ultrafilter on the natural numbers contains every tail. |
| `UltraFiniteMeet` | An ultrafilter holds the meet of finitely many of its sets. |
| `CompactLimit` | An ultrafilter in a compact Hausdorff space has a unique limit. Closed conditions, continuous operations and refinements along projections preserve the limit. |
