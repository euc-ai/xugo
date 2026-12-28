# ultrafilter — extension and compact limits of ultrafilters

Extend a family with the finite intersection property to a maximal such family. Its maximality gives the ultrafilter laws. Large sets meet and enlarge: a set containing every common point of two or three large sets is large, three large sets share an index, and a large set has a point. Finitely many tails of the natural numbers share every number beyond the largest of their cutoffs, so the tails have the finite intersection property and extend to an ultrafilter containing every tail.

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
| `UltraUniverse` | The whole index set is large in every ultrafilter. |
| `UltraInhabited` | A large set of an ultrafilter has a point. |
| `UltraSuperset` | A set containing a large set of an ultrafilter is large. |
| `UltraLargeOfTwo` | A set that contains every common point of two large sets of an ultrafilter is large. |
| `UltraLargeOfThree` | A set that contains every common point of three large sets of an ultrafilter is large. |
| `UltraCommonIndex` | Three large sets of an ultrafilter have a common index. |
| `CompactLimit` | An ultrafilter in a compact Hausdorff space has a unique limit. Closed conditions, continuous operations and refinements along projections preserve the limit. |
