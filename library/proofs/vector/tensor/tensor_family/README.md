# tensor_family — sums of tensor families and truncations of numbered legs

The sum of a finite family takes the union of its labels at each site.
At a word its coefficient is the sum of the coefficients there.
The binary `site_sum` keeps the labels of its first summand. For a
nonempty family with common labels, [inserting one term](site_family_sum.go)
gives the binary sum with that term first. The empty family has empty
label sets, even off the sites where a tensor needs the singleton
default.

Juxtaposition places two tensors on consecutive blocks of numbered
legs. Truncation at level n leaves each finite alphabet alone and
intersects each infinite alphabet with `number_labels(n)`.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `SiteFamilySumDef` | `site_family_sum`: ring_ops(A) → set(D) → (D → site_tensor(A, B)) → site_tensor(A, B) |
| `SiteJuxtaposeDef` | `site_juxtapose`: ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) → site_tensor(A, num) |
| `SiteTruncateDef` | `site_truncate`: ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) |
| `LabelCutDef` | `label_cut`: num → (num → num → num) → num → num → num, a choice of labels kept on the legs below m, the empty label past them |
| `SiteTappedDef` | `site_tapped`: ring_ops(A) → num → num → num → site_tensor(A, num) → ((num → num → num) → num) → site_tensor(A, num), T with k taps of g after its legs below m, among the labels of the numbers below q |

## Sums ([site_family_sum.go](site_family_sum.go))

| Member | Statement |
|---|---|
| `SiteFamilySumCoeff` | The sum of a family has, at every choice of labels, the sum of its members' coefficients. |
| `SiteFamilySumOneTerm` | Where every member but one of a finite family of tensors vanishes at a choice of labels, the sum of the family reads there that member's coefficient. |
| `SiteFamilySumLabels` | The sum of a nonempty family with common labels has those labels. |
| `SiteFamilySumCongruence` | A sum of a family of tensors reads the family on its index set only. |
| `SiteFamilySumSingle` | The sum of a family of tensors over one index is the tensor at that index. |
| `SiteFamilySumOn` | A finite nonempty sum of tensors on S is a tensor on S. |
| `SiteFamilySumInsert` | A fresh term with the common labels of a finite nonempty family adds by `site_sum` when all coefficients lie in the ring. |
| `SiteFamilySumDisjointUnion` | The sum of a family with common labels over the union of two disjoint finite index sets, the first nonempty, is the `site_sum` of the two sums when all coefficients lie in the ring. |
| `SiteFamilySumCut` | If each T(e) is U(e) cut down to its own labels (`site_cut`) and the T(e) share one format, the sum of the T(e) is the sum of the U(e) cut down to its labels. |
| `SiteFamilySumMap` | A site map applied to every member of a finite nonempty family of tensors on J with common labels and summed is the same site map applied to the sum of the family. |

## Truncation ([site_truncate.go](site_truncate.go))

| Member | Statement |
|---|---|
| `SiteTruncateFinite` | A tensor with finitely many labels on every leg is its own truncation at every level. |
| `SiteTruncateFiniteLeg` | A leg with finitely many labels keeps them under truncation. |
| `SiteTruncateLegLabels` | A leg of one tensor and a leg of another with the same labels have the same labels after the two tensors are truncated at one level. |
| `SiteTruncateLabelsFinite` | Every leg of a truncation has finitely many labels. |
| `SiteTruncateCoeff` | Where a truncation is not zero it keeps the tensor's coefficient, which is not zero. |
| `SiteTruncateCoeffAtLabels` | At a choice of its own labels a truncation has the coefficient of the tensor it truncates. |
| `SiteTruncateCoeffIn` | A truncation of a tensor with coefficients in a commutative ring has its coefficients in the ring. |
| `SiteTruncateCut` | The truncation at a lower level is the truncation at a higher level cut down to its own labels (`site_cut`). |
| `SiteTruncateOnBelow` | Lowering the level keeps a truncation a tensor on J once the infinite legs lie in J. |
| `SiteTruncateFamilySum` | Truncating the sum of a finite nonempty family with common labels is summing the truncations. |
| `SiteTruncateJuxtapose` | At every level, truncation commutes with setting two tensors side by side, for tensors on numbered legs whose coefficients lie in the field, the first with its infinite legs below m. |

## Side by side ([site_juxtapose.go](site_juxtapose.go))

| Member | Statement |
|---|---|
| `SiteJuxtaposeOn` | A tensor on the legs below m beside a tensor on the legs below n is a tensor on the legs below m + n. |
| `SiteJuxtaposeNonzero` | Over an integral domain, a nonzero tensor on the legs below m beside a nonzero tensor on the legs below n is nonzero. |
| `SiteJuxtaposeWords` | The basis tensor at a word that carries the empty label from the leg m on, beside the basis tensor at a second word, is the basis tensor at the first word on the legs below m followed by the second. |
| `SiteJuxtaposeAssoc` | Setting three tensors on numbered legs side by side does not depend on which two are set side by side first, for coefficients in a commutative ring. |
| `SiteJuxtaposeChoiceSplit` | A choice of the labels of T beside U at the indices standing at a site s, T's indices placed by z₁ and U's after them by z₂, splits into a choice of T's labels at the indices z₁ sends to s and one of U's at those z₂ sends there. |
| `SiteJuxtaposeChoiceJoin` | A choice of T's labels at the indices z₁ sends to s and one of U's at those z₂ sends there join into a choice of the labels of T beside U at the indices standing at s, and where T has the empty label alone past its indices the join splits back into the two. |

## Taps ([tapped_tensor.go](tapped_tensor.go))

T with k taps of g, `site_tapped(R, m, q, k, T, g)`: the tensor on m + k legs whose first m legs are T's and whose legs m to m + k − 1 each carry the label of g at the choice cut at m, `label_cut(m, y)`. Its two general facts are those of a tensor extended by conditioned legs (`site_tensor.ConditionedLegsOn`, `site_tensor.ConditionedLegsNonzero`).

| Member | Statement |
|---|---|
| `LabelCutTwice` | A choice of labels cut at n and then at m ≤ n is the choice cut at m. |
| `TappedTensorNone` | T with no tap is T, for T a tensor on the legs below m. |
| `TappedTensorOn` | T with k taps of g, g below q wherever T does not vanish, is a tensor on its m + k legs. |
| `TappedTensorNonzero` | T with k taps of g is not zero where T is not. |
| `TappedTensorStep` | The coefficients of T with k + 1 taps are those of T with k taps and one more tap after them. |
| `SiteTappedOnce` | T with one tap of g has T's labels below m and the labels of the numbers below q at m; its coefficient is T's at the choice cut at m where the leg m carries the label of g there and the empty label lies past it, and zero elsewhere. |
| `SiteTappedOnceExt` | A tensor on the legs below m + 1 with those labels and those coefficients is T with one tap of g. |
| `SiteTappedStep` | T with k + 1 taps of g is T with k taps and one more tap after them, of the value g reads off the choice cut at m. |
