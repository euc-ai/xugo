# site_tensor — tensors with a local space at each site, and the restriction order

A tensor here has one finite-dimensional local space at each site and a
coefficient for every choice of one basis vector per site. The sites are
the values of any type: the indices of a tensor when its legs are told
apart one by one, the parties of a protocol, or the points of a metric
space where the indices are placed. A basis vector is a label, a sequence
`num → num`; `T.labels(s)` is the finite set of labels at the site s and
`T.coeff(y)` the coefficient at a choice y of one label per site. Every
format of tensor is one type, `site_tensor(A, B)`, so a function on
tensors — a rank, a spectral point, a price — is one function on all of
them. `site_tensor_on(R, J, T)` says that T is a tensor over the ring R
on the finite set of sites J: outside J the local space is spanned by
the one label `λk. 0`, the empty label, and the coefficients lie in R.
The empty label is also the label of the number 0, `number_label(0)`.

The order on tensors is restriction. A linear map at one site,
`site_map(R, s, L, M, T)`, replaces the labels at s by L and sums the
coefficients through the matrix M; T is a restriction of U on J,
`site_restriction(R, J, T, U)`, when finitely many such maps at sites of
J take U to T. The tensor product `site_product(R, T, U)` pairs the
labels of the two factors at every site (`label_pair`), and the direct
sum on J, `site_direct_sum(R, J, T, U)`, tags them 0 and 1, so the two
summands occupy separate blocks of every local space. The unit tensor
`site_unit(R)` has the label `λk. 0` everywhere and coefficient one, and
the diagonal `site_diagonal(R, S, L)` shares one label of L among the
sites of S; on two sites it is a wire. A number a is the label
`number_label(a)`, and the numbers below k are `number_labels(k)`, the
labels of a local space of dimension k. The sum `site_sum(R, T, U)`
adds the coefficients of two tensors and keeps T's labels. The
[sum of a family](../tensor_family/README.md) takes the union of its
labels at each site.

The abstract tensor product of two modules, a quotient of a free module,
is `algebra/module/tensor_product`. The tensors of this chapter are
coefficient arrays in a fixed basis, which a spectral point needs: its
axioms compare tensors of every format with one another.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Definitions

| Member | Statement |
|---|---|
| `SiteTensorData` | the record `site_tensor(A, B)`: labels at each site and coefficients |
| `LabelPairDef` | `label_pair(u, v)`: two labels as one, at the even and the odd places |
| `NumberLabelDef` | `number_label(a)`: the number a as a label |
| `NumberLabelsDef` | `number_labels(k)`: the standard labels of a local space of dimension k, the numbers below k read as labels |
| `SiteTensorOnDef` | `site_tensor_on(R, J, T)`: a tensor over R on the finite set of sites J |
| `SiteUnitDef` | `site_unit(R)`: the unit tensor |
| `SiteDiagonalDef` | `site_diagonal(R, S, L)`: one label of L shared among the sites S |
| `SiteMapDef` | `site_map(R, s, L, M, T)`: the matrix M applied at the site s |
| `SiteRestrictionDef` | `site_restriction(R, J, T, U)`: T comes from U by linear maps at sites of J |
| `SiteProductDef` | `site_product(R, T, U)`: the tensor product |
| `SiteDirectSumDef` | `site_direct_sum(R, J, T, U)`: the direct sum on J |
| `SiteSumDef` | `site_sum(R, T, U)`: the sum of two tensors, with T's labels |
| `SiteNonzeroDef` | `site_nonzero(R, T)`: T is nonzero over R, some coefficient other than R's zero |
| `SiteCutFactorizationDef` | `site_cut_factorization(R, J, S, K, T)`: T factors across the cut S of its sites J through the index set K, its coefficient at each choice of labels a sum over K of products of a function of the labels on S and one of the labels on J ∖ S |
| `SiteScaleDef` | `site_scale(R, c, T)`: T scaled by c, with T's labels and c times T's coefficients |
| `SiteIndicatorDef` | `site_indicator(R, E, W)`: the indicator of the words W(x), x ∈ E, with the letters they carry at each site and coefficient one at each word |
| `SiteCutDef` | `site_cut(T, U)`: T is U cut down to its own labels, its labels among U's at every site and the two agreeing at every choice of T's labels |
| `SiteRelabelingDef` | `site_relabeling(φ, T, U)`: φ relabels T onto U site by site, sending T's labels to U's, reaching every label of U, and keeping the coefficients |
| `LabelMatrixDef` | `label_matrix(R, ψ)`: the matrix of a map ψ of labels, one where the new label is ψ of the old and zero elsewhere |
| `IndexCopyDef` | `index_copy(R, J, U, V, m, l)`: the index m of V copies the index l of U |
| `SiteExplicitTapsDef` | `site_explicit_taps(R, m, T, z, g, Z)`: T, on legs below m placed at the sites z(j), has explicit taps of g at the sites of Z, a leg standing at each point of Z on which every nonzero coefficient carries the label of g |

## Scalars and words ([words.go](words.go))

| Member | Statement |
|---|---|
| `SiteScalarDef` | `site_scalar`: ring_ops(A) → A → site_tensor(A, B) |
| `SiteWordDef` | `site_word`: ring_ops(A) → (B → set(num → num)) → (B → num → num) → site_tensor(A, B) |
| `SiteWordOn` | The basis tensor of a format at a word is a tensor on J, where the format has finitely many labels at every site and only the empty label off the finite set J, and the word is a choice of its labels. |
| `LabelledWordOnSites` | A choice of a label of a tensor on a set of sites at every site is a word of the tensor. |
| `WordLabelAtSite` | A word of a tensor on a set of sites reads a label of the tensor at every site. |

## Labels (labels.go, number_label_injective.go)

| Member | Statement |
|---|---|
| `LabelPairEval` | the even places of `label_pair(u, v)` read u and the odd places read v |
| `PairLabelProjections` | a label among the pairs of a label of L and a label of K splits into its even places, a label of L, and its odd places, a label of K, and is their pair |
| `LabelPairInjective` | `label_pair(u, v) = label_pair(p, q) ⇔ u = p ∧ v = q` |
| `LabelPairZero` | the pair of two empty labels is the empty label `λk. 0` |
| `NumberLabelsCard` | `finite(number_labels(Q)) ∧ card(number_labels(Q)) = Q` |
| `NumberLabelsBijection` | `number_labels(card(L))` and the labels of a finite set L correspond one to one, by two maps inverse to each other |
| `LabelPairsCard` | pairing the labels of two finite sets gives card(L) · card(K) distinct labels |
| `NumberLabelInjective` | two numbers with one label are equal |

## Restriction (restriction.go, label_same_coefficients.go)

| Member | Statement |
|---|---|
| `RestrictionRefl` | a tensor on J is a restriction of itself |
| `RestrictionTrans` | a restriction of a restriction of V is a restriction of V |
| `RestrictionMap` | a map at a site of J applied to a restriction of U is a restriction of U |
| `RestrictionInduction` | over a commutative ring, a property of tensors that holds at U and passes from a tensor on J to each of its maps at a site of J holds at every restriction of U |
| `OperationPreservesRestriction` | over a commutative ring, an operation on tensors that sends each map at a site of J of a tensor on J to a restriction of the images preserves restriction to a tensor whose image lies on J |
| `SiteSliceRestriction` | over a commutative ring, contracting a site s ∈ J of a tensor against the indicator of a set K of its labels at s gives a restriction of the tensor that is a tensor on J ∖ {s}, keeps the labels at the other sites, and at each word sums the tensor's coefficients over the labels of K at s |
| `RestrictionMono` | a restriction on J is a restriction on every finite set of sites containing J |
| `RestrictionOn` | over a commutative ring, a restriction of a tensor on J is a tensor on J |
| `RestrictionByMatrices` | T is a restriction of U on J when one matrix at each site of K ⊆ J takes U to T: off K the labels agree, and `T.coeff(y)` sums, over the choices z of U's labels on K, the product over K of `M(s, y(s), z(s))` times U's coefficient at y with z laid on K |
| `RestrictionByMatricesEverySite` | T is a restriction of U on J when one matrix at each site of J takes U to T: `T.coeff(y)` sums, over the choices z of U's labels on J, the product over J of `M(s, y(s), z(s))` times `U.coeff(z)` |
| `RestrictionAtSite` | T is a restriction of U on J when one matrix M at a site o of J takes U to T: off o the labels agree, and `T.coeff(y)` sums, over U's labels u at o, `M(y(o), u)` times U's coefficient at y with u laid at o |
| `RestrictionByLabelMap` | T is a restriction of U on J when a map φ takes T's labels at each site of J into U's and T's coefficient at each choice of its labels is U's at the labels φ sends them to, site by site; φ need not be one-to-one |
| `RestrictionBothWays` | two tensors on J restrict to each other when φ renames T's labels as U's, ψ renames U's back with φ undoing ψ, and T's coefficient at each choice of its labels is U's at the renamed choice |
| `RestrictionNonzero` | a tensor with a nonzero restriction is nonzero |
| `ZeroRestriction` | over a commutative ring, two tensors on J whose coefficients all vanish are restrictions of each other |
| `SameCoefficientsRestriction` | over a commutative ring, a tensor on J is a restriction of any tensor on J with the same coefficients, whatever labels the two carry |
| `LabelNumbering` | every tensor on J is equivalent, by restriction both ways, to one whose labels at each site of J are the numbers below the count of its labels there |

## Tensors on a set of sites (tensors_on.go)

| Member | Statement |
|---|---|
| `OnFinite` | the sites of a tensor on J are finitely many |
| `OnLabelsFinite` | a tensor on J has finitely many labels at each site |
| `OnOutside` | a site outside J carries the one label λk. 0 |
| `OnChoiceCoeff` | at a choice of the tensor's labels its coefficient lies in the carrier |
| `OnOffChoiceZero` | at any other choice its coefficient is zero |
| `OnCoeffIn` | over a commutative ring every coefficient of a tensor on J lies in the carrier |
| `WordsOfFormat` | a tensor on J has finitely many words, each taking a label of the tensor at every site and the label λk. 0 off J |
| `OnMono` | a tensor on J is a tensor on every finite set of sites containing J |
| `EmptySiteRemovable` | a tensor on J whose only label at s is the empty label λk. 0 is a tensor on J ∖ {s} |
| `MapOn` | a map at a site of J, with finitely many new labels and entries in the ring, keeps a tensor on J a tensor on J |
| `UnitOn` | the unit tensor is a tensor on every finite set of sites |
| `DiagonalOn` | the diagonal on S ⊆ J with finitely many labels is a tensor on J |
| `NumberedDiagonalOn` | the diagonal on all of a finite J with the first n numbered labels is a tensor on J |
| `ProductOn` | the tensor product of two tensors on J is a tensor on J |
| `DirectSumOn` | the direct sum on J of two tensors on J is a tensor on J |
| `NonzeroAtLabels` | a tensor on J that does not vanish at y takes one of its labels at y at every site |
| `NonzeroLabelled` | a nonzero tensor on J carries at least one label at every site |
| `LabelsWidenedOn` | Over a commutative ring, a tensor on a set of indices, its labels widened to finitely many labels at each index of the set and its coefficients kept, is a tensor on the set. |
| `SiteSupportFinite` | A nonzero tensor on a set of sites has finitely many nonzero coefficients, and at least one. |

## Scalar lift (scalar_lift.go)

The lift of a tensor T along a map i of scalars is `site_tensor_of(T.labels, λx. i(T.coeff(x)))`, the tensor with its coefficients carried along i.

| Member | Statement |
|---|---|
| `ScalarLiftOn` | lifting the coefficients of a tensor on J along a ring homomorphism gives a tensor on J over the target ring |
| `ScalarLiftUnitDiagonal` | the lift of the unit and of a diagonal is the unit and the diagonal over the target ring |
| `ScalarLiftProductSum` | the lift commutes with the tensor product and with the direct sum of two tensors on J |
| `ScalarLiftMap` | the lift of a one-site map is the one-site map by the lifted matrix, applied to the lift |
| `ScalarLiftRestriction` | the lift keeps restrictions |
| `ScalarLiftInverse` | lifting along i and then along a map that undoes i on the ring gives the tensor back |

## Diagonals (diagonals.go)

| Member | Statement |
|---|---|
| `UnitDiagonal` | the unit tensor is the diagonal with the one label λk. 0, on any set of sites |
| `DiagonalProduct` | the product of the diagonals on S with labels L and K is the diagonal on S with the pairs of their labels |
| `DiagonalDirectSum` | on a nonempty J, the direct sum of the diagonals with labels L and K is the diagonal whose labels are those of L tagged 0 and those of K tagged 1 |
| `DiagonalSingletonUnit` | on a finite J ⊇ S, the diagonal on S with one label and the unit tensor are restrictions of each other |
| `DiagonalBelow` | on a finite J ⊇ S, the diagonal on S with the nonempty labels L is a restriction of the diagonal with labels K when card(L) ≤ card(K) |
| `RestrictsFromWordDiagonal` | over a commutative ring, a tensor on a nonempty J is a restriction of the diagonal on J with one label for each of its words |
| `DiagonalWordSum` | a sum against a diagonal's coefficients over its words is the sum over its labels at their constant words |
| `DiagonalNonzero` | over a nonzero ring, a diagonal with at least one label has a nonzero coefficient |
| `UnitNonzero` | over a nonzero ring the unit tensor is nonzero |
| `DiagonalCoefficientAtChoice` | The diagonal of the labels Λ on the legs L has, at a choice of labels that is empty off L and carries a label of Λ on a leg l of L, the coefficient one where the choice carries on every leg of L the label it carries on l, and zero elsewhere. |

## Products (products.go, product_same_labels.go)

| Member | Statement |
|---|---|
| `ProductCoeffPairing` | where y and z take labels of T and of U at every site, the product's coefficient at their pairing is T's at y times U's at z |
| `ProductNonzero` | over an integral domain, the product of T and U is nonzero at the pairing of two choices where T and U are nonzero |
| `SiteProductNonzero` | [Proof](products.go) Over an integral domain the product of two nonzero tensors on the same sites is nonzero. |
| `PowerOn` | the tensor powers of a tensor on J are tensors on J |
| `PowerNonzero` | over an integral domain, the tensor powers of a nonzero tensor on J are nonzero |
| `PowerLabelsCard` | the n-th tensor power of a tensor with q labels at a site has q^n labels there |
| `ProductSameLabels` | a product reads only the labels of its factors: where the first factors have the same labels and the second factors too, the products have the same labels |
| `SiteProductCut` | A product with one tensor keeps a cut: if T is U cut down to its labels, the product of T with W is the product of U with W cut down to its labels. |
| `ProductLabelHalves` | A label of a tensor product at a site is exactly a pairing of a label of the first factor, read at its even places, with a label of the second, read at its odd places. |
| `ProductWordComponents` | A word of a tensor product splits site by site into words of the two factors, and its coefficient is the product of theirs. |

[PowerOn and PowerNonzero](products.go) use `monoid_pow`. The latter
takes a word with nonzero coefficient. For `site_power`, use
`SitePowerOn` for the format and `SitePowerNonzero` when the base is
known to satisfy `site_nonzero`.

## Tensor powers ([site_power.go](site_power.go))

| Member | Statement |
|---|---|
| `SitePowerDef` | `site_power`: ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B) |
| `SitePowerClauses` | [Proof](site_power.go) The zeroth tensor power is the unit and each further power multiplies by the tensor. |
| `SitePowerRestrictRing` | Restricting the scalar ring to a subset leaves tensor powers unchanged. |
| `SitePowerOn` | Every power of a tensor on J is a tensor on J. |
| `SitePowerNonzero` | Over an integral domain every power of a nonzero tensor on J is nonzero. |

## Label maps and paired labels ([label_maps.go](label_maps.go))

| Member | Statement |
|---|---|
| `RestrictionByWeightedLabelMap` | A tensor restricts from another when a label map and local weights carry its coefficients from the other's. |
| `PairDiagonalCoefficient` | On distinct sites read u ∈ L and v, with the empty label elsewhere. The diagonal on L gives R.one if u = v and R.zero otherwise. |
| `NumberLabelPairs` | The pairs of number labels below m are m·m labels, each decoded by its first two coordinates. |
| `MixedTensorOn` | Over a commutative ring, the tensor whose labels at a site pair a label q of a control factor Q with a label of the block that q reads, and whose coefficient at a word is that of one block at the first halves times Q's at the second halves, is a tensor on J when Q and every block are. |

## Maps at one site ([site_maps.go](site_maps.go))

| Member | Statement |
|---|---|
| `SiteMapLabels` | A map at the site s gives the tensor the labels L at s and leaves its labels elsewhere. |
| `WordMap` | The map at a site by the matrix of a map of labels carries the basis tensor at a word to the basis tensor at the word relabeled at that site. |
| `SiteMapKeepsLabels` | The map at a site by the diagonal matrix of ones at the labels of a set V and zeros elsewhere carries a tensor on J to the tensor with its labels that keeps its coefficient at the choices whose label at the site lies in V and is zero at every other choice. |
| `SiteMapCoefficient` | The coefficient of a one-site map of a tensor at a word applies the matrix row at the word's label there to the tensor's coefficients at the words that put each label of the site in its place, and each of those words is a word of the tensor. |

## Direct sums (direct_sums.go)

| Member | Statement |
|---|---|
| `TaggedLabelsApart` | a label tagged 0 is never a label tagged 1 |
| `DirectSumFirstBlock` | a choice of T's labels, tagged 0 on J, is a choice of the direct sum's labels, where the direct sum's coefficient is T's |
| `DirectSumSecondBlock` | on a nonempty J, a choice of U's labels, tagged 1 on J, is a choice of the direct sum's labels, where the direct sum's coefficient is U's |
| `DirectSumMixedVanishes` | the direct sum's coefficient is zero at a choice that tags one site of J with 0 and another with 1 |
| `SumBelowDirectSum` | on a nonempty J, the sum of two tensors on J with the same labels is a restriction of their direct sum |

## Scaling (scaling.go)

| Member | Statement |
|---|---|
| `SiteScaleLabels` | scaling keeps the labels |
| `SiteScaleCoeff` | the scaled coefficient at y is c times T's |
| `SiteScaleOn` | over a commutative ring, a tensor on J scaled by an element of the carrier is a tensor on J |
| `SiteScaleNonzero` | over an integral domain, a nonzero tensor on J scaled by a nonzero element of the carrier is nonzero |

## Over a restricted ring (restricted_ring.go)

`restrict_ring(R, C)` keeps the operations of R and replaces its carrier
by C. No operation on tensors reads the carrier, so each is the same over
the two rings.

| Member | Statement |
|---|---|
| `RestrictRingOperations` | over a ring restricted to a subset of its carrier, the unit tensor, the tensor product, the direct sum, the sum, the diagonals and the maps at a site are those over the ring, and the nonzero test is the ring's |

## Indicators (indicator.go, conetap_indicator_image.go)

The indicator of a family of words is the tensor whose labels at a site
are the letters the words carry there, with coefficient one at each word
and zero elsewhere.

| Member | Statement |
|---|---|
| `IndicatorOn` | the indicator of a finite nonempty family of words is a tensor on any finite set of sites outside which every word carries the empty label |
| `IndicatorNonzero` | over a nonzero ring the indicator of a nonempty family of words is nonzero: it is one at the word of any member |
| `IndicatorRelabel` | two indicators over one finite nonempty family restrict to each other when two words of the first agree at a site exactly when the matching words of the second do |
| `IndicatorDiagonalProduct` | the product of the indicator of a family of words with the diagonal of a nonempty set of letters on the sites Z is the indicator of the family pairing each old word with a letter, the letter carried at the sites of Z |
| `IndicatorImage` | the indicator of the words W(y), y in the image of E under a map e, is the indicator of the words W(e(x)), x in E |

## Conditioned legs ([conditioned_legs.go](conditioned_legs.go))

A tensor T on the legs below m extended past them by further legs, its coefficient T's at the choice cut at m where a condition P holds and zero elsewhere: the taps of a value and the one-time pad are of this kind.

| Member | Statement |
|---|---|
| `ConditionedLegsOn` | With finitely many labels F(j) on the new legs, the empty label alone from n ≥ m on, and P putting a label of F on each new leg wherever T does not vanish at the cut choice, the extension is a tensor on the legs below n. |
| `ConditionedLegsNonzero` | The extension of a nonzero T is nonzero when every choice where T does not vanish agrees on T's legs with a choice where P holds. |

## Explicit taps ([explicit_taps.go](explicit_taps.go))

| Member | Statement |
|---|---|
| `SiteExplicitTapsFinite` | The sites where a tensor has explicit taps of a value are finitely many. |
| `SiteExplicitTapsWithin` | They lie in every set that holds the sites of the legs. |
