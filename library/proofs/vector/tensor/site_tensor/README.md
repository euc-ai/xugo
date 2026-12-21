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
the one label `λk. 0`, and the coefficients lie in R.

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
adds the coefficients of two tensors and keeps T's labels.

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

## Labels (labels.go)

| Member | Statement |
|---|---|
| `LabelPairEval` | the even places of `label_pair(u, v)` read u and the odd places read v |
| `PairLabelProjections` | a label among the pairs of a label of L and a label of K splits into its even places, a label of L, and its odd places, a label of K, and is their pair |
| `LabelPairInjective` | `label_pair(u, v) = label_pair(p, q) ⇔ u = p ∧ v = q` |
| `LabelPairZero` | the pair of two zero labels is the zero label `λk. 0` |
| `NumberLabelsCard` | `finite(number_labels(Q)) ∧ card(number_labels(Q)) = Q` |
| `NumberLabelsBijection` | `number_labels(card(L))` and the labels of a finite set L correspond one to one, by two maps inverse to each other |
| `LabelPairsCard` | pairing the labels of two finite sets gives card(L) · card(K) distinct labels |

## Restriction (restriction.go)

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
| `RestrictionByLabelMap` | T is a restriction of U on J when a map φ takes T's labels at each site of J into U's and T's coefficient at each choice of its labels is U's at the labels φ sends them to, site by site; φ need not be one-to-one |
| `RestrictionBothWays` | two tensors on J restrict to each other when φ renames T's labels as U's, ψ renames U's back with φ undoing ψ, and T's coefficient at each choice of its labels is U's at the renamed choice |
| `RestrictionNonzero` | a tensor with a nonzero restriction is nonzero |
| `ZeroRestriction` | over a commutative ring, two tensors on J whose coefficients all vanish are restrictions of each other |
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
| `DefaultSiteRemovable` | a tensor on J whose only label at s is λk. 0 is a tensor on J ∖ {s} |
| `MapOn` | a map at a site of J, with finitely many new labels and entries in the ring, keeps a tensor on J a tensor on J |
| `UnitOn` | the unit tensor is a tensor on every finite set of sites |
| `DiagonalOn` | the diagonal on S ⊆ J with finitely many labels is a tensor on J |
| `NumberedDiagonalOn` | the diagonal on all of a finite J with the first n numbered labels is a tensor on J |
| `ProductOn` | the tensor product of two tensors on J is a tensor on J |
| `DirectSumOn` | the direct sum on J of two tensors on J is a tensor on J |
| `NonzeroAtLabels` | a tensor on J that does not vanish at y takes one of its labels at y at every site |
| `NonzeroLabelled` | a nonzero tensor on J carries at least one label at every site |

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

## Products (products.go)

| Member | Statement |
|---|---|
| `ProductCoeffPairing` | where y and z take labels of T and of U at every site, the product's coefficient at their pairing is T's at y times U's at z |
| `ProductNonzero` | over an integral domain, the product of T and U is nonzero at the pairing of two choices where T and U are nonzero |
| `PowerOn` | the tensor powers of a tensor on J are tensors on J |
| `PowerNonzero` | over an integral domain, the tensor powers of a nonzero tensor on J are nonzero |
| `PowerLabelsCard` | the n-th tensor power of a tensor with q labels at a site has q^n labels there |

## Direct sums (direct_sums.go)

| Member | Statement |
|---|---|
| `TaggedLabelsApart` | a label tagged 0 is never a label tagged 1 |
| `DirectSumFirstBlock` | a choice of T's labels, tagged 0 on J, is a choice of the direct sum's labels, where the direct sum's coefficient is T's |
| `DirectSumSecondBlock` | on a nonempty J, a choice of U's labels, tagged 1 on J, is a choice of the direct sum's labels, where the direct sum's coefficient is U's |
| `DirectSumMixedVanishes` | the direct sum's coefficient is zero at a choice that tags one site of J with 0 and another with 1 |
| `SumBelowDirectSum` | on a nonempty J, the sum of two tensors on J with the same labels is a restriction of their direct sum |
