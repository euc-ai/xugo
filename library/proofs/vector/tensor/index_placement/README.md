# index_placement — the indices of a tensor placed at sites

A tensor whose indices are told apart one by one is a tensor whose sites
are the numbers, the index i being the site i. Placing its indices in a
space groups them: `site_group(R, T, x)` puts the index i at the site
x(i), and the indices placed at one site make one local space there. A
label of that space packs the labels of those indices into one sequence,
`label_pack(y)`, whose place `num_pair(i, j)` holds the place j of the
label of the index i.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Definitions

| Member | Statement |
|---|---|
| `LabelPackDef` | `label_pack(y)`: a family of labels, one per index, as one label |
| `SiteGroupDef` | `site_group(R, T, x)`: the tensor T with its index i placed at the site x(i) |

## Packing (packing.go)

| Member | Statement |
|---|---|
| `LabelPackEval` | the place `num_pair(i, j)` of `label_pack(y)` holds `y(i, j)` |
| `LabelPackZero` | the family of the zero labels packs to the zero label `λk. 0` |

## Grouping (grouping.go)

| Member | Statement |
|---|---|
| `GroupOn` | placing the indices of a tensor on the finite set of indices I at sites gives a tensor on the image of I |
| `GroupUnit` | placing the indices of the unit tensor at sites gives the unit tensor |
| `GroupCoeffPacking` | at the packs of a choice of T's labels over the indices placed at each site, the grouped coefficient is T's at the choice read off in the fibres |
| `GroupNonzero` | placing the indices of a nonzero tensor at sites gives a nonzero tensor, for a tensor whose indices outside I carry the one label λk. 0 and whose coefficient vanishes off its choices of labels on I |
| `GroupNonzeroConverse` | where the grouped tensor's coefficient is not zero, so is T's at the choice it unpacks to |
| `GroupSiteNonzero` | placing the indices of a nonzero tensor on I at sites gives a nonzero tensor |
| `GroupSiteNonzeroConverse` | a tensor whose placed tensor is nonzero is nonzero |
| `GroupSum` | placing indices at sites is additive: the placed sum of two tensors with the same labels is the sum of the placed tensors |
| `GroupCongruence` | where a tensor whose indices outside I carry the one label `λk. 0` is placed depends only on the places of the indices in I |

## Restrictions between placed tensors (placed.go)

| Member | Statement |
|---|---|
| `GroupChoices` | for a tensor whose indices outside I carry the one label `λk. 0`, packing is a bijection from the choices of its labels on I onto the choices of the grouped tensor's labels on any S containing the image of I, and it keeps the coefficient |
| `PlacedRestriction` | a tensor whose indices are placed by x is a restriction on S of one whose indices are placed by y, when its coefficients are the other's transformed by one matrix at each site, the matrix reading the labels of the indices each tensor places there |
| `NetworkRestriction` | the same with the matrix at a site the product of finitely many gates sitting there: a tensor placed by x is a restriction on S of one placed by y when its coefficient at each choice sums, over the other's choices, the product of the gate factors times the other's coefficient, each gate reading only the labels the two tensors place at its site |
| `GroupMap` | a linear map at an index i of I, once the indices are placed at sites, is a restriction of the placed tensor on the image of I: it acts at the site of i, on the one factor that reads i |
| `GroupRestriction` | placing indices at sites keeps restrictions: a restriction of U on the indices I, placed by x, is a restriction of the placed U on the image of I |

## Placed tensors equal up to restriction (regrouping.go)

| Member | Statement |
|---|---|
| `GroupProduct` | placing the indices of a tensor product at sites gives, up to restriction both ways, the product of the two placed tensors |
| `GroupDiagonal` | placing the indices of a diagonal at sites gives, up to restriction both ways, the diagonal on the sites the indices occupy, whether or not two indices share a site |
