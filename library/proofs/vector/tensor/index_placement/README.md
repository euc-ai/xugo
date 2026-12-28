# index_placement — the indices of a tensor placed at sites

A tensor whose indices are told apart one by one is a tensor whose sites
are the numbers, the index i being the site i. Placing its indices in a
space groups them: `site_group(R, T, x)` puts the index i at the site
x(i), and the indices placed at one site make one local space there. A
label of that space packs the labels of those indices into one sequence,
`label_pack(y)`, whose place `num_pair(i, j)` holds the place j of the
label of the index i. A tensor's numbered indices are also called its
legs, and a tensor with its indices placed is the tensor grouped at
those sites.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Definitions

| Member | Statement |
|---|---|
| `LabelPackDef` | `label_pack(y)`: a family of labels, one per index, as one label |
| `SiteGroupDef` | `site_group(R, T, x)`: the tensor T with its index i placed at the site x(i) |
| `LabelUnpackDef` | `label_unpack(v)`: the family of labels v holds at its even places, the label of the index i at the places 2 · num_pair(i, ·) |
| `SiteFactorFormDef` | `site_factor_form(R, W, U, ρ, m, G)`: the tensor W on numbered legs reads the tensor U on its legs ρ(j), j < m, times the factor G, which reads only the other legs |

## Packing (packing.go)

| Member | Statement |
|---|---|
| `LabelPackEval` | the place `num_pair(i, j)` of `label_pack(y)` holds `y(i, j)` |
| `LabelPackZero` | the family of empty labels packs to the empty label `λk. 0` |
| `LabelUnpackPair` | `label_unpack(label_pair(label_pack(t), w)) = t`: the first half of a pair, unpacked, is the family packed into it |
| `PackedLetters` | the packs of the number labels of x(i) and of y(i), at the places i where P holds and the empty label elsewhere, are one label exactly when x and y agree where P holds |

## Grouping (grouping.go)

| Member | Statement |
|---|---|
| `GroupOn` | placing the indices of a tensor on the finite set of indices I at sites gives a tensor on the image of I |
| `GroupUnit` | placing the indices of the unit tensor at sites gives the unit tensor |
| `SiteGroupLabel` | the labels at a site of a tensor with its numbered legs grouped at sites are exactly the packs of the choices of the tensor's labels on the legs grouped there |
| `SiteGroupLabelPack` | the pack of a choice of a tensor's labels on the legs grouped at a site is a label there of the grouped tensor |
| `GroupCoeffPacking` | at the packs of a choice of T's labels over the indices placed at each site, the grouped coefficient is T's at the choice read off in the fibres |
| `GroupNonzero` | placing the indices of a nonzero tensor at sites gives a nonzero tensor, for a tensor whose indices outside I carry only the empty label λk. 0 and whose coefficient vanishes off its choices of labels on I |
| `GroupNonzeroConverse` | where the grouped tensor's coefficient is not zero, so is T's at the choice it unpacks to |
| `GroupSiteNonzero` | placing the indices of a nonzero tensor on I at sites gives a nonzero tensor |
| `GroupSiteNonzeroConverse` | a tensor whose placed tensor is nonzero is nonzero |
| `GroupSum` | placing indices at sites is additive: the placed sum of two tensors with the same labels is the sum of the placed tensors |
| `GroupScaling` | placing indices at sites commutes with scaling: site_group(R, site_scale(R, c, T), x) = site_scale(R, c, site_group(R, T, x)), for c in the ring |
| `SameZeroGroupNonzero` | two rings with the same zero give the same test for a nonzero tensor and the same placing of a tensor's indices at sites |
| `GroupCongruence` | where a tensor whose indices outside I carry only the empty label `λk. 0` is placed depends only on the places of the indices in I |
| `GroupCoeffUnpacked` | A nonzero coefficient of a grouped tensor sits at the pack of the choice of labels it unpacks to, and equals the tensor's coefficient there. |

## What a placed tensor reads (group_reads.go)

| Member | Statement |
|---|---|
| `GroupSameLabels` | tensors with the same labels have the same labels once their indices are placed at sites by one placement |
| `GroupCoeffIn` | a placed tensor has its coefficients in a commutative ring that holds the coefficients of the tensor |
| `GroupLabelCoefficient` | at a choice of the placed tensor's labels, one at every site, the coefficient is T's at the labels the choice packs, the label of the index i read at the site of i |
| `GroupCut` | placing indices at sites keeps a cut: if T is a cut of U (`site_cut(T, U)`: T's labels are among U's and the two agree on T's labels), so is the placed T of the placed U, for one placement |
| `GroupRenameSites` | placing the indices of a tensor at sites renamed by a bijection gives the placed tensor with its sites renamed |
| `GroupWord` | the basis tensor at a word on a finite set of indices, its indices placed at sites, is the basis tensor at the packed word |
| `GroupOnWords` | a tensor on numbered legs with finitely many labels on each leg and only the empty label `λk. 0` off a finite set of legs, grouped at sites of a finite set S, is a tensor on S as soon as the coefficients of the grouping at the choices of its labels lie in the ring |

## The packed labels of a word format (packed_format.go)

| Member | Statement |
|---|---|
| `PackedFormatFinite` | for a word format with finitely many labels on each of its m legs and the one zero label `λk. 0` beyond them, grouped by placing the legs at sites, the packed labels at every site are finitely many, and at a site outside a set that holds the sites of the m legs they are the one zero label |

## Maps and restrictions between placed tensors (placed.go)

| Member | Statement |
|---|---|
| `GroupChoices` | for a tensor whose indices outside I carry only the empty label `λk. 0`, packing is a bijection from the choices of its labels on I onto the choices of the grouped tensor's labels on any S containing the image of I, and it keeps the coefficient |
| `PlacedRestriction` | a tensor whose indices are placed by x is a restriction on S of one whose indices are placed by y, when its coefficients are the other's transformed by one matrix at each site, the matrix reading the labels of the indices each tensor places there |
| `NetworkRestriction` | the same with the matrix at a site the product of finitely many gates sitting there: a tensor placed by x is a restriction on S of one placed by y when its coefficient at each choice sums, over the other's choices, the product of the gate factors times the other's coefficient, each gate reading only the labels the two tensors place at its site |
| `GroupMap` | a linear map at an index i of I, once the indices are placed at sites, is a restriction of the placed tensor on the image of I: it acts at the site of i, on the one factor that reads i |
| `GroupMapAtSite` | a linear map at an index of a tensor on numbered indices, once the indices are placed at sites, is one linear map at the site of that index: its new labels there are those of the placed mapped tensor, and its matrix takes the entry of the map at the labels two packed labels hold at the index where they agree at every other index, zero elsewhere |
| `GroupRestriction` | placing indices at sites keeps restrictions: a restriction of U on the indices I, placed by x, is a restriction of the placed U on the image of I |

## Placed tensors equal up to restriction (regrouping.go)

| Member | Statement |
|---|---|
| `GroupProduct` | placing the indices of a tensor product at sites gives, up to restriction both ways, the product of the two placed tensors |
| `GroupDiagonal` | placing the indices of a diagonal at sites gives, up to restriction both ways, the diagonal on the sites the indices occupy, whether or not two indices share a site |

## The factor form (factor_form.go, factor_form_grouping.go)

| Member | Statement |
|---|---|
| `SiteFactorFormJuxtaposeFirst` | a juxtaposition is of the factor form over its first block, each leg in its place, with the second block's coefficient at the labels from the leg m on as the factor |
| `SiteFactorFormJuxtaposeSecond` | a juxtaposition is of the factor form over its second block, on the legs l + j, where that block's coefficients vanish off its legs; the factor is the first block's coefficient where the labels past both blocks are zero, and zero elsewhere |
| `GroupFactorMerge` | for a tensor W on numbered legs whose coefficient is U's on the legs ρ(j), j < m, times O's on the other legs, merging a label of the product of U grouped at t ∘ ρ and O grouped at t gives a label of W grouped at t, and the product's coefficient at a choice of its labels is that of the grouped W at the merged choice |
| `GroupFactorRelabel` | where W carries U's labels on the legs ρ(j), j < m, and O's on the others, with coefficient U's on those legs times O's on the others, W grouped at t is the product of U grouped at t ∘ ρ and O grouped at t up to a renaming of labels at each site: its labels are the merges of the product's, and its coefficient at a choice of its labels is the product's at the split choice |
