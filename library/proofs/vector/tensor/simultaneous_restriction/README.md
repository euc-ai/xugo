# simultaneous_restriction — simultaneous integral restrictions of tensor families

An integral matrix at a site acts on every tensor of a family at once. Its entries belong to the field and each nonzero entry a has ν(a) ≤ 0, ν being the negative of the valuation: the entry is integral. A chain of these maps compares families on a fixed index set.

A renaming of labels at each site, the same for every member, is a
simultaneous restriction. Restrictions pass to products member by
member, to a part of a sum that the labels at one site tell from the
rest, and to juxtapositions and families grouped at their sites, where a
map at an index, once the indices are placed, is one map at the site of
the index (`index_placement.GroupMapAtSite`).

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionDef` | `simultaneous_restriction`: field_ops(A) → (A → real) → set(B) → set(D) → (D → site_tensor(A, B)) → (D → site_tensor(A, B)) → bool |
| `MutualSimultaneousRestrictionDef` | `mutual_simultaneous_restriction(K, ν, S, E, X, Y)`: X and Y are simultaneous integral restrictions of each other |

## Members

### Rules of a restriction ([restriction_rules.go](restriction_rules.go), [rows.go](rows.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionSourceOn` | The family a simultaneous integral restriction starts from is a family of tensors on S over the index set. |
| `SimultaneousRestrictionRefl` | A family restricts from every family of tensors on S that it agrees with on the index set. |
| `SimultaneousRestrictionMap` | One integral map at a site of S applied to every member of a restriction of Z is a restriction of Z. |
| `SimultaneousRestrictionRows` | A finite integral expansion for each target label at one site gives a simultaneous restriction. Terms using the same source label are summed in that matrix entry. |
| `SimultaneousRestrictionInduction` | A property of families that reads a family on the index set only and passes to the image under one integral site map at a site of S passes from Y to every restriction of Y. |

### Composition and truncation ([composition.go](composition.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionOnIndexSet` | Replacing either family by one agreeing with it on the index set preserves the given restriction. |
| `SimultaneousRestrictionCompose` | Simultaneous integral restrictions, on one set of sites and one index set, compose. |

### Single tensors ([one_index.go](one_index.go), [sublabels.go](sublabels.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionOneIndex` | For one-member families, T restricts from U when U is a tensor over the field on S and a chain of integral site maps carries U to T. |
| `SimultaneousRestrictionOverField` | An integral restriction of one tensor to another is a restriction over the field. |
| `SimultaneousRestrictionSublabels` | A cut of a tensor, both on a finite set of sites, is an integral restriction of it: projecting a tensor onto some of its labels at every site is one. |
| `SimultaneousRestrictionSublabelsFamily` | For two families on S with common labels, each member of the first a cut of its partner in the second, the first is a simultaneous integral restriction of the second. |

### Index sets, sites and levels ([index_sets.go](index_sets.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionMember` | Under a simultaneous integral restriction of two families, each member of the first is an integral restriction of the same member of the second. |
| `SimultaneousRestrictionReindex` | Reading two families along a map of index sets keeps a simultaneous integral restriction. |
| `SimultaneousRestrictionSites` | A simultaneous integral restriction on a set of sites is one on every finite set of sites containing it. |
| `SimultaneousRestrictionLabelsOff` | A simultaneous integral restriction on the sites S leaves the labels of each member at every site outside S as they are. |
| `SimultaneousRestrictionTargetFormat` | A simultaneous integral restriction of a family with common labels is a family of tensors on S with common labels. |
| `SimultaneousRestrictionRenameSites` | Renaming the sites by a bijection keeps a simultaneous integral restriction, on the image of the sites. |

### Renamings of labels ([label_map.go](label_map.go), [relabel_words.go](relabel_words.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionLabelMap` | A family of tensors on S is a simultaneous integral restriction of another, each with common labels, when one map of labels at each site of S sends the labels of the first into those of the second and every member of the first has, at each choice of its labels, the coefficient of its partner at the images. |
| `SimultaneousRestrictionWords` | The basis tensors of the words v(e) are a simultaneous integral restriction of those of the words w(e) when, at each site of S, the letter of v(e) is determined by the letter of w(e), the same way for every e. |
| `SimultaneousRestrictionOneSite` | For two families of tensors on numbered legs, each with common labels, the first grouped with every leg at one site is a simultaneous integral restriction of the second grouped there, when one map carries each choice of labels of a member of the first to a choice of labels of its partner with the same coefficient. |

### Products ([products.go](products.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionProductFactor` | Multiplying both families by one family of tensors on S with common labels keeps a simultaneous integral restriction. |
| `SimultaneousRestrictionProductSwap` | For two families of tensors on S, each with common labels, the products in one order are a simultaneous integral restriction of the products in the other order. |
| `SimultaneousRestrictionProduct` | The products, member by member, of two simultaneous integral restrictions on one set of sites and one index set are a simultaneous integral restriction, when each source has common labels. |

### Sums over a family ([family_sum.go](family_sum.go), [paired_words.go](paired_words.go), [indicator_diagonal.go](indicator_diagonal.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionSum` | If the X(e) are a simultaneous integral restriction of the Y(e), which have one format for all e, then the sum of the X(e) ⊗ W(e) is an integral restriction of the sum of the Y(e) ⊗ W(e), for factors W(e) of one format. |
| `SimultaneousRestrictionSumPart` | The sum of a finite family of tensors on S with common labels over a nonempty part of its index set is an integral restriction of the whole sum, when a set of labels at one site tells the part from the rest: a nonzero coefficient of a member of the part sits at a label of the set there, and one of any other member at a label outside it. |
| `SimultaneousRestrictionPairedWords` | For tensors G(e) with common labels and words w₁(e), w₂(e), the sum of the products of G(e) with the basis tensors of its two words is an integral restriction of the sum of the products of G(e) with the basis tensor of the one word pairing them. |
| `SimultaneousRestrictionIndicatorDiagonal` | For tensors G(x), x in E, with common labels and marked by words ω(x) that tell the members of E apart, and words W(a), a in a nonempty part P of E, whose letter at each site determines that of ω(a), the sum over P of G(a) times the basis tensor of the word pairing W(a) with ω(a) is an integral restriction of the indicator of the W(a) times the sum over E of G(x) times the basis tensor of ω(x). |

### Juxtapositions grouped at their sites ([juxtapose_product.go](juxtapose_product.go), [juxtapose_swap.go](juxtapose_swap.go))

| Member | Statement |
|---|---|
| `GroupJuxtaposeProduct` | For two families of tensors on numbered legs, each with common labels, the juxtaposed members grouped at their sites and the products of the two families grouped at theirs are simultaneous integral restrictions of each other. |
| `GroupJuxtaposeSwap` | For two families of tensors on numbered legs, each with common labels, the juxtapositions in the two orders, grouped at their sites, each leg keeping its site, are simultaneous integral restrictions of each other. |
| `GroupJuxtaposeSwapAfter` | For three families of tensors on numbered legs, each with common labels, the juxtapositions with the second and third blocks in either order, grouped at their sites, each leg keeping its site, are simultaneous integral restrictions of each other. |

### Restrictions chosen by a control factor ([controlled.go](controlled.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionControlled` | Finitely many simultaneous integral restrictions X(c) of one family Y, c in Γ, over one index set combine into one: the products of the X(κ(e), e) with a factor Q(e) are a simultaneous integral restriction, on any finite T holding S, of the products of the Y(e) with Q(e), when the X(c) restrict from Y on S, the labels of Q(e) read a value of Γ at every site of S and its coefficients vanish off the labels that read κ(e). |

### Grouping at sites ([grouping.go](grouping.go))

| Member | Statement |
|---|---|
| `SimultaneousRestrictionGroup` | A simultaneous integral restriction of two families on numbered indices, the family restricted from having one format, is a simultaneous integral restriction of the families grouped at the sites of the indices. |
