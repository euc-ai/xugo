# truncation_restriction — restrictions of tensor families through truncations

For numbered legs, [truncate](../tensor_family/site_truncate.go) before
grouping the legs at sites of arbitrary type. For each target level n
choose a source level m and one chain of maps. Both m and the maps
must work for every index in E. To compose restrictions, use the
intermediate level chosen for this entire family.

A family of words whose legs read, at the same sites and letter for
letter, legs of a second family of words is a restriction of it through
truncations.
A restriction through truncations lifts to tensors that carry the family as a factor
on some of their legs, and finitely many restrictions of one family
lift together when a control factor reads, member by member, which of
them to take.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionDef` | `truncation_restriction`: field_ops(A) → (A → real) → set(B) → set(D) → (D → site_tensor(A, num)) → (num → B) → (D → site_tensor(A, num)) → (num → B) → bool |
| `MutualTruncationRestrictionDef` | `mutual_truncation_restriction(K, ν, S, E, X, v, Y, w)`: X and Y are restrictions of each other through truncations |

## Members

### Composition and truncation ([composition.go](composition.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionFinite` | For families of tensors whose legs have finitely many labels, restriction through truncations is the simultaneous integral restriction of the tensors grouped at their sites. |
| `TruncationRestrictionCompose` | Restrictions through truncations, on one set of sites and one index set, compose. |

### Index sets, sites and levels ([sites.go](sites.go), [raise.go](raise.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionTranslateSites` | A restriction through truncations between two families carries over to the sites and legs translated by a vector. |
| `TruncationRestrictionSites` | A restriction through truncations on a set of sites is one on every finite set of sites containing it. |
| `TruncationRestrictionFiniteSites` | The sites of a restriction through truncations over a nonempty index set are finitely many. |
| `TruncationRestrictionRenameSites` | Renaming the sites by a bijection keeps a restriction through truncations, on the image of the sites, the legs placed through the renaming. |
| `TruncationRestrictionReindex` | Reading two families along a map of index sets keeps a restriction through truncations. |
| `TruncationRestrictionOnIndexSet` | Replacing either family by one agreeing with it on the index set keeps a restriction through truncations. |
| `TruncationRestrictionSourceOn` | Where X restricts from Y through truncations, the two carry the same labels and the Y(e) have common labels and coefficients in the field, every truncation of Y(e), grouped at its sites, is a tensor on S. |
| `TruncationRestrictionRaise` | For a family Y with common labels, a truncation of X that restricts from the truncation of Y at one level restricts from its truncation at every higher level at which Y's truncation, grouped at its sites, is a family of tensors on S. |

### Renamings of labels ([relabel.go](relabel.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionRelabel` | For words on finitely many legs that all stand at one site, the words of the images of a family of choices under one map of choices are a restriction through truncations of the words of the choices. |

### Words whose legs read the legs of other words ([word_legs_restriction.go](word_legs_restriction.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionWordLegs` | Take two families of words over one index set, each in a format with finitely many labels on its legs and the zero label beyond them: the first on m legs and the second on n legs, the legs placed at sites of a finite set, over a field whose unit is integral. When one map sends each of the m legs of the first to a leg of the second, among its n legs or beyond them, that stands at the same site and carries the same letter in every member, the first family is a restriction through truncations of the second. |

### A family carried as a factor ([factor.go](factor.go), [factor_form_restriction.go](factor_form_restriction.go), [juxtapose.go](juxtapose.go), [interleave.go](interleave.go))

A tensor W on numbered legs is of the factor form over U along the legs ρ(j), j < m, with the factor G, `site_factor_form(R, W, U, ρ, m, G)` of [index_placement](../index_placement/README.md), when ρ takes the legs of U one-to-one to legs of W that carry U's labels and W's coefficient is U's at the labels on those legs times G, which reads only the other legs; the other factor is the tensor on W's other legs with the coefficient G.

| Member | Statement |
|---|---|
| `TruncationRestrictionFactor` | A restriction through truncations from U to V lifts to one from W to W', where W(e) is of the factor form over U(φ(e)) and W'(e) over V(φ(e)) along the same legs with the same factor, with values in the field, on any finite set of sites holding S and the sites of W's legs. |
| `GroupFactorOther` | The other factor of a family of the factor form with common labels, grouped at its sites, is a family of tensors on T with common labels. |
| `GroupFactorTruncate` | Truncation keeps the factor form. |
| `GroupFactorMergeRestriction` | For a family W with common labels, each member of the factor form over U(φ(e)), the products of U(φ(e)) truncated at r and grouped with the other factor at n are a simultaneous integral restriction of the W(e) truncated at r + n and grouped, and have common labels. |
| `GroupFactorRelabelRestriction` | For W'(e) of the factor form over V(e), with W(e)'s labels off the legs ρ(j), W'(e) truncated at n and grouped is a simultaneous integral restriction of the products of V(e) truncated at n and grouped with the other factor, when those products are tensors on T with common labels. |
| `TruncationRestrictionLeftFactor` | A restriction through truncations from U to V lifts to the juxtapositions of a left factor L(e), with common labels, beside U(φ(e)) and beside V(φ(e)), on any finite set of sites holding S and the sites of the legs. |
| `TruncationRestrictionJuxtapose` | Two restrictions through truncations, of families on m and on n numbered legs read along maps of a third index set, give one of their juxtapositions, the first family's members on the legs below m and the second's after them. |
| `TruncationInterleaveRestriction` | Two restrictions through truncations of pairs of tensors side by side, the first tensor of each pair kept, give one of their interleavings: the two first tensors side by side, beside the two second tensors in the same order. |

### Restrictions chosen by a control factor ([controlled.go](controlled.go))

| Member | Statement |
|---|---|
| `TruncationRestrictionControlled` | Finitely many restrictions through truncations from U, one to V(c) for each control value c of Γ, lift together to one from W to W', where W(e) is of the factor form over U(φ(e)) and W'(e) over V(κ(e), φ(e)) along the same legs with the same factor, provided the factor carries a leg at every site of S whose label codes κ(e). |
