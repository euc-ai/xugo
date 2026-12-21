# tensor_restriction — the laws of restriction of tensors on sites under products, direct sums and powers

A tensor on a set of sites has a set of labels at each site and a coefficient at each word, a choice of one label at every site (`site_tensor`); T is a restriction of U when finitely many linear maps at single sites carry U to T, so a property that holds at U and passes from a tensor on the sites to each of its local maps holds at T (`site_tensor.RestrictionInduction`). The chapter holds the laws of restriction under products, direct sums and powers that make the tensors on a set of sites, up to restriction both ways, a semiring ordered by restriction: the product and the direct sum are commutative and associative up to restriction, the product distributes over the direct sum, and restrictions of both factors or both summands give a restriction of their product or sum (`site_tensor.OperationPreservesRestriction`, read at the product and the direct sum). The coefficient of a one-site map (`SiteMapCoefficient`) and the labels and words of products and direct sums are what these rest on; tensor powers keep restriction, and a spectral point takes the n-th power of its value at the n-th tensor power (`SpectralPowerValue`).

It reads the tensors on sites of `vector/tensor/site_tensor` and the spectral points of `vector/tensor/asymptotic_spectrum`. Its table names the words on the sites (`«Words»`), the tags and payloads of a direct sum's labels, a word updated at one site, and the tensors on the sites with mutual restriction; the other chapters of `vector/tensor/tensor_spectrum` read it, that table included.

## Definitions

| Member | Statement |
|---|---|
| `SitePowerDef` | `site_power`: ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B) |

## Members

### Restriction laws

| Member | Statement |
|---|---|
| `MutualRestrictionEquivalence` | [Proof](restriction_laws.go) Being restrictions of each other is an equivalence on the tensors on a set of sites. |
| `SiteMapCoefficient` | The coefficient of a one-site map of a tensor at a word applies the matrix row at the word's label there to the tensor's coefficients at the words that put each label of the site in its place, and each of those words is a word of the tensor. |
| `ProductCommutativeUpToRestriction` | Over a commutative ring, the tensor product of two tensors is a restriction of the product in the other order. |
| `ProductAssociativeUpToRestriction` | Over a commutative ring, the two bracketings of a triple tensor product are restrictions of each other. |
| `DirectSumCommutativeUpToRestriction` | Over a commutative ring, on a nonempty set of sites, the direct sums of two tensors in the two orders are restrictions of each other. |
| `LeftSummandRestricts` | Over a commutative ring, a tensor is a restriction of its direct sum with another. |
| `EmptyDiagonalIsZeroTensor` | [Proof](zero_tensors.go) Over a commutative ring, the empty diagonal on a finite set of sites is a tensor on the sites with every coefficient zero. |
| `ProductWithZeroFactorIsZero` | Over a commutative ring, a tensor product with a factor whose coefficients are all zero has every coefficient zero. |
| `DirectSumWithEmptyDiagonal` | Over a commutative ring, a tensor and its direct sum with the empty diagonal are restrictions of each other. |
| `DirectSumZeroSummand` | [Proof](zero_tensors.go) Over a commutative ring, on a nonempty set of sites, a direct sum with a summand whose coefficients are all zero and its other summand are restrictions of each other, in either order of the sum. |
| `EmptyDiagonalRestricts` | Over a commutative ring, the empty diagonal on a nonempty set of sites is a restriction of every tensor there. |
| `ZeroTensorPowersRestrict` | Over a commutative ring, on a nonempty set of sites, every positive power of a zero tensor is a restriction of the same power of any tensor. |
| `ProductUnitUpToRestriction` | [Proof](product_labels.go) Over a commutative ring, a tensor and its product with the unit tensor are restrictions of each other. |
| `ProductPreservesBothRestrictions` | [Proof](product_restriction.go) Over a commutative ring, restrictions of both factors give a restriction of their tensor products. |
| `DirectSumPreservesBothRestrictions` | [Proof](direct_sum_restriction.go) Over a commutative ring, on a nonempty set of sites, restrictions of both summands give a restriction of their direct sums. |
| `DirectSumAssociativityUpToRestriction` | [Proof](direct_sum_associativity.go) Over a commutative ring, on a nonempty set of sites, the two bracketings of a direct sum of three tensors are restrictions of each other. |
| `TensorDistributivityUpToRestriction` | [Proof](tensor_distributivity.go) Over a commutative ring, the product of a tensor with a direct sum and the direct sum of the two products are restrictions of each other. |

### Labels, words and direct-sum tags

A label of a tensor product pairs a label of each factor, the first at its even places and the second at its odd places. A label of a direct sum pairs a tag, at its even places, naming the summand, with a payload, at its odd places, a label of that summand. A word of a tensor on a set of sites picks a label at every site of the set and is the default label off it.

| Member | Statement |
|---|---|
| `SummandTagsDistinct` | [Proof](direct_sum_tags.go) The tags of the two summands of a direct sum are different labels. |
| `DirectSumLabels` | At an active site, a label of a direct sum is the first tag paired with a label of the first summand or the second tag paired with a label of the second, and the label it pairs is its payload. |
| `DirectSumLabelTags` | At an active site, a label of a direct sum lies in the block of the first summand exactly when its tag is the first tag, and in the block of the second exactly when its tag is the second. |
| `UniformTagsExclusive` | On a nonempty set of sites, no word carries the first tag at every site of the set and the second tag at every site of the set. |
| `DirectSumCoefficientByTags` | The coefficient of a word of a direct sum is the first summand's coefficient at its payloads when it carries the first tag at every active site, the second summand's when it carries the second tag at every active site, and zero otherwise. |
| `FirstSummandPayloads` | A word of a direct sum that carries the first tag at every active site has a label of the first summand as its payload at every site. |
| `SecondSummandPayloads` | A word of a direct sum that carries the second tag at every active site has a label of the second summand as its payload at every site. |
| `ProductLabelHalves` | [Proof](product_labels.go) A label of a tensor product at a site is exactly a pairing of a label of the first factor, read at its even places, with a label of the second, read at its odd places. |
| `WordLabelAtSite` | A word of a tensor on a set of sites reads a label of the tensor at every site. |
| `LabelledWordOnSites` | A choice of a label of a tensor on a set of sites at every site is a word of the tensor. |
| `ProductWordComponents` | [Proof](restriction_laws.go) A word of a tensor product splits site by site into words of the two factors, and its coefficient is the product of theirs. |

### Tensor powers and spectral values

| Member | Statement |
|---|---|
| `SitePowerClauses` | [Proof](site_power.go) The zeroth tensor power is the unit and each further power multiplies by the tensor. |
| `SitePowerRestrictRing` | Restricting the scalar ring to a subset leaves tensor powers unchanged. |
| `SpectralPowerValue` | At the n-th power of a tensor on the sites, a spectral point takes the n-th power of its value at the tensor. |
| `PowerPreservesRestriction` | On a finite set of sites, the n-th power of a restriction of U is a restriction of the n-th power of U. |
