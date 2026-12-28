# tensor_restriction — the laws of restriction of tensors on sites under products, direct sums and powers

A tensor on a set of sites has a set of labels at each site and a coefficient at each word, a choice of one label at every site (`site_tensor`); T is a restriction of U when finitely many linear maps at single sites carry U to T, so a property that holds at U and passes from a tensor on the sites to each of its local maps holds at T (`site_tensor.RestrictionInduction`). The chapter holds the laws of restriction under products, direct sums and powers that make the tensors on a set of sites, up to restriction both ways, a semiring ordered by restriction: the product and the direct sum are commutative and associative up to restriction, the product distributes over the direct sum, and restrictions of both factors or both summands give a restriction of their product or sum (`site_tensor.OperationPreservesRestriction`, read at the product and the direct sum). They rest on the coefficient of a one-site map and the labels and words of products, which `site_tensor` states (`SiteMapCoefficient`, `ProductLabelHalves`, `ProductWordComponents`, `LabelledWordOnSites`, `WordLabelAtSite`), and on the tags and payloads of the labels of direct sums, stated here; tensor powers keep restriction, and a spectral point takes the n-th power of its value at the n-th tensor power (`SpectralPowerValue`).

It reads the tensors on sites of `vector/tensor/site_tensor` and the spectral points of `vector/tensor/asymptotic_spectrum`. Its table names the words on the sites (`«Words»`), the two halves of a label pair (`«tag»` and `«payload»`: a direct sum's tag and payload, a product's two labels) and of a word site by site (`«tags»`, `«payloads»`), a word of a direct sum with one tag at every site (`«uniformTag»`), a word updated at one site, and the tensors on the sites with mutual restriction; the other chapters of `vector/tensor/tensor_spectrum` read it, that table included.

The [tensor powers](../../site_tensor/site_power.go) of a tensor on J
remain on J. Here restriction lifts through these powers and spectral
points evaluate them.

## Members

### Restriction laws

| Member | Statement |
|---|---|
| `MutualRestrictionEquivalence` | [Proof](restriction_laws.go) Being restrictions of each other is an equivalence on the tensors on a set of sites. |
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
| `ProductMapKronecker` | [Proof](restriction_kronecker_lift.go) Over a commutative ring, a site map of the first factor of a tensor product is the site map of the product by the Kronecker product of its matrix with the identity on the second factor's labels. |
| `ProductPreservesBothRestrictions` | [Proof](product_restriction.go) Over a commutative ring, restrictions of both factors give a restriction of their tensor products. Fixing the odd half of a label leaves a sum over a fibre. Pairing with that half indexes the fibre by the labels of the first factor. |
| `DirectSumPreservesBothRestrictions` | [Proof](direct_sum_restriction.go) Over a commutative ring, on a nonempty set of sites, restrictions of both summands give a restriction of their direct sums. For a first-block output row, only the tagged labels of the first summand contribute. The lifted map acts as the identity on the second block. |
| `DirectSumAssociativityUpToRestriction` | [Proof](direct_sum_associativity.go) Over a commutative ring, on a nonempty set of sites, the two bracketings of a direct sum of three tensors are restrictions of each other. |
| `TensorDistributivityUpToRestriction` | [Proof](tensor_distributivity.go) Over a commutative ring, the product of a tensor with a direct sum and the direct sum of the two products are restrictions of each other. |

### Labels, words and direct-sum tags

A label of a tensor product pairs a label of each factor, the first at its even places and the second at its odd places. A label of a direct sum pairs a tag, at its even places, naming the summand, with a payload, at its odd places, a label of that summand. A word of a tensor on a set of sites picks a label at every site of the set and is the empty label off it.

| Member | Statement |
|---|---|
| `SummandTagsDistinct` | [Proof](direct_sum_tags.go) The tags of the two summands of a direct sum are different labels. |
| `DirectSumLabels` | At an active site, a label of a direct sum is the first tag paired with a label of the first summand or the second tag paired with a label of the second, and the label it pairs is its payload. |
| `DirectSumLabelTags` | At an active site, a label of a direct sum lies in the block of the first summand exactly when its tag is the first tag, and in the block of the second exactly when its tag is the second. |
| `UniformTagsExclusive` | On a nonempty set of sites, no word carries the first tag at every site of the set and the second tag at every site of the set. |
| `DirectSumCoefficientByTags` | The coefficient of a word of a direct sum is the first summand's coefficient at its payloads when it carries the first tag at every active site, the second summand's when it carries the second tag at every active site, and zero otherwise. |
| `FirstSummandPayloads` | A word of a direct sum that carries the first tag at every active site has a label of the first summand as its payload at every site. |
| `SecondSummandPayloads` | A word of a direct sum that carries the second tag at every active site has a label of the second summand as its payload at every site. |

### Tensor powers and spectral values

| Member | Statement |
|---|---|
| `SpectralPowerValue` | [Proof](site_power.go) At the n-th power of a tensor on the sites, a spectral point takes the n-th power of its value at the tensor. |
| `PowerPreservesRestriction` | On a finite set of sites, the n-th power of a restriction of U is a restriction of the n-th power of U. |

### A site map chosen by a control factor ([controlled_site_map.go](controlled_site_map.go))

| Member | Statement |
|---|---|
| `ControlledSiteMap` | Over a commutative ring, for a tensor whose labels pair a label of a block with a label of a control factor Q, the block being the one Q's label reads, and whose coefficient is that of block κ times Q's, a site map of one block is the site map of the whole by its block matrix, the matrix on the pairs whose control reads that block and the identity on the others, when Q's coefficient vanishes off the words whose control reads κ at every site. |
