# cone_reindex — triangular changes of variables of a context and the cone value under them

A triangular change of variables σ from a context D to a context C, `cone_triangular(C, D, σ)`, reads each variable of C off the variables of D whose sectors lie within its own: a structure on σ whose axioms are its three clauses, σ sending the assignments of D into those of C and onto them, two assignments of D agreeing within a sector exactly where their images do. The chapter shows that reading a body along it keeps the value at every positive radius and the cone value (`ConeValueReindex`), through the lettered tensors of the two contexts and their further rear indices. A listing of the pairs a lettered tensor carries is a map δ of the numbers below N one-to-one onto them, `bijective_on({l | l < N}, E, δ)`; the chapter's table names the pairs of a variable with a rear point of its own sector, `«pairs»(X)`, the extended pairs for a set S of sectors, `«extended»(X, S)`, and the listings δ of C and γ of D reading matching letters along σ, `«matchedListings»`: at every point, two assignments of D agree at the variables γ lists with it exactly when σ of them agree at those δ lists with it.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeTriangularDef` | `cone_triangular`: cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool — a structure on σ; axioms ConeTriangularInto, ConeTriangularOnto, ConeTriangularAgreement |
| `ConeTriangularInto` | A triangular change of variables sends the assignments of D to those of C. |
| `ConeTriangularOnto` | Every assignment of C is the image of an assignment of D. |
| `ConeTriangularAgreement` | Two assignments of D agree on the variables of D whose sector lies within a sector J exactly when their images agree on the variables of C whose sector lies within J. |

## Members

### Triangular changes of variables ([reindex_context.go](reindex_context.go), [renumber_triangular.go](renumber_triangular.go), [reindex_triangular_letters.go](reindex_triangular_letters.go), [reindex_placed_labels.go](reindex_placed_labels.go), [reindex_lettered_relabel.go](reindex_lettered_relabel.go), [reindex_relabel_value.go](reindex_relabel_value.go), [reindex_backed_value.go](reindex_backed_value.go), [reindex_rear_reference.go](reindex_rear_reference.go), [value_reindex.go](value_reindex.go))

Let D read C along a triangular change of variables σ, `cone_reads_along(C, D, σ)`: D keeps the legs and sites of C, and the body of D at x is the body of C at σ(x). With both lettered tensors carrying a rear index for each extended pair of the sectors of C and of D, the letters the two listings read at a point determine each other along σ (`TriangularExtendedLetters`), so one relabeling at each site carries the placed lettered tensor of C onto that of D, `site_relabeling(«relabel», «placedC», «placedD»)` (`ReindexRelabeling`). The tensors with rear taps then have one value (`ReindexBackedValue`), the rear references agree (`ConeReindexRearReference`), and values that agree from some level on agree at every positive radius and in the limit (`ConeValueLevelEqual`).

| Member | Statement |
|---|---|
| `ConeTriangularInjective` | A triangular change of variables is one-to-one on the assignments. |
| `ConeReindexContext` | A context D that reads a context C along a triangular change of variables is a context, its variables having finite nonempty alphabets and sectors of positive length. |
| `ConeRenumberTriangular` | A bijection from the variables of C to those of D that preserves alphabets and sectors induces a triangular map from assignments of D to assignments of C. |
| `ConeBlockRotation` | Exchanging adjacent variable blocks after a common prefix gives a triangular reindexing with explicit coordinate reads. |
| `TriangularExtendedLetters` | For a triangular change of variables σ and a point e, two assignments x and y of D agree on the variables of D whose sector lies within a sector of C or of D having e as a rear point at the radius one exactly when σ(x) and σ(y) agree on such variables of C. |
| `PlacedSitesInPlane` | With the points of its listed pairs in the plane, the rear placement of a context places every leg and every rear index in the plane. |
| `PlacedLabelPacked` | A label at a site of the placed lettered tensor of a context is the pack of its own components on the legs and the rear indices placed at the site, and of the empty label elsewhere. |
| `ConeLettersRead` | Labels at listed indices, each the label of a letter of the alphabet of a variable and no two of them at one variable, are read by one assignment of the context. |
| `PlacedLetteredComponents` | The components of a label at a site of the placed lettered tensor of a context are, at a leg placed at the site, a label of the body at any assignment and, at a rear index placed there, the label of a letter of the index's variable. |
| `PlacedLetteredLabel` | The pack of labels of the body at an assignment on the legs placed at a site, of the labels of the assignment's letters on the rear indices placed there, and of the empty label elsewhere is a label at the site of the placed lettered tensor. |
| `PlacedLettersRead` | At a positive radius, with the pairs listed one-to-one, the letters a label at a site of the placed lettered tensor shows on the rear indices placed there are read by one assignment of the context. |
| `LetteredReindexCoefficient` | The lettered tensors of C and of D have one coefficient at two choices of labels that agree at the legs and whose letters match: at every assignment x of D the rear labels of the first spell the word of σ(x) exactly when those of the second spell the word of x. |
| `ReindexChosenAssignment` | For a label at a site of the placed lettered tensor of C, the assignment of D that the relabeling chooses is an assignment of D that σ carries to the letters the label shows at the rear indices of C placed at the site. |
| `ReindexChosenAgrees` | Where the letters the two listings read at a point determine each other along σ, the assignment chosen for a label agrees, at a rear index of D placed at the site, with any assignment of D that σ carries to the letters the label shows at the rear indices of C placed there. |
| `ReindexRelabeling` | The relabeling, which keeps the components of a label at the legs and puts at each rear index of D the letter the chosen assignment reads there, carries the placed lettered tensor of C onto that of D: labels at a site to labels at the site, onto every one of them, the coefficients kept, when the letters the two listings read at each point determine each other along σ. |
| `ReindexPlacedValue` | The placed lettered tensors of C and of D, contexts whose legs have finitely many labels, take one value under a tensor functional at a radius r > 0 when the letters the two listings read at each point determine each other along σ. |
| `ConeTruncateReindex` | Truncating two contexts at a level of both keeps a triangular change of variables between them: the truncations are contexts whose legs have finitely many labels, and the one reads the other along the change. |
| `ReindexBackedValue` | The tensors with rear taps of C and of D, contexts whose legs have finitely many labels, take one value under a tensor functional at every radius r > 0. |
| `ConeReindexRearReference` | A triangular change of variables keeps the rear reference at every radius. |
| `ConeValueReindex` | Reading the body of a context along a triangular change of variables gives a context with the same value at every positive radius and the same cone value. |
| `ConeReindexedBody` | The context on the new variables with the old body read along a triangular map has the original value and leg order. |

### Further rear indices of the lettered tensor ([reindex_listing.go](reindex_listing.go), [reindex_free_tap.go](reindex_free_tap.go), [reindex_extended_value.go](reindex_extended_value.go))

For a finite set S of sectors that holds the sectors of a context, an extended pair is a variable with a rear point, at the radius one, of a sector of S that the variable's sector lies within. The lettered tensor `cone_lettered(K, C, δ, N)` may carry a rear index for each extended pair in place of the pairs of a variable with a rear point of its own sector, at no change of its value.

| Member | Statement |
|---|---|
| `ConeExtendedPairsListing` | For a finite set S of sectors holding the sector of every variable of a context, one listing maps the numbers below N one-to-one onto the pairs of a variable with a rear point at the radius one of its sector and the numbers below N + M one-to-one onto the extended pairs; each pair listed from N on lies on a segment between two of the first pairs of its variable. |
| `LetteredCopyCoefficient` | When the pair listed at N has the variable of a pair listed at l < N, the lettered tensor of the first N + 1 listed pairs reads, at a choice of labels, the lettered tensor of the first N at the choice with the empty label on the new rear index, where the choice carries one label on the new rear index and on the rear index of l, and zero where the two differ. |
| `LetteredFreeTap` | A further rear index of the variable shared by two pairs listed below N, at a point on the segment between their points, adds nothing: where the lettered tensor of the first N pairs is nonzero, that of the first N + 1 is nonzero and, with the rear indices at r times their pairs' points, has its value. |
| `LetteredFreeTaps` | Rear indices added after the first N, each of the variable shared by two pairs below N at a point on the segment between their points, add nothing: the lettered tensor of the first N + M pairs is nonzero with that of the first N and has its value. |
| `ConeBackedExtendedValue` | At a radius r > 0 the tensor with rear taps of a context whose legs have finitely many labels has the value of its lettered tensor with a rear index for each extended pair, listed one-to-one, placed at the sites of the legs and at r times the points of the pairs, and that lettered tensor is not zero. |
| `ExtendedListingLetters` | At a point e, a map listing every extended pair below L reads the variables whose sector lies within a sector of S having e as a rear point at the radius one: two maps agree at the variables of the pairs listed with the point e exactly when they agree at those variables. |
| `ConeBackedListedValue` | For a context whose legs have finitely many labels, let a listing map the numbers below N one-to-one onto the pairs of a variable with a rear point at the radius one of its sector and give, from N to N + M, further pairs of a variable with a point of the plane, each between two of the first ones of its variable. Then the lettered tensor of all the listed pairs is not zero and, at a radius r > 0, placed at the sites of the context, has the value of the tensor with rear taps. |
