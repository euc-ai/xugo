# cut_rank — the rank of a tensor across a cut of its sites and the order of the diagonals

Across a cut S of the sites J, a tensor factors through an index set K when its coefficient at a word is a sum over K of products of a function of the word on S and a function of the word off it (`site_cut_factorization`). The chapter proves that a restriction keeps such a factorization (`RestrictionPreservesCutFactorization`), that the diagonal on K factors through K, and that across a cut with sites on both sides a diagonal that factors through K has at most card(K) labels; read at the diagonals on the labels 0, …, m − 1, the diagonal on m labels is a restriction of the one on n labels exactly when m ≤ n (`StandardDiagonalOrder`). A tensor that does not factor through a single index across a cut with sites on both sides has the binary diagonal on a site of each side as a restriction (`RankTwoAcrossCut`), and crossing pairs for every cut join into the binary diagonal on all the sites in a power of the tensor (`BinaryDiagonalFromCrossingPairs`).

It reads the restriction laws, words and tensor powers of `vector/tensor/tensor_spectrum/tensor_restriction`, its table included, and names in its own the splice of two words across a cut, the two-by-two minor across a cut (`«splice»`, `«cutMinor»`), the word constant on a set of sites, and the parts of a word on the two sides of a cut. `vector/tensor/tensor_spectrum/spectral_comparison` reads it.

## Members

### Cut ranks and diagonals

| Member | Statement |
|---|---|
| `RankTwoAcrossCut` | [Proof](rank_two_across_cut.go) Over a field, a tensor that does not factor through a single index across a cut with sites on both sides has as a restriction the binary diagonal on a site of each side. |
| `CutMinorRestrictsDiagonal` | Over a field, a tensor with a nonzero two-by-two minor across a cut with sites on both sides has as a restriction the binary diagonal on a site of each side. |
| `CutFactorizationSingleton` | [Proof](standard_diagonal_order.go) A tensor factors across a cut through a single index exactly when its coefficient at each word is one product, of a function of the word on the cut and a function of the word off it. |
| `VanishingCutMinorsFactor` | [Proof](rank_two_across_cut.go) Over a field, a tensor all of whose two-by-two minors across a set of sites vanish factors across it through one index, as a function of the word on the set times a function of the word off it. |
| `PairMinorRestrictsDiagonal` | [Proof](pair_minor_diagonal.go) Over a field, a two-site tensor with a nonsingular two-by-two minor has the binary diagonal as a restriction. |
| `UnitRestrictsFromNonzero` | Over a field, on a nonempty set of sites, the unit tensor is a restriction of every nonzero tensor. |
| `StandardDiagonalOrder` | [Proof](standard_diagonal_order.go) Over a field, on a finite set of at least two sites, the diagonal on m labels is a restriction of the diagonal on n labels exactly when m ≤ n. |
| `DiagonalFactorsAcrossCut` | Across any cut of a nonempty set of sites, the diagonal on a finite label set K factors through K: its coefficient is a sum over K of products of a function of the word on the cut and a function of the word off it. |
| `RestrictionPreservesCutFactorization` | Across a cut of the sites, a restriction of a tensor that factors through a finite K factors through K. |
| `CutFactorizationBoundsDiagonal` | Over a field, if the diagonal on a finite label set L factors through a finite K across a cut with sites on both sides, then card(L) ≤ card(K). |
| `BinaryDiagonalFromCrossingPairs` | [Proof](binary_diagonal.go) On a finite set of at least two sites, if every cut is crossed by a pair of sites, one on each side, whose binary diagonal is a restriction of U, then the binary diagonal on all the sites is a restriction of a positive power of U. |
| `OverlappingDiagonalsJoin` | The diagonal on the union of two overlapping sets of sites is a restriction of the product of the diagonals on the two sets with the same labels. |
