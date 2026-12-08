# spectral_prices — prices of tensors placed in a metric space

A price is the logarithm of a spectral point, read at the scale of the
sites. `H` assigns a real number to every tensor whose local spaces stand
at sites of a set M. The price of one bit shared by a finite set of sites
S is its diversity `price_diversity(R, H, S)`, the price of H at the
diagonal on S with two labels; on two sites it is the price of a binary
wire, `price_distance(R, H, a, b)`. `spectral_prices(R, M, H)` says that
the wire prices make M a metric space and that on each finite set S of at
least two sites one spectral point φ gives every nonzero tensor T on S
the price δ(S) · log₂ φ(T), written φ(T) = 2^(H(T) / δ(S)). A tensor on a
smaller set is a tensor on S whose other sites carry the one-dimensional
space, so the prices on different sets agree.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Definitions

| Member | Statement |
|---|---|
| `PriceDiversityDef` | `price_diversity(R, H, S)`: the price of a bit shared by the sites S |
| `PriceDistanceDef` | `price_distance(R, H, a, b)`: the price of a binary wire between a and b |
| `SpectralPricesDef` | `spectral_prices(R, M, H)`: H is a system of spectral prices on M |

## The scale of the prices (diversity.go)

| Member | Statement |
|---|---|
| `PriceDiversityPositive` | in a system of spectral prices, the price of a bit shared by a finite set of at least two sites is positive |
| `priceReading` | prices read through one spectral point: each finite set of sites of M lies in a finite J ⊆ M with two distinct sites, carrying a spectral point φ, where the bit shared by J has a positive price δ and every nonzero tensor on J has φ(T) > 0 and price δ · log₂ φ(T) |
| `PriceDiagonal` | the diagonal on a finite set of sites S with k labels costs log₂ k times the price of a bit shared by S; on two sites, read through `PriceDistanceDef`, a wire costs its length times log₂ of its dimension |
| `PriceUnit` | in a system of spectral prices on M with two distinct sites, the unit tensor costs nothing |
| `PriceRingNonzero` | spectral prices on a set with two distinct sites live over a nonzero ring: one is not zero |

## The laws prices obey (laws.go)

| Member | Statement |
|---|---|
| `PriceMetric` | the wire prices of a system of spectral prices on M make M a metric space |
| `PriceDistanceSym` | the wire from b to a is the wire from a to b |
| `PriceRestriction` | prices only decrease under restriction: a nonzero restriction of U on a finite set of sites costs at most what U costs |
| `PriceMutualRestriction` | two nonzero tensors on a set of sites of M, each a restriction of the other, cost the same |
| `PriceProduct` | over an integral domain, the tensor product of two nonzero tensors on a finite set of sites costs the sum of their prices |
| `PriceSum` | the sum of two tensors with the same labels on a finite set S of at least two sites costs at most a bound c both summands keep (a zero summand needs none) plus the price of a bit shared by S |
