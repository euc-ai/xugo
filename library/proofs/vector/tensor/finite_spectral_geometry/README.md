# finite_spectral_geometry — zero-distance classes and finite midpoint extensions

The chapter compares spectral prices of tensors supported on a finite part S of the sites with the prices a spectral point on all of J assigns them. The local direct-sum law gives the price of a sum from the prices of its inputs and the binary width w of S. At positive width, the binomial blocks of a power of the sum bound each power below, their collected tensor bounds it above, and the logarithm absorbs the number of blocks. At zero width both nonzero inputs sit between two tensors of price one, the unit and the diagonal counting their words.

Zero-width wires let indices of a nonzero tensor move without changing its spectral value. The quotient chooses one representative per zero-distance class and pulls prices back along that relabelling. The local direct-sum law makes the w-th root of the spectral values a spectral point on each subset of positive binary width w (`WidthRootSpectrum`). If T′ is a tensor T relabelled onto the representatives, F its original spectral value and a the scale, the new price of T is log(F(T′)) / (a · log 2) in bits and log(F(T′)) / a in natural units. [Wires](spectral_wires.go), [Zero-distance quotient](zero_distance_quotient.go), [Width-root spectrum](width_root_spectrum.go)

Relabelling first transports tensor formats and the tensor data, then reads the same diagonal labels and grouped fibres at their new sites. Products, direct sums and restrictions transport with them, so the spectrum pulls back along the relabelling. [Relabelling](relabelling.go)

The midpoint extension uses spectral separation and the elimination of new sites from restrictions to insert successive midpoints. Its squared comparison uses `TightSector`, and `CATComparison` and `JointMotion` give the geometric and convexity estimates on dyadic segments. Modular comparisons need the separate elimination argument in `ModularMidpoints`.

## The local direct sum ([soft_direct_sum.go](soft_direct_sum.go))

| Member | Statement |
|---|---|
| `SoftDirectSum` | At positive local width the log price of a direct sum is the width-scaled logarithm of the sum of normalized prices. At zero width each nonzero local input has spectral price one. |

## Local and ambient prices ([local_spectrum.go](local_spectrum.go))

| Member | Statement |
|---|---|
| `SpectralNonzeroAtLeastOne` | Over a field, a spectral point gives every nonzero tensor on a nonempty site set a price at least one. |
| `OneSiteDiagonalRestricts` | On a single site every finite diagonal is a restriction of the unit. |
| `LocalDirectSumSubadditive` | A spectral point on J prices a direct sum formed over a nonempty part S of J at most at the sum of its summands' prices. |
| `LocalSpectralComparison` | If every normalized spectral point on S orders T below U, and S has two sites and positive binary width in F, then F(T) ≤ F(U). |

## Direct sums over more sites ([direct_sum_sites.go](direct_sum_sites.go))

| Member | Statement |
|---|---|
| `DirectSumRestrictsFromMoreSites` | A direct sum formed over a nonempty S is a restriction of the same direct sum formed over S with finitely many outside sites added. |

## Real bounds ([real_bounds.go](real_bounds.go))

| Member | Statement |
|---|---|
| `RpowPowBase` | For x ≥ 0, raising xⁿ to a real power a is raising x to a and then to the n-th power. |
| `RpowSubexponentialFactorsKeepOrder` | If for every ε > 0 some positive power aⁿ is at most k^w·bⁿ with log k ≤ εn, then a ≤ b, for positive b and w. |
| `BinomialRowSqueeze` | If in every positive degree the w-th powers of the binomial terms of (a + b)ⁿ are each at most (dⁿ)^w and together at least it, then d = a + b. |

## Wire bounds before the quotient ([spectral_wires.go](spectral_wires.go))

| Member | Statement |
|---|---|
| `SpectralIndexMove` | Moving one index of a placed tensor from its site to another site of J multiplies the spectral value by at most the value of the wire between the two sites carrying that index's labels. |
| `SpectralWireTriangle` | A binary wire has spectral value at most the product of the binary wires along a two-edge path between its endpoints. |
| `ZeroWireIndexMove` | Over a field, moving one index of a nonzero tensor between endpoints whose binary wire has spectral value one leaves the placed spectral value unchanged. |
| `ZeroWirePlacementInvariant` | Over a field, moving finitely many indices of a nonzero tensor along zero-width wires leaves the spectral value of its placement unchanged. |

## The zero-distance quotient and midpoint extensions

| Member | Statement |
|---|---|
| `WidthRootSpectrum` | Over a field, the w-th root of a spectral point on J is a spectral point on a nonempty part S of J whose binary width w is positive. |
| `ZeroDistanceQuotient` | Identifying sites at zero wire distance and rescaling by a positive factor gives spectral prices on the quotient. Placement prices in natural units equal log F divided by that factor. |
| `FiniteMidpointExtension` | A finite ordered list of midpoint requests can be realized in one spectral extension preserving the original prices and satisfying squared midpoint comparison. — card |
