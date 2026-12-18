# erh_comparison_defs — prime bands with their Frobenius density, and the momentum of a profile

A prime band is a finite set of pairwise disjoint intervals of positive reals. Its points are the reals of its closed intervals and its length is the sum of their logarithmic lengths. The band mass of a number field at an element g of its group and a dilation t sums, over the primes p with tp in the band, the Frobenius weight of g at p times (p−1)log(p)/p². A field has prime density when, for every band and every a below the band's length divided by the degree, the band mass is at least a at all small dilations, and when for every large m some split prime p with m² ≤ log p ≤ 2m² has a prime of degree one above it that is the kernel of a homomorphism from the integers onto the digit ring of residues modulo p.

A momentum is a function on the plane that, on every finite set of points and to every tolerance, is approximated by a linear form composed with x ↦ x/(1+∣x∣). A momentum sum relates three functions whose approximating forms can be chosen with the third the sum of the first two.

## Definitions

| Member | Statement |
|---|---|
| `PrimeBandDef` | `prime_band`: set(prod(real, real)) → bool |
| `BandPointsDef` | `band_points`: set(prod(real, real)) → set(real) |
| `BandLengthDef` | `band_length`: set(prod(real, real)) → real |
| `DigitRingDef` | `digit_ring`: num → ring_ops(num) |
| `BandMassDef` | `band_mass`: field_ops(complex) → permutation(complex) → set(prod(real, real)) → real → real |
| `PrimeDensityDef` | `prime_density`: field_ops(complex) → bool |
| `MomentumBoundDef` | `momentum_bound`: real → real |
| `MomentumNearDef` | `momentum_near`: ((num → real) → real) → set(num → real) → real → real → real → bool |
| `MomentumDef` | `momentum`: ((num → real) → real) → bool |
| `MomentumSumDef` | `momentum_sum`: ((num → real) → real) → ((num → real) → real) → ((num → real) → real) → bool |
