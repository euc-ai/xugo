# asymptotic_spectrum — the functions on tensors that respect restriction, products and direct sums

A spectral point on a finite set of sites J, in Strassen's sense, is a
nonnegative function on the tensors on J that is one at the unit
tensor, can only decrease under restriction, multiplies over tensor
products and adds over direct sums. `asymptotic_spectrum(R, J, φ)` says
that φ is one; applied up to its last argument, `asymptotic_spectrum(R, J)`
is the set of them, the asymptotic spectrum of tensors on J over R. The
notion is meant for a nonempty J.

Over a commutative ring a spectral point is zero at a tensor whose
coefficients all vanish (`SpectralZero`): such a tensor and its direct sum
with itself restrict to each other, so the point takes one value at both,
and that value is twice itself.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Definitions

| Member | Statement |
|---|---|
| `AsymptoticSpectrumDef` | `asymptotic_spectrum(R, J, φ)`: φ is a spectral point on the sites J |

## The conditions of a spectral point, and its value at zero (definitions.go)

| Member | Statement |
|---|---|
| `SpectralNonneg` | a spectral point is nonnegative on the tensors on J |
| `SpectralUnit` | a spectral point is one at the unit tensor |
| `SpectralMonotone` | a spectral point can only decrease under restriction |
| `SpectralProduct` | a spectral point multiplies over tensor products |
| `SpectralDirectSum` | a spectral point adds over direct sums |
| `SpectralZero` | over a commutative ring, a spectral point is zero at a tensor on J whose coefficients all vanish |

## Diagonals and sums (diagonals.go)

| Member | Statement |
|---|---|
| `SpectralOneNotZero` | a spectral point on a finite set of sites leaves the unit a nonzero coefficient, so it lives over a nonzero ring: one is not zero |
| `SpectralSum` | a spectral point is subadditive on sums of tensors on J with the same labels: `φ(site_sum(R, T, U)) ≤ φ(T) + φ(U)` |
| `SpectralFiniteSumBound` | on a nonempty J, a spectral point at the coefficientwise sum of finitely many tensors on J with the labels of T, each of value at most a, is at most card(S) · a |
| `SpectralDiagonalPower` | a spectral point takes the diagonal on the sites S with k labels to k^c, c the binary logarithm of its value at the diagonal on S with two labels; the power law is `real/real_rpow`'s `MonotoneMultiplicativePower` |
| `SpectralDiagonal` | a spectral point on a nonempty finite set of sites J takes the diagonal on all of J with k labels, Strassen's ⟨k⟩, to k |
| `SpectralPriceBounds` | a spectral point on a nonempty J prices a tensor on J between 0 and the number of its words |
