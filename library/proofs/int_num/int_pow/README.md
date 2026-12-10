# int_pow — ℤ's power operation

Raising an integer to a natural exponent. ℤ's multiplication is a
commutative monoid with unit 1 (`int_ring.MulMonoid`), and its power
is that monoid's: xⁿ is 1 multiplied by x, n times. The laws of exponents
are then the monoid's, read at ℤ's product, and the sign laws follow by
induction on the exponent.

The members carry the whole story:

| member | what it says |
|---|---|
| `PowClauses` | the recursion equations: the empty product is `&1`, and each further factor is one more multiplication by the base |
| `OfNumPow` | `&` commutes with iterating a product: a power computed in ℕ and embedded agrees with the ℤ power of the embedded base |
| `PowTwoNonzero` | `int_pow(&2, n) ≠ &0` — the first consequence read back across OfNumPow: ℕ's power-of-two nonzeroness carried to ℤ by the embedding's injectivity |
| `PowAdd` | a power splits over a sum of exponents, $x^{m+n} = x^m \cdot x^n$ |
| `PowPow` | a power of a power is the power at the product of the exponents, $(x^m)^n = x^{m \cdot n}$ |
| `OnePow` | every power of 1 is 1 |
| `MulPow` | a power of a product is the product of the powers, `(x·y)^n = x^n · y^n` |
| `NegOnePowParity` | `(−1)^n` is 1 at even n and −1 at odd n |
| `NegOnePowValues` | every power of −1 is 1 or −1 |
| `PowTwo` | a square is the base times itself |
| `PowNonneg`, `PowPos` | a power of a nonnegative (positive) integer is nonnegative (positive) |
| `PowTwoNonneg` | a square is nonnegative |
| `SquareOfAbs` | a square is the square of the absolute value |
| `AbsLessEqIffPowTwoLessEq` | of two integers, the smaller in size has the smaller square |

`PowClauses` is the monoid power's own two clauses. `OfNumPow`,
`PowNonneg` and `PowPos` are inductions on the exponent through them;
`PowAdd`, `PowPow`, `OnePow` and `PowTwo` are the monoid's laws at ℤ's
product. `NegOnePowParity` follows by induction through `PowClauses`;
`NegOnePowValues` reads its two possible values directly.
`AbsLessEqIffPowTwoLessEq` reads both squares as squares of sizes and
scales the bound on the sizes by each size in turn.

## Why this is not part of int_construction

ℤ's construction — the type, its ring, its order — is power-free: no
law below needs a power. The power is a DERIVED operation introduced on
top of the finished construction, and this chapter is where it lives.
Consumers downstream — parity's powers of two, congruence's
power-of-a-remainder law — reach ℤ's power here without dragging it
into the construction they also stand on. Its image in ℝ is
`real_int.PowBridge`.
