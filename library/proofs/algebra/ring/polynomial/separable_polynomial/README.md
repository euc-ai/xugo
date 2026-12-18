# separable_polynomial — splitting and separability of polynomials

A polynomial splits over `R`, `polynomial_splits(R, p)`, when each of its
irreducible factors is linear, and it is separable,
`polynomial_separable(R, p)`, when it is coprime over `R` to its
derivative. A divisor of a polynomial that splits splits, a product of
polynomials that split splits, and a polynomial of positive degree that
splits has a root. A polynomial that splits over a subfield splits over the
field, and its roots in the field all lie in the subfield. A divisor of a separable polynomial is separable, a
product of coprime separable polynomials is separable, a ring
homomorphism applied to the coefficients keeps a polynomial separable, and
an irreducible polynomial is separable exactly when its derivative is not
zero. In characteristic zero its leading derivative coefficient cannot
vanish, so every irreducible polynomial is separable. The roots of a separable
polynomial are simple, so a separable polynomial that splits has as many roots as its degree, and the product
of the linear factors at a finite set of points is separable and splits,
with exactly those points as its roots. At two distinct roots a and b of
a nonzero polynomial over a domain, the value of its derivative at a is
a multiple of a − b.

The Mason–Stothers theorem, which stands on coprimality and the
derivative, is the chapter `mason_stothers`.

## The derivative at two roots

| member | statement |
|---|---|
| `DerivativeAtRootFactors` | For roots a ≠ b of a nonzero polynomial over a domain, a − b divides the derivative at a |

## Splitting and separability

A polynomial splits over `c` when each of its irreducible factors over
`c` is linear, `polynomial_splits(R, p)`, and it is separable over `c`
when some combination of it and its derivative over `c` is the one
polynomial, `polynomial_separable(R, p)`. The first asks for no product
over a list of roots, the second for no field in which to look for
repeated roots: both are said by divisibility over `c` alone. Every
irreducible polynomial divides the zero polynomial, so the zero
polynomial splits only over a field whose irreducible polynomials are
all linear; the laws ask for nonzero polynomials where it matters.

| member | statement |
|---|---|
| `PolynomialSplitsDef` | `polynomial_splits(R, p)` ⇔ every irreducible `q` over `c` dividing `p` has degree one |
| `PolynomialSeparableDef` | `polynomial_separable(R, p)` ⇔ `polynomial_mul(u, p) + polynomial_mul(v, polynomial_derivative(p)) = basis_vector(0)` for some `u`, `v` over `c` |
| `SplitsDivisor` | a divisor of a polynomial that splits splits |
| `SplitsRoot` | over a field, a polynomial of positive degree that splits has a root in `c` |
| `SplitsMul` | over a field, a product of two polynomials that split splits |
| `SplitsExtension` | a nonzero polynomial that splits over a subfield still splits in the ambient field, with all roots in the subfield |
| `SplitsIsomorphism` | a ring isomorphism `f` carries a polynomial over `R` that splits over `R` to one that splits over `S`: `polynomial_splits(S, λi. f(p(i)))` |
| `SeparableDivisor` | a divisor of a separable polynomial is separable |
| `SeparableMul` | over a commutative ring, a product of coprime separable polynomials is separable |
| `DistinctLinearProduct` | over a field, the product of the linear factors `x - a` over a finite `S` is over the field, separable and split, has root set exactly `S`, and is coprime to `x - a` at each point of the field off `S` |
| `LinearProductMonic` | over a commutative ring in which `1 ≠ 0`, the product of the linear factors `x - a` over a finite `S` is monic of degree `card(S)` |
| `LinearFactorProduct` | over a commutative ring in which `1 ≠ 0`, the product of the linear factors `x - z` over a finite `S` is a monic polynomial over the ring of degree `card(S)`, whose value at `t` is the product of the `t - z` |
| `MonicRootsProduct` | over a field, a monic polynomial whose root set `S` has as many points as its degree is the product of `x - a` over `S` |
| `MonicRootsSplits` | over a field, a monic polynomial with as many roots as its degree splits |
| `PowerMinusOneMonic` | over a commutative ring in which `1 ≠ 0`, `xⁿ − 1` for `0 < n` is monic of degree `n` with integer coefficients |
| `PowerMinusOneRoot` | a point `z` of a commutative ring is a root of `xⁿ − 1` exactly when `zⁿ = 1` |
| `PowerMinusOneSeparable` | over a field in which `n·1 ≠ 0`, `xⁿ − 1` is separable, with Bézout coefficients `−1` and `(n·1)⁻¹x` |
| `PowerMinusConstantSeparable` | over a field in which `c ≠ 0` and `n·1 ≠ 0`, `xⁿ − c` is separable, with Bézout coefficients `−c⁻¹` and `c⁻¹(n·1)⁻¹x` |
| `SeparableMono` | separable over `K ⊆ c` is separable over `c` |
| `SeparableCoefficientMap` | a ring homomorphism `f` applied to every coefficient keeps a polynomial over `c` separable: `polynomial_separable(S, λi. f(p(i)))` |
| `SeparableIffDerivative` | over a field, an irreducible polynomial is separable ⇔ its derivative is not zero |
| `CharZeroIrreducibleSeparable` | An irreducible polynomial over a characteristic-zero subfield is separable |
| `SeparableRootSimple` | over a commutative ring in which `1 ≠ 0`, a root of a separable polynomial is simple: the derivative does not vanish there |
| `SeparableNonzero` | over a commutative ring in which `1 ≠ 0`, a separable polynomial is nonzero |
| `SeparableFactorsShareNoRoot` | over a commutative ring in which `1 ≠ 0`, the two factors of a separable product share no root in `c` |
| `SeparableSplitsRoots` | over a field, a separable polynomial that splits has exactly `polynomial_degree(p)` roots in `c` |
| `SeparableCoprime` | a polynomial is separable exactly when it is coprime to its derivative |
