# mason_stothers — the Mason–Stothers theorem for polynomials and its corollaries

The Mason–Stothers theorem bounds the degrees of the repeated factors of
two coprime polynomials and their sum. It holds over an integral domain
and in every characteristic, and here it is read off the Wronskian
`polynomial_wronskian(p, q)` of two polynomials. The chapter states the
theorem for divisors of a polynomial and its derivative rather than for
the radical, so it needs no factorization into irreducibles, and it
derives three corollaries from it: Mason–Stothers for a sum of powers
`xᵃ + yᵇ = zᶜ`, the generalized Fermat, or Fermat–Catalan, equation for
polynomials with Fermat's equation among its cases, and Davenport's bound
for `f³ − g²`. Coprimality, divisibility and the derivative come from
`polynomial` and `polynomial_division`.

## The Wronskian and the theorem

The Wronskian of two polynomials is `p q' − p' q`, written
`polynomial_wronskian(p, q)`. Four of its properties give the theorem by
Snyder's argument. It does not change when one argument is added to the
other, `W(p, p + q) = W(p + q, q) = W(p, q)`, so the pairs `(p, q)`,
`(p, p + q)` and `(p + q, q)` share one Wronskian. A common divisor of `p`
and `p'` divides the Wronskian of `p` with any polynomial. It vanishes from
`deg p + deg q` on. And for coprime `p` and `q` not both of zero derivative
it is not zero. So for coprime `p`
and `q` not both of zero derivative, divisors `d` of `p` and `p'`, `e` of
`q` and `q'`, and `f` of
`p + q` and its derivative are pairwise coprime and have their product
dividing a nonzero polynomial whose degree is below the degree sum of any
two of `p`, `q` and `p + q`.

The theorem is stated for such divisors rather than for the radical.
`p` divided by its radical is one such `d`, in every characteristic, and
taking it and its like for `e` and `f` gives the classical form: the
largest of the three degrees is below the degree of the radical of
`p q (p + q)`. The divisor form needs no factorization into irreducibles,
and it is the form the corollaries use. For a sum of powers
`xᵃ + yᵇ = zᶜ` it takes the powers one below the exponents as the
divisors, and its bounds put each of `a·deg x`, `b·deg y` and `c·deg z`
below `deg x + deg y + deg z`. Scaling those three bounds by `bc`, `ca`
and `ab` gives the generalized Fermat, or Fermat–Catalan, equation for
`1/a + 1/b + 1/c ≤ 1`; Fermat's equation is its case `a = b = c = n`.
Davenport's bound, `deg f + 2 ≤ 2·deg(f³ − g²)`, is the case
`g² + h¹ = f³` with `h = f³ − g²`. Throughout, "zero derivative" is what
"constant" becomes in every characteristic.

| member | statement |
|---|---|
| `PolynomialWronskianDef` | `polynomial_wronskian(p, q)` = `polynomial_mul(p, q') - polynomial_mul(p', q)`, the prime the derivative |
| `WronskianOver`, `WronskianSum` | the Wronskian of polynomials over `c` is over `c`, and `W(p, p + q) = W(p + q, q) = W(p, q)` |
| `WronskianDivisor`, `WronskianVec` | a common divisor of `p` and `p'` divides `W(p, q)` and `W(q, p)`; `W(p, q)` vanishes from `deg p + deg q` on |
| `WronskianNonzero` | over an integral domain, coprime `p` and `q` not both of zero derivative have a nonzero Wronskian |
| `WronskianDivisorProduct` | for coprime `p`, `q`, divisors `d` of `p`, `p'`, `e` of `q`, `q'`, `f` of `p + q` and its derivative have `polynomial_mul(polynomial_mul(d, e), f)` dividing `W(p, q)` |
| `MasonStothers` | over an integral domain, with `p`, `q`, `d`, `e`, `f` as above and `p`, `q` not both of zero derivative, `deg d + deg e + deg f` is below `deg p + deg q`, `deg p + deg(p + q)` and `deg q + deg(p + q)` |
| `MasonStothersPowers` | over an integral domain, for nonzero `a`, `b`, `c` with `polynomial_pow(x, a) + polynomial_pow(y, b) = polynomial_pow(z, c)`, the two powers on the left coprime and the three powers not all of zero derivative, each of `a · deg x`, `b · deg y`, `c · deg z` is below `deg x + deg y + deg z` |
| `FermatCatalanPolynomial` | over an integral domain, for `a`, `b`, `c` not zero in the ring with `ab + bc + ca ≤ abc`, that is `1/a + 1/b + 1/c ≤ 1`, `polynomial_pow(x, a) + polynomial_pow(y, b) = polynomial_pow(z, c)` with `x`, `y` coprime gives `x`, `y`, `z` of zero derivative |
| `FermatPolynomial` | over an integral domain, for `n ≥ 3` not zero in the ring, `polynomial_pow(x, n) + polynomial_pow(y, n) = polynomial_pow(z, n)` with `x`, `y` coprime gives `x`, `y`, `z` of zero derivative |
| `DavenportCoprime` | for coprime `f`, `g` with `f' ≠ 0`, over an integral domain where `3` is not zero, `deg f + 2 ≤ 2 · deg(f³ − g²)` |
