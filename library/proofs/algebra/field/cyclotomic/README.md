# cyclotomic — the cyclotomic polynomials of a field and their irreducibility over ℚ

The n-th cyclotomic polynomial of a field L, `cyclotomic_polynomial(L, n)`,
is the product of x − z over the elements z of L of multiplicative order n,
the primitive n-th roots of unity that L holds. The chapter's theorem is
that in characteristic zero, when L holds an element of order n, this
polynomial has integer coefficients, is irreducible over ℚ, has degree
φ(n), and is the minimal polynomial over ℚ of each of its roots.

The proof is Dedekind's, through the minimal polynomial f over ℚ of an
n-th root of unity ζ. Since ζ is a root of the monic integer polynomial
xⁿ − 1, Gauss's lemma puts f in ℤ[x], and the cofactor h of xⁿ − 1 = f·h,
the quotient by the monic f, lies in ℤ[x] too. For a prime p not dividing n
the claim is that ζᵖ is again a root of f: otherwise it is a root of h, so f
divides h(xᵖ) over ℚ, hence over ℤ, f being monic. Carried into an
algebraically closed field of characteristic p, into which the integers of L
map through ℤ, f still divides h(xᵖ), and at a root β of f,
h(βᵖ) = h(β)ᵖ: β is a root of h as well, a double root of xⁿ − 1, which is
separable because p does not divide n. Composing primes, f vanishes at ζᵏ
for every k prime to n, so ζ and ζᵏ have one minimal polynomial over ℚ.
For ζ of order n, f therefore vanishes at every element of order n.
Conversely a root α of f, of order e, makes f — α's minimal polynomial —
divide xᵉ − 1, so ζᵉ = 1 and e = n; and f, separable in characteristic zero
and split in L as a divisor of xⁿ − 1, is the product of x − z over its
roots, the elements of order n: Φₙ.

The facts about xⁿ − 1 and the roots of unity the proof stands on are
general and live below this chapter: algebra/ring/polynomial/separable_polynomial
(xⁿ − 1 is monic, vanishes at the n-th roots of unity, is separable away from
the characteristic) and algebra/field/roots_of_unity (the elements of order
n are the φ(n) powers of ζ prime to n).

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.

## The definition (definitions.go)

| constant | reading |
|---|---|
| `cyclotomic_polynomial(L, n)` | the product of x − z over the z ∈ L of multiplicative order n |

## Gauss's lemma and the conjugate roots (conjugates.go)

| member | statement |
|---|---|
| `MinimalPolynomialIntegerCoefficients` | in a field of characteristic zero, the minimal polynomial over ℚ of an element integral over ℤ has integer coefficients (Gauss's lemma) |
| `RootOfUnityPrimeConjugate` | for an n-th root of unity ζ in a field of characteristic zero and a prime p not dividing n, ζᵖ has the same minimal polynomial over ℚ as ζ (Dedekind's argument, reduction modulo p) |
| `RootOfUnityCoprimeConjugate` | for an n-th root of unity ζ in a field of characteristic zero and k prime to n, ζᵏ has the same minimal polynomial over ℚ as ζ |

## The cyclotomic polynomial (cyclotomic_polynomial.go)

| member | statement |
|---|---|
| `CyclotomicMinimalPolynomial` | in characteristic zero, the minimal polynomial over ℚ of an element of order n > 0 is the n-th cyclotomic polynomial |
| `CyclotomicIrreducible` | in characteristic zero, when L holds an element of order n > 0, Φₙ has integer coefficients, is irreducible over ℚ, and has degree φ(n) |
