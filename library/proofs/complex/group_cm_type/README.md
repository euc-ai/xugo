# group_cm_type — CM types of a finite abelian group: a difference of two at a prescribed kernel, and the rational spaces that contain none

Let G be a finite abelian group and c an element of order two. A CM type
is a subset S of G holding exactly one point of each pair {t, c·t}, and
the difference of two CM types, 1_S − 1_{S′}, is a function on G with
values 0 and ±1 that changes sign under translation by c. This chapter
proves the two combinatorial facts behind the theorem that the
de Rham–Betti group of an abelian variety with complex multiplication by
an abelian CM field is its Mumford–Tate group (Krisman,
hexagon:2611.01273, §3 and §4); G is there the Galois group of the CM
field and c complex conjugation.

The first is Lemma C, stated through Fourier coefficients: for a
character χ with χ(c) = −1 there are CM types S and S′ whose difference
has a nonzero coefficient at a character ψ exactly when ψ has the kernel
of χ (`GroupCmTypeKernelDifference`). The second is the paper's Steps 1
to 3, the space of relations: in a set V of functions on G closed under
sums, rational multiples and translation, holding neither the constant 1
nor a difference of two distinct CM types, a rational-valued f with
f + f∘c constant is zero on G (`GroupCmTypeRelationSpace`). The sections
below take the proofs in the order they build on each other.

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.

## The definition (definitions.go)

| constant | reading |
|---|---|
| `group_cm_type(G, c, S)` | S ⊆ G, and for each t in G exactly one of t, c·t lies in S |

## Lemma C's construction (ladder.go)

Lemma C's difference is built one prime at a time. Start from the kernel
of χ with its c-translate subtracted; for each odd prime q at which χ takes
a value of order q, subtract the translate by an element w at which it
does. Each rung multiplies the coefficient at ψ by 1 − ψ(w) and keeps the
values in {0, ±1}: the function stays supported where
$\chi(t)^{2\cdot k!} = 1$, and the translate by w, with χ(w) of prime
order k + 1 not dividing 2·k!, lands off that support.

| member | statement |
|---|---|
| `translateDifferenceCoefficient` | subtracting from a real function f its translate f(a⁻¹·) multiplies its coefficient at each homomorphism ψ into the nonzero complex numbers by 1 − ψ(a) |
| `ladderRung` | for x with values 0, ±1, changing sign under c and vanishing where χ(t)^M ≠ 1, and w with χ(w) of prime order q not dividing M: x − x(w⁻¹·) has values 0, ±1, changes sign under c, vanishes where $\chi(t)^{M\cdot q} \ne 1$, and has at each ψ the coefficient of x times 1 − ψ(w) |
| `kernelLadder` | for χ(c) = −1 and each k, a function with values 0, ±1 changing sign under c and vanishing where $\chi(t)^{2\cdot k!} \ne 1$, whose coefficient at a character ψ is $(1 - \psi(c))\cdot\prod_q (1 - \psi(w_q))\cdot\sum_{\ker\chi}\psi$, the product over the odd primes q ≤ k at which χ takes a value of order q, w_q the chosen element with χ(w_q) of order q |

## Lemma C (type_difference.go)

Lemma C takes the construction at k = |G|: every odd prime at which χ
takes a value of that order divides |G|, so the product runs over all of
them. The coefficient
$(1 - \psi(c))\cdot\prod_q (1 - \psi(w_q))\cdot\sum_{\ker\chi}\psi$ is
nonzero exactly when ψ is trivial on the kernel of χ (the kernel sum) and
on no value of prime order outside it (`kernelSeparation`), that is, when
ψ has the kernel of χ. The function's values 0, ±1 and its sign change under c
make it the difference of two CM types.

| member | statement |
|---|---|
| `involutionInverse` | an element c with c·c = 1 is its own inverse, and translating by c twice is the identity |
| `groupCmTypeExists` | for c ≠ 1 with c·c = 1, a CM type exists: one chosen point of each pair {t, c·t} |
| `oddSignFunctionTypeDifference` | a real function with values in {0, ±1} that changes sign under translation by c is the difference of the indicators of two CM types |
| `kernelSeparation` | for homomorphisms χ, ψ of a finite group into the nonzero complex numbers with χ(c) = −1 and ψ trivial on the kernel of χ: ψ has exactly that kernel if and only if ψ(c) ≠ 1 and ψ(w) ≠ 1 for each odd prime q at which χ takes a value of order q, w the chosen element with χ(w) of order q |
| `indicatorCoefficient` | the coefficient at ψ of 1_S − 1_{S′}, summed over a finite s holding S and S′, is ψ summed over S less ψ summed over S′ |
| `GroupCmTypeKernelDifference` | Lemma C: for χ(c) = −1 (c·c = 1) there are CM types S, S′ with $\sum_S \psi \ne \sum_{S'} \psi$ exactly for the characters ψ with the kernel of χ |

## The rational inverse (rational_inverse.go)

The coefficient of a rational function at a power χʲ is one rational
polynomial evaluated at χ(g)ʲ, grouping the points of G by the exponent
a(t) with χ(t) = χ(g)^a(t); in the other direction a rational polynomial
evaluated at ψ(g) is the coefficient at ψ of a rational function, grouping
the exponents i by the point gⁱ. Both are one regrouping of a finite sum by
the fibres of a map, read in opposite directions.
Between the two sits the field theory: character values are algebraic
numbers, a nonzero rational polynomial value p(ω) has an inverse q(ω) with q
rational, and q inverts p at every conjugate of ω, which by the cyclotomic
theorem includes ψ(g) for every character ψ with the kernel of χ
(`group_character.CharacterValueAlgebraic`,
`algebraic_element.AdjoinPolynomialInverse`,
`algebraic_element.MinimalPolynomialConjugateRoot`).

| member | statement |
|---|---|
| `complexRationalImage` | the rational numbers of ℂ are exactly the rational reals |
| `complexEvalBelow` | a complex polynomial with no coefficient from n on takes at z the value $\sum_{i=0}^{n-1} P(i)\cdot z^i$ |
| `fourierCoefficientPolynomial` | when the values of χ on a finite group are powers of χ(g), the coefficients of a rational-valued function at the powers χʲ are one rational polynomial evaluated at χ(g)ʲ |
| `polynomialFourierPreimage` | a rational polynomial evaluated at ψ(g) is, for every character ψ, the coefficient at ψ of one rational-valued function |
| `kernelConjugate` | homomorphisms into the nonzero complex numbers with one kernel take conjugate values: ψ(g) has the minimal polynomial of χ(g) over ℚ |
| `rationalKernelInverse` | for a rational function f with a nonzero coefficient at χ, a rational u whose coefficient times f's is 1 at every character with the kernel of χ |

## The space of relations (relation_space.go)

V holds no nonzero constant, so f + f∘c, constant and in V, is 0: f
changes sign under c (`relationOdd`). A nonzero f then has a character χ
with a nonzero coefficient, and χ(c) = −1 because f changes sign under
c. Convolving f with the rational inverse u of its coefficient on the
kernel class of χ, and then with Lemma C's difference x of two CM types,
gives y in V whose coefficient is x's at every character: on the kernel
class û·f̂ = 1, and off it x̂ vanishes. So y = x on G, a difference of
two distinct CM types in V.

| member | statement |
|---|---|
| `relationOdd` | a rational-valued function f of V with f + f∘c constant changes sign under translation by c: were f + f∘c a nonzero constant k, (1/k)·(f + f∘c) would be the constant 1 in V |
| `rationalConvolutionClosed` | V is closed under convolution s ↦ Σ_a u(a)·f(a⁻¹·s) with a rational function u on G |
| `realConvolutionCoefficient` | the coefficient of the convolution of two real functions is the product of their coefficients |
| `oddCoefficientSign` | a function that changes sign under c, where c·c = 1, has nonzero coefficients only at characters with χ(c) = −1 |
| `realCoefficientsDetermine` | a real function on a finite abelian group is determined by its Fourier coefficients |
| `GroupCmTypeRelationSpace` | in a set V of functions on G, closed under sums, rational multiples and translation, holding neither the constant 1 nor a difference of two distinct CM types, a rational-valued f with f + f∘c constant is zero on G |
