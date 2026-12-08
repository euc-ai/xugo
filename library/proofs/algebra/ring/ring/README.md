# ring — a ring with one

A ring is one `R:ring_ops(A)` record holding `add`, `zero`, `neg`,
`mul`, `one`, `sub` and `carrier`. The predicate `ring_on(R)` states the
ring axioms on `R.carrier`: the additive group `additive_group(R)` is an
abelian group on it, the product is closed on it, associates and has
`R.one` on both sides, it distributes over the sum on both sides, and
the difference is the sum with the negation. The whole-type predicate
`ring(R)` states the same axioms, unguarded, on every element of A. A
commutative ring (`comm_ring`) is a ring whose product commutes.

Under a record binder the fields carry arithmetic notation: `x + y` is
`R.add(x, y)`, `x - y` is `R.sub(x, y)`, `x * y` is `R.mul(x, y)` and
`-x` is `R.neg(x)`. Distinguished elements are `R.zero` and `R.one`.
Below, c denotes `R.carrier`.

The product has no structure predicate of its own: its monoid laws are
the definition's conjuncts, and its powers are those of the monoid
chapter's `monoid_pow`, spelled `monoid_pow(R.mul, R.one, x, n)`. The
additive group is read through `AddGroupOn`, and every group or
commutative-monoid law at it is that chapter's law read there.

## The structures and their axioms

Every law is proved once, on the carrier, and stated beside it on the
whole type where a reader needs it: the whole-type ring is the ring on
`𝕌` (`RingOnUniverse`), and its law is the view of the carrier law.

| member | statement |
|---|---|
| `Ring` | `ring(R)` ⇔ the abelian additive group, the associative product with a two-sided one, distributivity on both sides and the subtraction law, on all of A |
| `RingOn` | `ring_on(R)` ⇔ the same axioms for the members of c, with one in c and c closed under the product |
| `RingOnUniverse` | `ring(R) ⇔ ring_on(restrict_ring(R, 𝕌))` |
| `AddGroupOn` | `abelian_group_on(additive_group(R))` |
| `AddGroup` | `abelian_group(additive_group(R))` |
| `OneIn` | `R.one ∈ R.carrier` |
| `MulIn` | `x ∈ R.carrier ∧ y ∈ R.carrier ⇒ x * y ∈ R.carrier` |

| whole type | on a set | statement |
|---|---|---|
| `MulAssoc` | `MulAssocOn` | `x * (y * z) = x * y * z` |
| `OneMul` | `OneMulOn` | `R.one * x = x` |
| — | `MulOneOn` | `x * R.one = x` |
| — | `LeftDistribOn` | `x * (y + z) = x * y + x * z` |
| — | `RightDistribOn` | `(x + y) * z = x * z + y * z` |
| — | `SubAddNegOn` | `x - y = x + -y` |

## What zero does to a product

| member | statement |
|---|---|
| `MulLeftZeroOn` | `R.zero * x = R.zero`: zero · x is its own double, so it is the additive identity |
| `MulRightZeroOn` | `x * R.zero = R.zero`, by the same argument from the left distributive law |

## Powers, numerals and commuting members

The ring's numeral n is `monoid_pow(R.add, R.zero, R.one, n)`, n copies
of one summed. Two members commute when `c * d = d * c`; a numeral
commutes with every member, and a power of c with every member c
commutes with.

| member | statement |
|---|---|
| `PowIn` | `x ∈ R.carrier ⇒ monoid_pow(R.mul, R.one, x, n) ∈ R.carrier` |
| `OnePowOn` | `monoid_pow(R.mul, R.one, R.one, n) = R.one` |
| `MulLeftCommuteOn` | `x * y = y * x ⇒ x * (y * z) = y * (x * z)` |
| `PowCommuteOn` | `c * d = d * c ⇒ monoid_pow(R.mul, R.one, c, n) * d = d * monoid_pow(R.mul, R.one, c, n)` |
| `NumeralCommuteOn` | `monoid_pow(R.add, R.zero, R.one, n) * x = x * monoid_pow(R.add, R.zero, R.one, n)` |

## The characteristic

The ring's numerals read its addition, zero and one alone, and so does
its characteristic: `characteristic_zero(R)` says that no positive
numeral is `R.zero`, and `ring_prime_characteristic(R, p)` that `p` is a
prime whose numeral is `R.zero`. For a nonzero ring the latter is its
characteristic; the zero ring satisfies it at every prime.

| member | statement |
|---|---|
| `CharacteristicZeroDef` | `characteristic_zero(R)` ⇔ every positive natural additive power of `R.one` is nonzero |
| `PrimeCharacteristicDef` | `ring_prime_characteristic(R, p)` ⇔ `p` is prime and the `p`-fold sum of `R.one` is `R.zero` |
| `CharacteristicZeroMultipleOfOneInjective` | in characteristic zero, `n` copies of `R.one` equal `d` copies only when `n = d`: the k extra copies of the larger count vanish, so k = 0 |

## Finite sums and the binomial theorem

A ring's finite sum is `module_sum(R.add, R.zero, s, F)`, the finite sum
of its additive monoid (`finite_sum`). A common factor comes out of a
sum on either side. For two members c and d that commute, `c * d = d *
c`, the binomial theorem expands `(c + d)ⁿ` term by term: multiplying
the n-th row by c raises the power of c in each term, and by d the
power of d, since the numerals commute with both and the powers of c
with d; Pascal's rule joins the two shifted rows. In prime
characteristic p every coefficient strictly between 0 and p is a
multiple of p, hence zero, so the p-th power is additive on c and d.

| member | statement |
|---|---|
| `LeftDistribSumOn` | `finite(s)`, `c ∈ R.carrier`, `F` in `R.carrier` on `s` ⇒ `c * module_sum(R.add, R.zero, s, F) = module_sum(R.add, R.zero, s, λx. c * F(x))` |
| `RightDistribSumOn` | the same hypotheses ⇒ `module_sum(R.add, R.zero, s, F) * c = module_sum(R.add, R.zero, s, λx. F(x) * c)` |
| `BinomialTheoremCommuting` | `c, d ∈ R.carrier`, `c * d = d * c` ⇒ `(c + d)ⁿ` is the sum over `0 .. n` of $\binom{n}{k} c^k d^{n-k}$, the coefficient the numeral `monoid_pow(R.add, R.zero, R.one, binomial(n, k))` |
| `FrobeniusCommuting` | `ring_prime_characteristic(R, p)`, `c, d ∈ R.carrier`, `c * d = d * c` ⇒ `(c + d)^p = c^p + d^p` |

## The endomorphisms of an abelian group

`endomorphism_ring(G)` is a ring record on maps `A → A`: its members are
the homomorphisms of G into itself that send every point off `G.carrier`
to `G.one`, added, negated and subtracted pointwise in G, multiplied by
composition, with the constant map to `G.one` as zero and the identity
on the carrier as one. Two maps are equal only when they agree at every
point, so each endomorphism is one member, fixed by its values on the
carrier; the one is the identity there and `G.one` off it, as every
member is. When G is abelian the members form a ring, and a power in it
is an iterate on the carrier.

| member | statement |
|---|---|
| `EndomorphismRingDef` | `endomorphism_ring(G)`: the members, the pointwise sum, the constant map to `G.one`, the pointwise inverse, composition, the identity on the carrier and the pointwise difference |
| `EndomorphismRingOn` | `abelian_group_on(G) ⇒ ring_on(endomorphism_ring(G))` |
| `EndomorphismPowIterate` | `x ∈ G.carrier ⇒ monoid_pow(endomorphism_ring(G).mul, endomorphism_ring(G).one, f, n)(x) = function_iterate(f, n, x)` |
