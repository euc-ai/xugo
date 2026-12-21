# comm_ring — a commutative ring with one

A ring is one `R:ring_ops(A)` record holding `add`, `zero`, `neg`,
`mul`, `one`, `sub` and `carrier`. The predicate `comm_ring_on(R)` says
that R is a ring on `R.carrier` (`ring_on(R)`, the ring chapter) whose
product commutes there. The whole-type predicate `comm_ring(R)` says the
same of `ring(R)` on every element of A, using the same operation
fields. Its meaning does not depend on `R.carrier`.

The additive group is `additive_group(R)`. Multiplication and its
identity give the commutative monoid. Under a record binder the fields
carry arithmetic notation: `x + y` is `R.add(x, y)`, `x - y` is
`R.sub(x, y)`, `x * y` is `R.mul(x, y)` and `-x` is `R.neg(x)`.
Distinguished elements are `R.zero` and `R.one`.

The bridge `CommRingOnUniverse` identifies `comm_ring(R)` with
`comm_ring_on(restrict_ring(R, 𝕌))`. Each carrier law keeps its guarded
`On` interface, and its bare whole-type view discharges those guards
through `CommRingAtUniverse`; the alternating-sign laws are carrier laws
only. A subring is `subring(R, S)`, read as a
ring of its own through `restrict_ring(R, S)`; quotients and
localizations supply their own records. Below, c denotes
`R.carrier`.

The characteristic of a ring, `characteristic_zero(R)` and
`ring_prime_characteristic(R, p)`, reads only its addition, zero and one,
and is defined in the ring chapter.

## The structures and their axioms

Every law of the ring is proved once, for a commutative ring on a SET —
`comm_ring_on(R)`, a ring on `R.carrier` whose product commutes for the
members of `R.carrier` — and stated beside it for the whole type, where
it reads unguarded: the whole-type ring is the ring on `𝕌`, and its law
is the view of the set's. The ring and commutativity are the axioms; the
additive group, the commutative multiplicative monoid, distributivity
and the subtraction law are laws read through the ring, and the closure
laws say which terms a proof forms lie in `R.carrier`. In its monoid
form a commutative ring is an abelian group and a commutative monoid
joined by one distributive law: commutativity gives the other. The fold laws
stay on the whole type, where the fold lives. A quotient ring and a
localization are rings on sets and nothing else, and they read every
law here at their classes.

| member | statement |
|---|---|
| `CommRing` | `comm_ring(R) ⇔ ring(R) ∧ (∀x y:A. R.mul(x, y) = R.mul(y, x))` |
| `CommRingOn` | `comm_ring_on(R) ⇔ ring_on(R) ∧` the product commutes for members of `R.carrier` |
| `CommRingOnUniverse` | `comm_ring(R) ⇔ comm_ring_on(restrict_ring(R, 𝕌))` |
| `Ring`, `RingOn` | `ring(R)`, `ring_on(R)` |
| `MulComm`, `MulCommOn` | `x * y = y * x`, on the whole type and for members of `R.carrier` |
| `CommRingOnMonoidIff` | `comm_ring_on(R)` ⇔ the abelian group on `R.carrier`, the commutative monoid `comm_monoid_on(R.carrier, R.mul, R.one)`, `x * (y + z) = x * y + x * z` and `x - y = x + -y` for its members |
| `CommRingMonoidIff` | `comm_ring(R)` ⇔ `abelian_group(additive_group(R))`, `comm_monoid(R.mul, R.one)`, distributivity and the subtraction law on all of A |
| `AddGroup` | `abelian_group(additive_group(R))` |
| `AddGroupOn` | `abelian_group_on(additive_group(R))` |
| `AddMonoid` | `comm_monoid(R.add, R.zero)` |
| `AddMonoidOn` | `comm_monoid_on(R.carrier, R.add, R.zero)` |
| `MulMonoid` | `comm_monoid(R.mul, R.one)` |
| `MulMonoidOn` | `comm_monoid_on(R.carrier, R.mul, R.one)` |
| `ZeroIn`, `OneIn` | `R.zero ∈ R.carrier`, `R.one ∈ R.carrier` |
| `AddIn`, `MulIn`, `SubIn` | `x ∈ R.carrier ∧ y ∈ R.carrier ⇒ x + y ∈ R.carrier`, the product and the difference likewise |
| `NegIn` | `x ∈ R.carrier ⇒ -x ∈ R.carrier` |
| `ClosedSubsetRingOn` | `T ⊆ R.carrier` holding `R.zero` and `R.one` and closed under `+`, `-x` and `*` ⇒ `comm_ring_on(restrict_ring(R, T))` |

| whole type | on a set | statement |
|---|---|---|
| `LeftDistrib` | `LeftDistribOn` | `x * (y + z) = x * y + x * z` |
| `SubAddNeg` | `SubAddNegOn` | `x - y = x + -y` |
| — | `SubAddCancelOn` | `x - y + y = x` |
| — | `SubEqZeroIffOn` | `x - y = R.zero ⇔ x = y` |

## Subrings

`subring(R, S)` says that `S` lies in `R.carrier`, holds `R.zero` and
`R.one`, and is closed under the sum, the negation and the product. It
asks nothing of `R`, as `subgroup` and `subfield` ask nothing of theirs.
Under a ring on `R.carrier` it is exactly a subset on which the ring's
operations make a ring of their own, `restrict_ring(R, S)`: every axiom
on `S` is an instance of the ring's on `R.carrier`.

| member | statement |
|---|---|
| `SubringDef` | `subring(R, S) ⇔ S ⊆ R.carrier ∧ R.zero ∈ S ∧ R.one ∈ S ∧` closure under `R.add`, `R.neg` and `R.mul` |
| `SubringSubset`, `SubringZero`, `SubringOne` | a subring lies in the carrier and holds zero and one |
| `SubringAdd`, `SubringNeg`, `SubringMul` | it holds sums, negations and products of its members |
| `SubringRestrict` | `subring(R, S) ∧ S ⊆ T ⇒ subring(restrict_ring(R, T), S)` |
| `SubringRingOn` | `subring(R, S) ⇔ S ⊆ R.carrier ∧ comm_ring_on(restrict_ring(R, S))` |
| `CarrierSubring` | `subring(R, R.carrier)` |
| `SubringOfRestrict` | `X ⊆ R.carrier ∧ subring(restrict_ring(R, X), P) ⇒ subring(R, P)` |
| `ChainUnionSubring` | the union of a nonempty chain of subrings is a subring |

## What the two operations say to each other

| whole type | on a set | statement |
|---|---|---|
| `RightDistrib` | `RightDistribOn` | `(x + y) * z = x * z + y * z` |
| `MulLeftZero` | `MulLeftZeroOn` | `R.zero * x = R.zero` |
| `MulRightZero` | `MulRightZeroOn` | `x * R.zero = R.zero` |
| `MulLeftNeg` | `MulLeftNegOn` | `-x * y = -(x * y)` |
| `MulRightNeg` | `MulRightNegOn` | `x * -y = -(x * y)` |
| `MulNegNeg` | `MulNegNegOn` | `-x * -y = x * y` |
| `NegOneMul` | `NegOneMulOn` | `-R.one * x = -x` |

## Powers of a negation

The ring's power is its multiplicative monoid's (`comm_monoid.MonoidPowDef`),
spelled `monoid_pow(R.mul, R.one, x, n)` with the ring's components. An even
power forgets the sign — both sides are the `n`-th power of one square,
and `(−x)·(−x) = x·x` — and an odd power keeps it.

| member | statement |
|---|---|
| `NegPowEven` | `monoid_pow(R.mul, R.one, -x, 2 * n) = monoid_pow(R.mul, R.one, x, 2 * n)` |
| `NegPowOdd` | `monoid_pow(R.mul, R.one, -x, 2 * n + 1) = -monoid_pow(R.mul, R.one, x, 2 * n + 1)` |
| `ZeroPowOn` | a positive power of zero is zero |

## The alternating signs

The alternating signs one, −one, one, … are `alternating_sign(i)`, the
ring's one negated i times (`group.AlternatingSignDef`), written under
the ring with its one and negation implicit; a double complex's total
boundary carries them on its vertical part.
They lie in the carrier, follow the exponent law, square to one,
cancel in adjacent pairs, and are the powers of −one.

| member | statement |
|---|---|
| `AlternatingSignIn` | every sign lies in `R.carrier`: `group.AlternatingSignIn` at the additive group and `R.one` |
| `AlternatingSignAdd` | `alternating_sign(p + j) = alternating_sign(p) * alternating_sign(j)` |
| `AlternatingSignSquare` | `alternating_sign(n) * alternating_sign(n) = R.one` |
| `AlternatingSignSuc` | `alternating_sign(n + 1) + alternating_sign(n) = R.zero` |
| `NegOnePowAlternatingSign` | `monoid_pow(R.mul, R.one, -R.one, n) = alternating_sign(n)` |

## The ring's numerals

The additive power of one, `monoid_pow(R.add, R.zero, R.one, n)` — n copies of
one summed — is the ring's numeral n: with
`comm_monoid.PowAdd` at the additive monoid it adds, and here it
multiplies, so the additive powers of one are a copy of ℕ inside every
commutative ring. The arithmetic closer's structure ring folds its
coefficients with these two laws.

| whole type | on a set | statement |
|---|---|---|
| `AddPowMul` | `AddPowMulOn` | `monoid_pow(R.add, R.zero, R.one, m * n) = monoid_pow(R.add, R.zero, R.one, m) * monoid_pow(R.add, R.zero, R.one, n)` |

## The two fold laws a ring carries

Each operation is a commutative monoid, so each folds: Σ and Π over any
ring are the fold mechanism read at these laws.

| member | statement |
|---|---|
| `MonoidalAdd` | `monoidal_op(R.add)` |
| `NeutralAdd` | `neutral_elem(R.add) = R.zero` |
| `MonoidalMul` | `monoidal_op(R.mul)` |
| `NeutralMul` | `neutral_elem(R.mul) = R.one` |

## Finite sums in a ring

A ring's finite sum is `module_sum(R.add, R.zero, s, F)`, the finite sum
of its additive monoid (`finite_sum`, read at `AddMonoidOn`). A factor
common to every term comes out of the sum in any ring
(`ring.LeftDistribSumOn`), and so do the binomial theorem and the
additivity of the p-th power in prime characteristic p for two members
that commute (`ring.BinomialTheoremCommuting`, `ring.FrobeniusCommuting`);
in a commutative ring any two members do.

| member | statement |
|---|---|
| `NatSumNumeral` | `finite(s)` ⇒ the numeral of `nat_sum(s, m)` is `module_sum(R.add, R.zero, s, λi. monoid_pow(R.add, R.zero, R.one, m(i)))`: `finite_sum.PowNatSum` at the additive monoid |
| `GeometricSum` | `w ∈ R.carrier` ⇒ `(w - R.one) * module_sum(R.add, R.zero, {a \| a < n}, λa. monoid_pow(R.mul, R.one, w, a)) = monoid_pow(R.mul, R.one, w, n) - R.one`: by induction on n, the range below suc(n) is the range below n with n laid in (`finite_sum.ModuleSumInsert`), and (w − 1)·wⁿ = wⁿ⁺¹ − wⁿ telescopes |
| `BinomialTheoremRing` | `a, b ∈ R.carrier` ⇒ `(a + b)ⁿ` is the fold over `0 .. n` of the binomial terms $\binom{n}{j} a^j b^{n-j}$: a and b commute, so `ring.BinomialTheoremCommuting` expands the power, and its finite sum is the fold |
| `FrobeniusAdditive` | `ring_prime_characteristic(R, p)`, `a, b ∈ R.carrier` ⇒ `(a + b)^p = a^p + b^p`: a and b commute, so `ring.FrobeniusCommuting` applies |
| `PairSum` | [Proof](sums.go) `u ≠ v`, `f(u), f(v) ∈ R.carrier` ⇒ `module_sum(R.add, R.zero, {u, v}, f) = f(u) + f(v)`: u is a new index of `{v}` (`finite_sum.ModuleSumInsert`), and the sum over `{v}` is its one term |
| `IndicatorWeightedSum` | `finite(L)`, `K ⊆ L`, `f(u) ∈ R.carrier` on L ⇒ `module_sum(R.add, R.zero, L, λu. COND(u ∈ K, R.one, R.zero) * f(u)) = module_sum(R.add, R.zero, K, f)`: the weighted terms vanish off K (`finite_sum.ModuleSumSupport`) and are the terms themselves on K |
| `ConvolutionInterchange` | `finite(I)`, `finite(K)`, c, p, a in `R.carrier` ⇒ `module_sum(R.add, R.zero, I, λu. c(u) * module_sum(R.add, R.zero, K, λz. p(u, z) * a(z))) = module_sum(R.add, R.zero, K, λz. module_sum(R.add, R.zero, I, λu. c(u) * p(u, z)) * a(z))`: distribute, exchange the two finite sums (`finite_sum.ModuleSumSwap`), factor a(z) out |
| `ProductOfSumsOn` | `finite(J)`, `finite(X(s))` for s ∈ J, `F(s, i) ∈ R.carrier` for s ∈ J and i ∈ X(s) ⇒ `module_sum(R.mul, R.one, J, λs. module_sum(R.add, R.zero, X(s), F(s)))` is the sum over the selections `indexed_functions(J, z, X)` of `module_sum(R.mul, R.one, J, λs. F(s, h(s)))`: by induction on J, carrying the hypotheses on the sites, the sum at a new site distributes over the product on the earlier sites |
| `IndicatorProduct` | `COND(p, R.one, R.zero) * COND(q, R.one, R.zero) = COND(p ∧ q, R.one, R.zero)`: each indicator is one or zero as its condition holds or fails |
| `IndicatorSumAtMostOne` | `finite(K)`, P holds at most once on K ⇒ `module_sum(R.add, R.zero, K, λk. COND(P(k), R.one, R.zero)) = COND(∃k. k ∈ K ∧ P(k), R.one, R.zero)`: the one term where P holds is one, and every other term is zero |
| `SitewiseDeltaProduct` | `finite(J)`, y and z agree off J ⇒ `module_sum(R.mul, R.one, J, λs. COND(y(s) = z(s), R.one, R.zero)) = COND(y = z, R.one, R.zero)`: a product of ones, or one with a zero factor (`finite_sum.ModuleSumAbsorbing`) |
