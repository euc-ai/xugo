# int_ring — ℤ's ordered-ring laws

ℤ is built from pairs of naturals (`int_construction`), and every law
here is checked at representatives: each integer is the class of a pair
(a, b) standing for a − b, the ring operations and the order act on the
pairs, and at those representatives a law stated in ℤ's ring and order
vocabulary is a fact of ℕ's arithmetic. Where products, absolute values
or signs enter and cross-sums are no longer linear, each integer is
first read as a natural or the negative of one (`int_construction.Image`)
and the law is again arithmetic in ℕ in each case. A few laws — scaling
a bound, cancelling a factor — are derived from the others by the
textbook argument instead.

This family is that chapter. Its members are the laws the corpus
cites, and the laws that complete a GROUP those sit in. A group is a
set of statements this chapter states together and a reader reads
together: a slot pair (left / right), a relation pair (≤ / <), a sign
pair, the corners of a composition square, the laws that make a
relation an order, or the values a constant takes where the chapter
otherwise only says what it does. A member that completes a group
names its group in its doc comment. Three of the four corners of
translation-invariance — `LessEqAddRight`, `LessEqAddLeft` and
`LessThanAddLeft` — would look like a claim about which combinations
survive a translation; there is no such claim, and reading past the
gap costs more than stating the fourth.

These laws are the foundation `arith:int` stands on (`serve`'s integer
bundle binds them), so none of them closes by `ByArith` at ℤ: a law the
integer arithmetic reads cannot be proved by it.

What is NATIVE to ℤ beyond its ordered ring — the division algorithm,
divisibility, the ℕ↔ℤ boundary — lives in the sibling families
(`int_div_rem`, `int_divides`, `int_embed`), and the construction itself
in `int_construction` below them.

Discreteness (`x < y ⇔ x + &1 ≤ y`) is the one order fact that is NOT
here — it found its home in `int_embed.Discrete`, beside the boundary
with ℕ it is read off. There is no `int_order`: ℤ's order laws are this
chapter's, and the handful that are not turn out to be division facts
wearing an order relation.

`IntRingDef` packs the integer operations and carrier `𝕌` into
`int_ring: ring_ops(int)`. `AddGroup` states
`abelian_group(additive_group(int_ring))` and `CommRing` states
`comm_ring(int_ring)`, the structures on the whole type; `CommRingOn`
states `comm_ring_on(int_ring)`, the same ring on its carrier `𝕌`,
where a chapter reads the laws of a ring on a set, `IntegralDomainOn`
states `integral_domain_on(int_ring)`, that ring with no zero divisors
and one not zero, and `IntegerRingCarrierUniversal` puts every integer in
that carrier. `AddGroupOn` reads `AddGroup` on the carrier,
`group_on(additive_group(int_ring))`.

ℤ as an instance of the abstract structures — the ring laws assembled,
one case per axiom, into `AddMonoid`, `MulMonoid`, `AddGroup` and
`CommRing`, which `CommRingOn` reads on the carrier, and the four fold
facts they yield: `MonoidalAdd`, `NeutralAdd`, `MonoidalMul`,
`NeutralMul`. That the embedding into ℝ is a homomorphism of additive
groups and of rings is `real_int`'s (`RealOfIntHom`,
`RealOfIntRingHom`).

Members, by what they are about — the instances:

- **`IntRingDef`** — `int_ring = mk_ring(int_add, &0, int_neg, int_mul, &1, int_sub, 𝕌)`
- **`IntegerRingCarrierUniversal`** — `∀c:int. c ∈ int_ring.carrier`
- **`AddMonoid`** — `comm_monoid(int_add, &0)`
- **`MulMonoid`** — `comm_monoid(int_mul, &1)`
- **`AddGroup`** — `abelian_group(additive_group(int_ring))`
- **`CommRing`** — `comm_ring(int_ring)`
- **`CommRingOn`** — `comm_ring_on(int_ring)`
- **`IntegralDomainOn`** — `integral_domain_on(int_ring)`
- **`MonoidalAdd`** — `monoidal_op(int_add)`
- **`NeutralAdd`** — `neutral_elem(int_add) = &0`
- **`MonoidalMul`** — `monoidal_op(int_mul)`
- **`NeutralMul`** — `neutral_elem(int_mul) = &1`

the ring:

- **`AddLeftIdentity`** — `∀x:int. &0 + x = x`
- **`MulLeftZero`** — `∀x:int. &0·x = &0`
- **`MulRightZero`** — `∀x:int. x·&0 = &0`. Stated on both sides rather
  than once plus commutativity: the sites that want it are zero-divisor
  branches whose whole argument is one line, and reaching it through the
  other one would put a commutation premise in every one of them.
- **`MulAssoc`** — `∀x y z:int. x·(y·z) = (x·y)·z`
- **`LeftDistrib`** — `∀x y z:int. x·(y + z) = x·y + x·z`
- **`MulSym`** — `∀x y:int. x·y = y·x`
- **`AddRightIdentity`** — `∀x:int. x + &0 = x`
- **`SubRightZero`** — `∀x:int. x − &0 = x`. Read against `SubLeftZero`
  (`&0 − x = −x`, its neighbour in the ring section), which is NOT an identity:
  subtraction has a right unit and no left one, and the pair says so.
- **`SubRefl`** — `∀x:int. x − x = &0`
- **`SubEqZero`** — `∀x y:int. x − y = &0 ⇔ x = y`. The difference is
  the whole of the equality: a congruence chapter and a uniqueness
  argument both end by reading a vanishing gap back as an equation.
- **`SubTriangle`** — `∀a b c:int. (a − b) + (b − c) = a − c`. Two
  consecutive differences telescope, which is how an argument that moves
  one factor at a time adds its steps up.
- **`SubAddPairwise`** — `∀a b c d:int. (a − c) + (b − d) = (a + b) − (c + d)`
- **`SubLeftDistrib`** — `∀x y z:int. x·(y − z) = x·y − x·z`
- **`SubRightDistrib`** — `∀x y z:int. (x − y)·z = x·z − y·z`
- **`EqSubRightAdd`** — `∀x y z:int. x − y = z ⇔ x = z + y`. Solving a
  difference, which is how a decomposition gets rearranged.
- **`MulRightCancel`** — `∀x y z:int. y·x = z·x ⇔ x = &0 ∨ y = z`.
  `MulLeftCancel`'s mirror: the factor cancels off the right as it does
  off the left, its own vanishing the one alternative in both.
- **`AddSym`** — `∀x y:int. x + y = y + x`
- **`AddAssoc`** — `∀x y z:int. x + (y + z) = (x + y) + z`
- **`AddLeftInverse`** — `∀x:int. -x + x = &0`
- **`AddRightInverse`** — `∀x:int. x + -x = &0`
- **`SubAddNeg`** — `∀x y:int. x − y = x + -y`. Subtraction is adding the negation.
- **`SubAddRight`** — `∀x y:int. (x − y) + y = x`
- **`SubAddLeft`** — `∀x y:int. y + (x − y) = x`
- **`SubLeftZero`** — `∀x:int. &0 − x = -x`
- **`MulLeftIdentity`** — `∀x:int. &1·x = x`
- **`MulRightIdentity`** — `∀x:int. x·&1 = x`
- **`RightDistrib`** — `∀x y z:int. (x + y)·z = x·z + y·z`
- **`MulEqZero`** — `∀x y:int. x·y = &0 ⇔ x = &0 ∨ y = &0`. ℤ has no zero divisors.
- **`MulLeftCancel`** — `∀x y z:int. x·y = x·z ⇔ x = &0 ∨ y = z`

negation, in the ring:

- **`NegZero`** — `-&0 = &0`
- **`NegNeg`** — `∀x:int. -(-x) = x`
- **`MulLeftNeg`** — `∀x y:int. (-x)·y = -(x·y)`
- **`NegAdd`** — `∀x y:int. -(x + y) = -x + -y`. Negation distributes
  over a sum, which with `NegNeg` is what lets a sign be pushed through
  an expression rather than carried alongside it.
- **`SubRightNeg`** — `∀x y:int. x − -y = x + y`
- **`NegSub`** — `∀x y:int. -(x − y) = y − x`
- **`SubLeftNeg`** — `∀x y:int. -x − y = -(x + y)`
- **`NegLeftUnique`** — `∀x y:int. x + y = &0 ⇔ x = -y`. An additive inverse is unique.
- **`NegEqZero`** — `∀x:int. -x = &0 ⇔ x = &0`. Only zero negates to zero.
- **`MulRightNeg`** — `∀x y:int. x·(-y) = -(x·y)`
- **`MulNegNeg`** — `∀x y:int. (-x)·(-y) = x·y`

the order:

- **`LessEqRefl`** — `∀x:int. x ≤ x`
- **`LessEqTrans`** — `∀x y z:int. x ≤ y ∧ y ≤ z ⇒ x ≤ z`
- **`LessEqAntisym`** — `∀x y:int. x = y ⇔ x ≤ y ∧ y ≤ x`
- **`LessEqTotal`** — `∀x y:int. x ≤ y ∨ y ≤ x`. Of any two integers one
  is at or below the other — with reflexivity, transitivity and
  antisymmetry, the last of the four laws that make ≤ a TOTAL order.
- **`LessEqOfEq`** — `∀x y:int. x = y ⇒ x ≤ y`. An equation is a weak inequality.
- **`NotLessThan`** — `∀x y:int. ¬(x < y) ⇔ y ≤ x`. The strict order IS
  the negation of the reversed weak one, which is why so many proofs
  reach for this rather than for a second order fact.
- **`LessThanTrichotomy`** — `∀x y:int. x = y ∨ x < y ∨ y < x`. Every pair is decided one of three ways.
- **`LessThanIrrefl`** — `∀x:int. ¬(x < x)`. `LessThanTrichotomy` offers
  three cases; this is what keeps the first from overlapping the other
  two, and it is what a proof by contradiction closes on once it has
  driven a quantity below its own value.
- **`LessEqSplit`** — `∀x y:int. x ≤ y ⇔ x < y ∨ x = y`. `LessThanSplit`
  read from the other side: the same content in the second of the two
  shapes an argument wants it in — that one to sharpen a bound, this one
  to case-split one already in hand.
- **`LessEqLessThanTrans`** — `∀x y z:int. x ≤ y ∧ y < z ⇒ x < z`
- **`LessThanLessEqTrans`** — `∀x y z:int. x < y ∧ y ≤ z ⇒ x < z`
- **`LessThanTrans`** — `∀x y z:int. x < y ∧ y < z ⇒ x < z`. The square's
  last corner: with the three above it, every way of composing a ≤ with a
  < has a law, so a chain never weakens a link just to knit it.
- **`LessThanAddRight`** — `∀x y z:int. x + z < y + z ⇔ x < y`.
  `LessEqAddRight`'s strict reading.
- **`LessEqAddLeftImp`** — `∀x y z:int. y ≤ z ⇒ x + y ≤ x + z`.
  `LessThanAddLeftImp`'s non-strict companion: the direction a chain uses
  when it is translating a bound it holds rather than recovering one.
- **`LessThanMulRight`** — `∀x y z:int. x < y ∧ &0 < z ⇒ x·z < y·z`.
  `LessThanMulLeft`'s mirror, stated on both sides for the reason
  `MulRightZero` is: reaching one through the other would put a
  commutation premise in every scaling step.
- **`LessEqMulRightEq`** — `∀x y z:int. &0 < z ⇒ (x·z ≤ y·z ⇔ x ≤ y)`.
  `LessThanMulRightEq`'s non-strict twin. The ⇔ is what makes it a
  cancellation law as well as a scaling one.
- **`SubPos`** — `∀x y:int. &0 < x − y ⇔ y < x`. `SubNonneg`'s strict
  twin: a difference is positive exactly when taken in the increasing
  direction.
- **`NotLessEq`** — `∀x y:int. ¬(x ≤ y) ⇔ y < x`
- **`LessThanSplit`** — `∀x y:int. x < y ⇔ x ≤ y ∧ x ≠ y`
- **`LessEqOfLessThan`** — `∀x y:int. x < y ⇒ x ≤ y`
- **`NotEqualOfLessThan`** — `∀x y:int. x < y ⇒ x ≠ y`
- **`LessEqAddRight`** — `∀x y z:int. x + z ≤ y + z ⇔ x ≤ y`
- **`LessEqAddLeft`** — `∀x y z:int. x + y ≤ x + z ⇔ y ≤ z`
- **`LessThanAddLeft`** — `∀x y z:int. x + y < x + z ⇔ y < z`
- **`LessThanAddLeftImp`** — `∀x y z:int. y < z ⇒ x + y < x + z`
- **`LessEqSelfAddRight`** — `∀x y:int. x ≤ x + y ⇔ &0 ≤ y`
- **`LessEqSelfAddLeft`** — `∀x y:int. y ≤ x + y ⇔ &0 ≤ x`
- **`LessThanSelfAddRight`** — `∀x y:int. x < x + y ⇔ &0 < y`
- **`LessEqAdd2`** — `∀w x y z:int. w ≤ x ∧ y ≤ z ⇒ w + y ≤ x + z`
- **`LessThanAdd2`** — `∀w x y z:int. w < x ∧ y < z ⇒ w + y < x + z`
- **`LessEqLessThanAdd2`** — `∀w x y z:int. w ≤ x ∧ y < z ⇒ w + y < x + z`
- **`LessThanLessEqAdd2`** — `∀w x y z:int. w < x ∧ y ≤ z ⇒ w + y < x + z`
- **`AddNonneg`** — `∀x y:int. &0 ≤ x ∧ &0 ≤ y ⇒ &0 ≤ x + y`
- **`LessEqMul`** — `∀x y:int. &0 ≤ x ∧ &0 ≤ y ⇒ &0 ≤ x·y`
- **`MulPos`** — `∀x y:int. &0 < x ∧ &0 < y ⇒ &0 < x·y`
- **`LessEqMulLeft`** — `∀x y z:int. &0 ≤ x ∧ y ≤ z ⇒ x·y ≤ x·z`
- **`LessEqMulRight`** — `∀x y z:int. x ≤ y ∧ &0 ≤ z ⇒ x·z ≤ y·z`
- **`LessThanMulLeft`** — `∀x y z:int. &0 < x ∧ y < z ⇒ x·y < x·z`
- **`LessThanMulRightEq`** — `∀x y z:int. &0 < z ⇒ (x·z < y·z ⇔ x < y)`
- **`LessEqCancelMulLeft`** — `∀x y z:int. &0 < x ∧ x·y ≤ x·z ⇒ y ≤ z`
- **`LessThanCancelMulLeft`** — `∀x y z:int. &0 < x ∧ x·y < x·z ⇒ y < z`.
  A positive factor cancels from a bound and from a strict bound.
- **`SquareNonneg`** — `∀x:int. &0 ≤ x·x`
- **`SubNonneg`** — `∀x y:int. &0 ≤ x − y ⇔ y ≤ x`
- **`LessEqSubAddLeft`** — `∀x y z:int. x ≤ y − z ⇔ x + z ≤ y`
- **`LessEqSubAddRight`** — `∀x y z:int. x − y ≤ z ⇔ x ≤ z + y`
- **`LessThanSubAddRight`** — `∀x y z:int. x − y < z ⇔ x < z + y`
- **`LessThanSubAddLeft`** — `∀x y z:int. x + z < y ⇔ x < y − z`

how negation meets the order:

- **`NegNonneg`** — `∀x:int. x ≤ &0 ⇔ &0 ≤ -x`. Negation exchanges ℤ's
  two halves.
- **`NegNonpos`** — `∀x:int. &0 ≤ x ⇔ -x ≤ &0`. `NegNonneg` read the
  other way round; the pair is what carries a bound across a sign change
  in whichever direction an argument happens to hold it.
- **`NegPositiveIffNegative`** — `∀x:int. &0 < -x ⇔ x < &0`. A negation is positive exactly when the number is negative.
- **`NegNegativeIffPositive`** — `∀x:int. -x < &0 ⇔ &0 < x`. The strict
  companion of `NegNonpos`, and `NegPositiveIffNegative`'s mirror.
- **`LessEqNeg2`** — `∀x y:int. -x ≤ -y ⇔ y ≤ x`. It reverses them.
- **`LessThanNeg2`** — `∀x y:int. -x < -y ⇔ y < x`. And it reverses the
  strict order too.
- **`LessThanNegTotal`** — `∀x:int. x = &0 ∨ &0 < x ∨ &0 < -x`.
  Trichotomy through negation: an integer is zero, positive, or positive
  after a sign change.
- **`LessEqNegTotal`** — `∀x:int. &0 ≤ x ∨ &0 ≤ -x`. Every integer has a
  nonnegative side — the same statement with the zero case absorbed into
  both alternatives.

the unit, where ℤ's order meets its numerals:

- **`ZeroLessEqOne`** — `&0 ≤ &1`
- **`ZeroLessThanOne`** — `&0 < &1`

and absolute value:

- **`AbsNonneg`** — `∀x:int. &0 ≤ |x|`
- **`AbsDominates`** — `∀x:int. x ≤ |x|`. The other unconditional lower
  bound, and the one that closes arguments by contradiction: a quantity
  forced to be strictly larger than its own size has nowhere to be.
- **`AbsMul`** — `∀x y:int. |x·y| = |x|·|y|`
- **`AbsTriangle`** — `∀x y:int. |x + y| ≤ |x| + |y|`. Subadditivity, the
  estimate every bound on a sum goes through.
- **`AbsIdempotent`** — `∀x:int. ||x|| = |x|`. A size has no sign left
  to forget.
- **`AbsPosIffNonzero`** — `∀x:int. x ≠ &0 ⇔ &0 < |x|`
- **`AbsBounds`** — `∀x k:int. |x| ≤ k ⇔ -k ≤ x ∧ x ≤ k`. The exchange
  between a size bound and a two-sided bracket, which is how an estimate
  is consumed: an argument holding `|x| ≤ k` wants the two inequalities
  apart, and one that has bracketed x wants the size back.
- **`AbsBetween`** — `∀x y d:int. |y - x| < d ⇔ x - d < y ∧ y < x + d ∧ &0 < d`.
  The same exchange on a DIFFERENCE, which is the form a proximity
  argument states it in.
- **`AbsOfOne`** — `|&1| = &1`. The unit is its own size, `AbsOfZero`'s
  companion at the other numeral the chapter states things at.
- **`AbsOfZero`** — `|&0| = &0`
- **`AbsEven`** — `∀x:int. |-x| = |x|`
- **`AbsVanishes`** — `∀x:int. |x| = &0 ⇔ x = &0`
- **`AbsFixedIffNonneg`** — `∀x:int. |x| = x ⇔ &0 ≤ x`

and, with it, the sign:

- **`SgnOfZero`** — `int_sgn(&0) = &0`
- **`SgnOdd`** — `∀x:int. int_sgn(-x) = -int_sgn(x)`. Negation reverses
  the direction.
- **`SgnMul`** — `∀x y:int. int_sgn(x·y) = int_sgn(x)·int_sgn(y)`. The
  direction of a product is the product of the directions, the sign's
  counterpart of `AbsMul`.
- **`SgnMulSelfIsAbs`** — `∀x:int. int_sgn(x)·x = |x|`. An integer
  splits as direction times magnitude, `x = int_sgn(x)·|x|`; this is
  that decomposition solved for the magnitude, so the direction cancels
  itself rather than having to be case-split away.
- **`SgnTrichotomy`** —
  `∀x:int. int_sgn(x) = -&1 ∨ int_sgn(x) = &0 ∨ int_sgn(x) = &1`.
  A direction is one of exactly three things. The four members above say
  what the sign DOES and none of them says what it IS; without this one
  `int_sgn(x)` stays an opaque factor and `SgnMulSelfIsAbs`'s split into
  direction times magnitude cannot be consumed.

The mixed transitivities, `LessEqLessThanTrans` and
`LessThanLessEqTrans`, differ only in which hypothesis is strict; the
names spell both relations out in the order the hypotheses use them.

The integer power's defining clauses are `int_num/int_pow`'s
`PowClauses`: ℤ's power operation has its own chapter.

`MulAssoc` and `LeftDistrib` are the pair that carries Bézout's
combination step — `e·(p·x) + e·(q·y) = e·(p·x + q·y)` — for both gcd
chapters, which is the whole reason they are here rather than absent.

Beside the laws stand two facts about integer values on a finite set,
read wherever an order or a degree is minimized over finitely many
terms:

| Member | Statement |
|---|---|
| `FiniteLeastValue` | An integer function on a nonempty finite set takes a least value. |
| `FiniteLeastValueWhere` | An integer function takes a least value among the points of a finite set at which a property holds, when it holds at one of them. |
