# real_function_limits — limits of real functions: at a point, within a set, and at ±∞

A function `f : ℝ → ℝ` tends to `l` at `c`, written `f ⟶ l (at c)`,
when its values near `c` end up within any positive distance of `l`:
for every `ε > 0` there is a `δ > 0` such that every `x` with
`0 < |x − c| < δ` has `|f(x) − l| < ε`. The point `c` itself is
excluded — a limit is about the values NEAR a point, and `f(c)` plays
no part. This is the ε-δ chapter, the function-side twin of
`real_sequences`' ε-N: there the terms past an index lie within the
distance, here the values on a punctured ball around the point do, and
the proofs are the management of an `ε` and of the `δ` that answers it.

## How the chapter is organized

**The relation is the object.** `real_limit_at(f, c, l)` is a three-place
relation and every statement names the limit it is about — `f ⟶ l (at c)
∧ g ⟶ m (at c) ⇒ (λx. f(x) + g(x)) ⟶ l + m (at c)` — so no theorem
carries an existence side condition. "The same limit" is an equation
between the limit PREDICATES: `real_limit_at(f, c)`, the constant applied to
the function and the point, is the predicate "is a limit of f at c",
and `real_limit_at(f, c) = real_limit_at(g, c)` says the two functions have the
same limits — with uniqueness, the same limit or none — with no case on
whether a limit exists.

**No value operator is minted.** A `lim_at(f, c)` would be a chosen
value, meaningful only when a limit exists, and every theorem about it
would carry that existence as a hypothesis. Where one is wanted it is a
second definition beside this one — `lim_at(f, c)` the chosen `l` with
`f ⟶ l (at c)` — with two bridges, `f ⟶ l (at c) ⇒ lim_at(f, c) = l` by
uniqueness and `(∃l. f ⟶ l (at c)) ⇒ f ⟶ lim_at(f, c) (at c)` by
choice, the pairing the extrema chapter already has in `real_sup` and
`real_has_sup`. Nothing here moves when that is added.

**Local hypotheses are stated on a given radius.** "`f ≤ g` near `c`"
is written with the radius as an outer binder — `&0 < d ∧ (∀x. &0 <
|x − c| ∧ |x − c| < d ⇒ f(x) ≤ g(x)) ⇒ …` — never as `∃d`: the two say
the same thing, since `∀d. (P d ⇒ Q)` is `(∃d. P d) ⇒ Q`, and the
outer binder hands the proof its radius without an existential to open.

**Filters are not the route.** The chapter fixes `(at c)` as the
punctured neighbourhood of `c` directly. A limit along a filter — one
definition covering sequences, functions at a point and limits at
infinity — would have this chapter's relation as its instance at the
punctured neighbourhoods of `c`, and every statement here would read
the same.

**Within a set, and at infinity.** The chapter also states a limit
within a set, `f ⟶ l (at c within s)` — the values at the points of
`s` on some punctured ball around `c` end up within any positive
distance of `l` — and the limits at `+∞` and `−∞`, `f ⟶ l (at +∞)` and
`f ⟶ l (at −∞)`, where the values past, or below, some bound `M` do. A
one-sided limit is the limit within a half-line: the limit from the
right at `c` is `f ⟶ l (at c within {x | c < x})`. A limit within `s` is one number only where `c` is a limit point of `s` — where some punctured ball around `c` holds no point of `s`, every `l` is a limit — and a half-line always has `c` as one. Each is its own
relation, stated ε-δ (ε-M for the infinities) directly, for the reason
`(at c)` is: a limit along a filter would have each as its instance,
and every statement about it would read the same.

## The movements

**1. Two limits on one ball.** An argument that plays two limits
against each other needs the ball the two share — for every `ε`, one
punctured ball on which both functions are within `ε` of their limits
— and, to reach a contradiction or a comparison, a POINT of it:
`c + d/2`, halfway out along a radius `d`. Each is a lemma of its own;
the algebra and the order movements stand on them.

**2. The elementary limits.** The two limits that need no other limit:
a constant function tends to its value, any radius answering any `ε`,
and the identity tends to the point, `ε` itself being the radius.

**3. The algebra of limits.** The negative: where `f ⟶ l (at c)`,
`(λx. −f(x)) ⟶ −l (at c)`, and the same radius answers the same `ε`,
since `|−f(x) − (−l)| = |f(x) − l|`. Two limits at one point share one
ball: for every `ε` the definition hands each its own punctured ball,
and the ball of the smaller radius serves both — on it both functions
are within `ε` of their limits. The sum: where `f ⟶ l (at c)` and
`g ⟶ m (at c)`, `(λx. f(x) + g(x)) ⟶ l + m (at c)`: on the ball the two
limits share at `ε/2` each function is within `ε/2` of its limit, and
the triangle inequality puts `f(x) + g(x)` within `ε/2 + ε/2 = ε` of
`l + m`. The difference is the sum of `f` and `−g`, whose limit
`l + (−m)` is `l − m`, so it needs no `ε` of its own. The product:
where `f ⟶ l (at c)` and `g ⟶ m (at c)`, `(λx. f(x) · g(x)) ⟶ l · m (at c)`.
For any sequence approaching `c` while avoiding it, the two composed
sequences tend to `l` and `m`. Their product tends to `l · m` by
`real_sequences.LimitMul`, and the sequential characterization gives
the function limit. A scalar multiple is the product with a
constant function:
`k · f` is `(λx. k) · f` and the constant tends to `k`, so it needs no
`ε` of its own. The reciprocal: where `f ⟶ l (at c)` and
`l ≠ 0`, `(λx. real_inv(f(x))) ⟶ real_inv(l) (at c)`. On one punctured
ball `f` stays within `|l|/2` of `l`, so `|f(x)|` exceeds `|l|/2`; on a
second, `f` is within $\eta = \frac{\varepsilon \cdot \lvert l \rvert \cdot \lvert l \rvert}{2}$ of `l`; on the smaller of the two,
$\lvert 1/f(x) - 1/l \rvert = \frac{\lvert f(x) - l \rvert}{\lvert f(x) \rvert \cdot \lvert l \rvert} < \frac{\eta}{(\lvert l \rvert / 2) \cdot \lvert l \rvert} = \varepsilon$.

**4. Order, uniqueness and locality.** Limits respect `≤` on a
punctured ball: where `f ≤ g` at every point of the punctured ball of
radius `d` around `c`, and `f ⟶ l (at c)`, `g ⟶ m (at c)`, then
`l ≤ m`. Were `m < l`, half the gap is an `ε`, and at a point of a
ball where both limits are within `ε` and `f ≤ g` the values would
cross — `f` above `l − ε` and `g` below `m + ε`, the same number. The
ball is the one the two limits share, cut down to the smaller of its
radius and `d`, and the point is the one halfway out along that
smaller radius. Uniqueness is its corollary: a function lies below
itself on every ball, so each of two limits of `f` at `c` is at most
the other — a limit is one number. At `+∞` a limit is one number too
(`LimitAtPosInfinityUnique`): each of two limits answers half their
distance with a bound, and past both bounds the value would lie within
half the distance of each. The order passes to limits at `+∞` as well
(`LimitAtPosInfinityLessEq`, order.go): where `f ≤ g`
on a half-line `(a, ∞)`, a limit of `f` above a limit of `g` would put
`g` below `f` at a point past `a`. And a constant, a sum and a constant
multiple have at `+∞` the limits they have at a point
(`LimitAtPosInfinityConst`, `LimitAtPosInfinityAdd`,
`LimitAtPosInfinityScale`, algebra.go), the bound `M`
standing where the radius `δ` does. The squeeze pins a value between two: where
`f ≤ g ≤ h` at every point of the punctured ball of radius `d`, and `f`
and `h` both tend to `l`, so does `g`. On the ball the two outer limits
share at `ε`, cut down to the smaller of its radius and `d`, both `f`
and `h` are within `ε` of
`l`, and `g` is pinned between them — `l − ε < f(x) ≤ g(x) ≤ h(x) < l + ε`
— so the same ball answers `ε` for `g`. Locality is the squeeze's
corollary: two functions that agree on a punctured ball around `c` have
the same limits there, `real_limit_at(f, c) = real_limit_at(g, c)`. A function
that agrees with `f` near `c` is pinned between `f` and `f`, so by the
squeeze at `(f, g, f)` every limit of `f` is a limit of `g`; the same
lemma read from `g` to `f` gives the converse, and function
extensionality equates the two predicates. Sign preservation runs the
order the other way, from the limit to the values: a function with a
positive limit at `c` is positive on some punctured ball around `c` —
the limit read at `ε = l` keeps `f(x)` within `l` of `l`, so above 0
(`real_derivative` reads it off the difference quotient).

**5. The sequential characterization.** A function limit read along
sequences — the bare `a ⟶ c` here is real_sequences' limit of a
sequence, and `f ∘ a` the sequence of values `f(a(n))`: where
`f ⟶ l (at c)`, every sequence `a` that tends to `c` without touching
it — `a(n) ≠ c` for every `n` — is carried by `f` to a sequence tending
to `l`, `f ∘ a ⟶ l`. The `δ` the function limit hands
over for `ε` is the `ε` the sequence limit is asked for: past the index
it answers with, every term is within `δ` of `c` and is not `c`, so it
lies in the punctured ball, where `f` is within `ε` of `l`. The converse
holds too: a function that carries every such sequence to a sequence
tending to `l` tends to `l` at `c`. It is proved by contradiction — an `ε`
the function limit fails at hands over, for every `n`, a point within
`1/(n + 1)` of `c`, not `c` itself, where `f` is at least `ε` from `l`;
those points form a sequence tending to `c` without touching it —
real_sequences' `WithinReciprocalConverges`, where the Archimedean
property makes `1/(n + 1)` shrink below every `ε` — which `f` carries
nowhere near `l`.

The same characterization holds within a set, along the sequences of its
points: where `f ⟶ l (at c within s)`, every sequence of points of `s`
that tends to `c` without touching it is carried to a sequence tending to
`l`, and conversely. The two arguments are the ones above with the
membership carried along: past the index a term lies in `s` by
hypothesis, and the points the failing `ε` hands over are taken in `s`.

The limits at `+∞` and `−∞` are read along sequences the same way, in
both directions. The sequences that tend to `+∞` — `∀B. ∃N. ∀n. N ≤ n ⇒
B ≤ a(n)` — or to `−∞` — `∀B. ∃N. ∀n. N ≤ n ⇒ a(n) ≤ B` — take the place
of those that tend to `c` without touching it: `f ⟶ l (at +∞)` exactly
when `f ∘ a ⟶ l` for every `a` tending to `+∞`, and likewise at `−∞`.
One way, the bound `M` the function limit hands over for `ε` is passed
by every term of `a` past the index the sequence answers `M + 1` with.
The other way is by contradiction: an `ε` the limit fails at hands over,
past each natural `n`, a point where `f` is at least `ε` from `l`; those
points pass every bound, by the Archimedean property, and `f` carries
them nowhere near `l`. Each `−∞` statement is its `+∞` twin with the
order reversed.

**6. Limits at 0 from the right, written out.** Three members state the
limit from the right at 0 over the half-open radii `(0, δ]` in ε-δ form
(right_limits.go), the form a tangent cone's dilations read it in. A
nonnegative function increasing on `(0, R]` has the infimum of its values
for its limit there (`MonotoneRightLimit`): the infimum bounds every value
from below, and a value `g(δ)` below `l + e` keeps every `g(h)` with `h ≤ δ`
between `l` and `l + e`. Such a limit is one number (`RightLimitUnique`):
two limits `a ≠ b` would both lie within `|a − b|/2` of one value. And the
slope `q(h)/h` of a function vanishing at 0 dilates with its argument
(`RightDerivativeDilation`): where it tends to `l`, `q(k·h)/h` tends to
`k·l` for every `k ≥ 0`, the radius for `e/k` shrinking by the factor `k`.

**7. A function that does not increase, at +∞.** Two members read a
function that does not increase on a half-line `(a, ∞)`
(monotone_infinity.go). Bounded below there, it has a limit at `+∞`
(`DecreasingLimitAtPosInfinity`): the infimum `l` of its values, since a
value `f(M)` below `l + ε` keeps every `f(x)` with `x > M` between `l` and
`l + ε`. And whatever its limit, the limit lies below every value it takes
on the half-line (`DecreasingAboveLimitAtPosInfinity`): were `f(r)` below
the limit, the values past `r` would stay at or below `f(r)` and never come
within `l − f(r)` of `l`.

## Members

| entry | statement |
|---|---|
| `RealLimitAtDef` | `f ⟶ l (at c) ⇔ ∀ε. &0 < ε ⇒ ∃δ. &0 < δ ∧ ∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < δ ⇒ real_abs(f(x) − l) < ε` |
| `RealLimitWithinDef` | `f ⟶ l (at c within s) ⇔ ∀ε. &0 < ε ⇒ ∃δ. &0 < δ ∧ ∀x. x ∈ s ∧ &0 < real_abs(x − c) ∧ real_abs(x − c) < δ ⇒ real_abs(f(x) − l) < ε` |
| `RealLimitAtPosInfinityDef` | `f ⟶ l (at +∞) ⇔ ∀ε. &0 < ε ⇒ ∃M. ∀x. M < x ⇒ real_abs(f(x) − l) < ε` |
| `RealLimitAtNegInfinityDef` | `f ⟶ l (at −∞) ⇔ ∀ε. &0 < ε ⇒ ∃M. ∀x. x < M ⇒ real_abs(f(x) − l) < ε` |
| `PuncturedBallPoint` | `&0 < d ⇒ &0 < real_abs((c + d / &2) − c) ∧ real_abs((c + d / &2) − c) < d` |
| `LimitAtCommonRadius` | `f ⟶ l (at c) ∧ g ⟶ m (at c) ⇒ ∀ε. &0 < ε ⇒ ∃δ. &0 < δ ∧ ∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < δ ⇒ real_abs(f(x) − l) < ε ∧ real_abs(g(x) − m) < ε` |
| `LimitAtConst` | `(λx:real. k) ⟶ k (at c)` |
| `LimitAtId` | `(λx:real. x) ⟶ c (at c)` |
| `LimitAtNeg` | `f ⟶ l (at c) ⇒ (λx:real. −f(x)) ⟶ −l (at c)` |
| `LimitAtAdd` | `f ⟶ l (at c) ∧ g ⟶ m (at c) ⇒ (λx:real. f(x) + g(x)) ⟶ l + m (at c)` |
| `LimitAtSub` | `f ⟶ l (at c) ∧ g ⟶ m (at c) ⇒ (λx:real. f(x) − g(x)) ⟶ l − m (at c)` |
| `LimitAtMul` | `f ⟶ l (at c) ∧ g ⟶ m (at c) ⇒ (λx:real. f(x) · g(x)) ⟶ l · m (at c)` |
| `LimitAtScale` | `f ⟶ l (at c) ⇒ (λx:real. k · f(x)) ⟶ k · l (at c)` |
| `LimitAtInv` | `f ⟶ l (at c) ∧ l ≠ &0 ⇒ (λx:real. real_inv(f(x))) ⟶ real_inv(l) (at c)` |
| `LimitAtLessEq` | `&0 < d ∧ (∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < d ⇒ f(x) ≤ g(x)) ∧ f ⟶ l (at c) ∧ g ⟶ m (at c) ⇒ l ≤ m` |
| `LimitAtUnique` | `f ⟶ l (at c) ∧ f ⟶ m (at c) ⇒ l = m` |
| `LimitAtPosInfinityUnique` | `f ⟶ l (at +∞) ∧ f ⟶ m (at +∞) ⇒ l = m`: a function has at most one limit at `+∞` |
| `LimitAtPosInfinityLessEq` | `(∀x. a < x ⇒ f(x) ≤ g(x)) ∧ f ⟶ l (at +∞) ∧ g ⟶ m (at +∞) ⇒ l ≤ m`: limits at `+∞` keep the order two functions have on a half-line |
| `LimitAtPosInfinityConst` | `(λx:real. k) ⟶ k (at +∞)`: a constant function tends to its value at `+∞` |
| `LimitAtPosInfinityAdd` | `f ⟶ l (at +∞) ∧ g ⟶ m (at +∞) ⇒ (λx:real. f(x) + g(x)) ⟶ l + m (at +∞)`: the sum of two functions with limits at `+∞` tends to the sum of the limits |
| `LimitAtPosInfinityScale` | `f ⟶ l (at +∞) ⇒ (λx:real. k · f(x)) ⟶ k · l (at +∞)`: a constant multiple of a function with a limit at `+∞` tends to that multiple of the limit |
| `LimitAtSqueeze` | `&0 < d ∧ (∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < d ⇒ f(x) ≤ g(x) ∧ g(x) ≤ h(x)) ∧ f ⟶ l (at c) ∧ h ⟶ l (at c) ⇒ g ⟶ l (at c)` |
| `LimitAtLocal` | `&0 < d ∧ (∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < d ⇒ f(x) = g(x)) ⇒ real_limit_at(f, c) = real_limit_at(g, c)` |
| `LimitAtPositive` | `f ⟶ l (at c) ∧ &0 < l ⇒ ∃d. &0 < d ∧ ∀x. &0 < real_abs(x − c) ∧ real_abs(x − c) < d ⇒ &0 < f(x)` |
| `LimitAtImpSequential` | `f ⟶ l (at c) ∧ (∀n. a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l` |
| `SequentialImpLimitAt` | `(∀a. (∀n. a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l) ⇒ f ⟶ l (at c)` |
| `LimitWithinImpSequential` | `f ⟶ l (at c within s) ∧ (∀n. a(n) ∈ s ∧ a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l` |
| `SequentialImpLimitWithin` | `(∀a. (∀n. a(n) ∈ s ∧ a(n) ≠ c) ∧ a ⟶ c ⇒ f ∘ a ⟶ l) ⇒ f ⟶ l (at c within s)` |
| `LimitAtPosInfinityImpSequential` | `f ⟶ l (at +∞) ∧ (∀B. ∃N. ∀n. N ≤ n ⇒ B ≤ a(n)) ⇒ f ∘ a ⟶ l` |
| `SequentialImpLimitAtPosInfinity` | `(∀a. (∀B. ∃N. ∀n. N ≤ n ⇒ B ≤ a(n)) ⇒ f ∘ a ⟶ l) ⇒ f ⟶ l (at +∞)` |
| `LimitAtNegInfinityImpSequential` | `f ⟶ l (at -∞) ∧ (∀B. ∃N. ∀n. N ≤ n ⇒ a(n) ≤ B) ⇒ f ∘ a ⟶ l` |
| `SequentialImpLimitAtNegInfinity` | `(∀a. (∀B. ∃N. ∀n. N ≤ n ⇒ a(n) ≤ B) ⇒ f ∘ a ⟶ l) ⇒ f ⟶ l (at -∞)` |
| `MonotoneRightLimit` | `&0 < R ∧ (∀a b. &0 < a ∧ a ≤ b ∧ b ≤ R ⇒ g(a) ≤ g(b)) ∧ (∀h. &0 < h ∧ h ≤ R ⇒ &0 ≤ g(h)) ⇒ ∃l. (∀h. &0 < h ∧ h ≤ R ⇒ l ≤ g(h)) ∧ ∀e. &0 < e ⇒ ∃δ. &0 < δ ∧ δ ≤ R ∧ ∀h. &0 < h ∧ h ≤ δ ⇒ real_abs(g(h) − l) < e` |
| `RightLimitUnique` | `(∀e. &0 < e ⇒ ∃δ. &0 < δ ∧ ∀h. &0 < h ∧ h ≤ δ ⇒ real_abs(f(h) − a) < e) ∧ (∀e. &0 < e ⇒ ∃δ. &0 < δ ∧ ∀h. &0 < h ∧ h ≤ δ ⇒ real_abs(f(h) − b) < e) ⇒ a = b` |
| `RightDerivativeDilation` | `&0 ≤ k ∧ q(&0) = &0 ∧ (∀ε. &0 < ε ⇒ ∃δ. &0 < δ ∧ ∀h. &0 < h ∧ h ≤ δ ⇒ real_abs(q(h) / h − l) < ε) ∧ &0 < e ⇒ ∃δ. &0 < δ ∧ ∀h. &0 < h ∧ h ≤ δ ⇒ real_abs(q(k · h) / h − k · l) < e` |
| `DecreasingLimitAtPosInfinity` | `(∀x y. a < x ∧ x ≤ y ⇒ f(y) ≤ f(x)) ∧ (∀x. a < x ⇒ b ≤ f(x)) ⇒ ∃l. f ⟶ l (at +∞)`: a function that does not increase on a half-line and is bounded below there has a limit at `+∞`, the infimum of its values |
| `DecreasingAboveLimitAtPosInfinity` | `(∀x y. a < x ∧ x ≤ y ⇒ f(y) ≤ f(x)) ∧ f ⟶ l (at +∞) ∧ a < r ⇒ l ≤ f(r)`: a function that does not increase on a half-line stays above its limit at `+∞` |

## Mechanics

- **Statements** are text: the limit relation written as its notation
  `f ⟶ l (at c)`, the sequence limit `a ⟶ l` of real_sequences and
  composition `∘` beside it, every name resolved through its mint; a
  pointwise-built function is a parenthesized λ, `(λx:real. f(x) + g(x))`.
- **Cites** are typed references to entry vars, all of them.
- **Two engine facts shape every ε-δ body** — the order of a proof's
  first steps and the restatement of an obtained radius's `∀` half;
  `definitions.go`'s header states them.
- **The CNF cache** is one shared `real_function_limits.cnf.pb` for the
  family; the family manifest carries the record and GC recipes.
