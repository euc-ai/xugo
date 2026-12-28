# num_segment — the interval of naturals between two bounds

`m .. n` is the set of naturals between two bounds. It is defined as a
comprehension,

```
m .. n = {x | m ≤ x ∧ x ≤ n}
```

and that single line decides how the whole chapter reads. Unfolding it
once gives `Membership`,

```
x ∈ m .. n ⇔ m ≤ x ∧ x ≤ n
```

and after that nothing here unfolds anything. A claim about an interval
becomes a claim about `≤` on its bounds — which the order chapter
already proves — so the members are short and the work is in choosing
which arithmetic fact each one reduces to.

## What the chapter is for

Intervals are how the corpus makes finiteness and counting concrete.
`finite(s)` is an existence statement about a closure; `has_size(1..n, n)`
is a set you can point at.

Downstream they are index sets. A sum over a range is a fold over a
finite set, and the ranges an indexed statement writes are this
chapter's two: the interval `m .. n`, which `iterate/real/real_sum`'s
interval calculus and the polynomial chapter are written over, and the
numbers below a bound, `{x | x < n}` — the range `Σ_{i<n}` binds, the
active range of an n-vector in the `vector/` chapters, the places of a
word of width n. What those consumers cite is the finiteness of the
range and its recursion clauses, which peel one index off a fold;
membership they cite nothing for, since the definition declares that
the closers read `i ∈ m .. n` as the pair of inequalities their own
statements are written with (`MembershipRead`), and `Membership` states
that reading for a rewrite or an instance. What they cite about finite
sets at large is here too: a map of the numbers below k into
themselves that never repeats a value misses none of them
(`BelowStrictInjectiveOnto`), a set of anything at all is finite
exactly when some interval indexes it injectively (`FiniteIndex`), and a
finite set is listed by the numbers below its size (`FiniteEnumeration`,
`FiniteListing`, `FiniteListingFromPrefix`) or numbered from any offset
on (`FiniteNumberingFrom`).

## The four movements

**Membership.** The unfolding law, and its corollaries at a zero lower
bound: `MembershipFromZero`, and a map normalized on `0 .. n` read at a
coordinate straight from its bound — its own value up to `n`
(`NormalizeOnSegmentIn`) and the default past it (`NormalizeOnSegmentOut`).
Every member about `..` reads through it — see the unfolding law's own
note for where that scope stops.

**The interval's shape.** When `m .. n` is empty (exactly when `n < m`),
when it is a singleton, and how it recurses at either end — peel `suc n`
off the top, or `m` off the bottom. Then how the set relations read on
two intervals: `⊆` in terms of the bounds, `∩` as `nat_max .. nat_min`, and the
disjointness criterion that falls out of it. Then how two adjacent
intervals combine into one.

The one-sided sets `{x | x ≤ n}` and `{x | x < n}` are set-builders,
not intervals — the theorems that IDENTIFY them with `0 .. n` and
`0 .. (n-1)` are the bridge, and the recursion clauses on that side are
stated over the builder, mentioning `..` nowhere. One inclusion places a
set inside the strict side: the numbers below a bound no larger.

| Member | Statement |
|---|---|
| `BelowStrictMono` | The numbers below k lie below every m at least k. |

**Finiteness.** `finite(m .. n)`, because an interval is built by
`insert` from below. The induction runs on the intervals that start at
0, which are exactly the ones the successor clause grows with no side
condition to discharge; every other interval is a subset of one of
those, and a subset of a finite set is finite. So there is no case
analysis of the empty intervals at all. The one-sided sets then read
off the identifications above, and the movement closes by turning the
reasoning around: a set of numbers is finite exactly when some interval
holds it, proved by carrying a bound along each insertion. A bound also
leaves room outside a finite set of numbers: past it lie two numbers the
set misses.

| Member | Statement |
|---|---|
| `FiniteMissesTwo` | A finite set of numbers misses two: two distinct numbers lie outside it |

**Counting.** `card(m .. n) = (n + 1) - m`, and the `has_size` forms.
The heart of it is a single induction over the list_length of the interval
(`card(m .. (m + d)) = d + 1`), which is why the chapter's counting
member is stated that way rather than in terms of the bounds: an
interval only ever grows in one direction, so fixing the lower bound
makes the lower bound a spectator and leaves no empty interval anywhere
in the argument. The familiar two-bound form is then a corollary whose
content is entirely the crossed case, where there is nothing to count
and truncated subtraction sends the width to 0 with it.

The numbers below n are n in number (`CardBelowStrict`), the count
`HasSizeBelowStrict` states with finiteness.

The `has_size` forms cost almost nothing on top, because `has_size` is
by definition "finite, and of this count" — so each of them is this
movement's count and the previous movement's finiteness, read together.
That is why the whole movement reaches only two rules from outside the
chapter: how a count reacts when a single point is laid on a finite set,
and the fact that two finite sets of equal count admit a mutually
inverse pair.

Halving is counted here as well: of 1, …, n, the numbers whose double
exceeds n are the upper half.

| Member | Statement |
|---|---|
| `UpperHalfCount` | Of 1, …, n, those whose double exceeds n number n − ⌊n/2⌋ |

The second of those buys the member the counting is FOR: a set of
anything at all is finite exactly when some interval indexes it
injectively. Finiteness was characterised once already, in the previous
movement, by a bound; here it is characterised by an enumeration, and the
count is what says how long the enumeration has to be.
Read with the numbers below the count instead of an interval, the same
matching lists a finite set by the numbers below its size, every point
once (`FiniteEnumeration`) — the form an indexed sum over the set is
written with.

| Member | Statement |
|---|---|
| `FiniteEnumeration` | A finite set is listed by the numbers below its size, each point once |
| `FiniteListingFromPrefix` | A list of distinct points of a finite set extends to a listing of all of it by the numbers below its size, with an inverse giving each point's place. |
| `FiniteBlockListing` | Number the entries of a finite family of blocks consecutively in either order of the blocks. Each block keeps its internal order, and the listing records its offset and an inverse for every position. |
| `FiniteListing` | A finite set is listed by the numbers below its size, with an inverse giving each point's place. |
| `PositionListing` | The positions (i, j) with i below a and j below m(i) are listed by the numbers below their count, with an inverse giving each position's place. |
| `DigitRowSetCode` | Nonempty sets of at most m rows of k digits below W have a one-to-one code below W^(km). |
| `FiniteNumberingFrom` | A finite set is numbered one-to-one by the card(s) numbers from any offset on. |
| `RelabelIntoSegment` | A finite set E is numbered into the segment from n below n + card(E) so that a family of values on E with a property exists exactly when a tuple agreeing with a given one below n carries such a family on the segment. |

The pigeonhole principle read the other way round belongs here too, at
the one-sided set a counting argument over a family runs on: a map of the
numbers below k into themselves that never repeats a value misses none of
them (`BelowStrictInjectiveOnto`). It is the general fact that a self-map
of a finite set is onto exactly when it is one-to-one, read at
`{x | x < k}`. A map of the numbers below n into themselves that climbs at every step
fixes each of them (`IncreasingSelfMapIsIdentity`): the climb from 0
puts f(i) at least i, the climb down from n − 1 at most i. The
pigeonhole principle itself is read at the numbers up to a bound:

| Member | Statement |
|---|---|
| `FiniteRangeRepeats` | A map of the numbers up to N into at most N values repeats a value |

## Finiteness before counting

An interval is finite because of how it is built, and nothing about
that argument needs a cardinality. So the chapter proves finiteness
first, by induction, and puts counting on top of it. The practical gain
is that the first three movements reach no cardinality theorem at all.

## Names

Members are named for what they say, and the package prefix already
reads `num_segment.`, so no member repeats `Numseg` —
`num_segment.Membership`, not `num_segment.InNumseg`.

## Addresses and pinned coordinates

These number finitely many blocks of coordinates into one environment and pin some of them, for the chart formulas of the curve chapters; `AddressesAfterTwo` is `FiniteNumberingFrom` at offset two.

| Member | Statement |
|---|---|
| `AddressesAfterTwo` | Every finite index set has distinct addresses in a finite initial segment with zero and one reserved for other coordinates. |
| `FiniteTupleAddresses` | A finite family of finite coordinate blocks has disjoint addresses below the number of its cells. Compatible entries paste into a single everywhere carrier-valued tuple by filling unused addresses. |
| `ExtendPinnedWitness` | Representing a test by extension of a finite coordinate tuple preserves a pin and a legality condition that depend only on the original coordinates. |
| `ChartPinCoordinates` | A distinguished coordinate and an indexed family of chart functions are one finite set of pinned addresses. The same lookup works for every point evaluation. |

## König's lemma ([automorphism_konig.go](automorphism_konig.go))

A tower of finite nonempty levels, every point of a level standing above some point of the level below, has a thread through all its levels. Only a relation between consecutive levels is asked, not a map from each level to the one below; the finiteness of the levels is what the lemma needs.

| Member | Statement |
|---|---|
| `KonigLemma` | When every level S(n) is finite and nonempty and every point of level n + 1 stands in R(n) to some point of level n, one sequence picks a point of every level, each standing in R to the point it picks below. |

## Induction up a binary tree of dyadic positions ([dyadic_tree_induct.go](dyadic_tree_induct.go))

The positions below 2^d at depth d, each the parent of the positions 2j and 2j + 1 one level down, form a binary tree of height n over its leaves below 2^n; a property carried from the leaves through every pair of children to their parent holds at the root, with the orders at the leaves added up to the root.

| Member | Statement |
|---|---|
| `DyadicTreeInduct` | For `A ⊆ {i \| i ≤ 2^n}` and a property `P(h, d, j, u)` of height, depth, position and order: if every leaf `j < 2^n` has `P(0, n, j, COND(j + 1 ∈ A, 1, 0))`, and `P(h, suc(d), 2j, u) ∧ P(h, suc(d), 2j + 1, v)` with `suc(h) + d = n`, `j < 2^d`, `u + v ≤ card(A)` gives `P(suc(h), d, j, u + v)`, then `P(n, 0, 0, card(delete(A, 0)))` and `card(A) = COND(0 ∈ A, 1, 0) + card(delete(A, 0))` |

## The members of a set in increasing order ([nth_member.go](nth_member.go))

`num_set_nth(F, i)` is the member of a set F of natural numbers with exactly i members of F below it. For a finite set it lists the members in increasing order as i runs below their number, which is how a statement carries one index for each member of a finite set of numbers; at an i that numbers no member nothing is said of its value.

| Member | Statement |
|---|---|
| `NumSetNthDef` | `num_set_nth`: set(num) → num → num |
