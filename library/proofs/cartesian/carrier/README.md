# carrier — dimensioned tuples with the dimension as a number

A tuple of dimension `n` here is an ordinary function `num → A` whose
entries outside the active range `0..n-1` are pinned to `junk`, the
default element sets/functions mints. That convention — membership
`tuple`, not a type — is the chapter's one idea: the dimension is a
TERM, so a statement may quantify over it, compute with it, and relate
tuples of different dimensions by plain index arithmetic, none of
which the type-level `A^N` of the sibling chapters can spell.

## The definitional layer (definitions.go)

The chapter's constants are each defined through the define door
(`family.Define`) and cited in proof bodies through its definition entry
or its defining theorem (`ctx.ConstDefNormalized`):

    tuple        : num → (num → A) → bool                 membership: junk past the range
    tuple_cat    : num → (num → A) → (num → A) → num → A  concatenation at a cut
    tuple_take   : num → (num → A) → num → A              the low block / the normalizer
    tuple_drop   : num → (num → A) → num → A              the high block, shifted past the cut
    tuple_single : A → num → A                            the one-tuple
    tuple_snoc   : num → (num → A) → A → num → A          an entry appended at position n
    tuple_map    : num → (A → B) → (num → A) → num → B    the entrywise image, junk past n
    tuple_delete : num → (num → A) → num → A              the entry at position i deleted

## The members

The members are term-level twins of the statements a development with
the dimension in the type makes:

- **Extensionality** — two tuples of one dimension are
  equal exactly when their active entries agree. The junk convention
  is what makes this plain `=`: past the range neither tuple says
  anything of its own.
- **HighBlockRoundTrip** — the high block of a
  concatenation reads back. The dimension arithmetic (`i + n`,
  `(i + n) - n`) is ordinary nat arithmetic where the type-level original
  moves between `finite_sum` types.
- **ConcatInjectivity** — a concatenation determines
  its blocks. Proved THROUGH another member (both directions close
  through Extensionality, once per dimension), and written in the
  dimension-refined vocabulary — see below.

`ConcatClosed` is deliberately not a twin. It is the native term-level
closure law needed by the refined face: inhabited blocks concatenate to
an inhabited block of the sum dimension.

## Chains: prepend, tail, append, map and delete (tuple_operations.go)

A chain of length n is a tuple of dimension n, and the chapters that
build tuples of varying length share that one convention: the tuples a
group cochain is evaluated at, the paths of lifts of the Godement
resolution, the overlap tuples of a Čech complex (a tuple of degree p is
a chain of length p + 1). The entries stand below the length and junk
from the length on, so two chains are equal exactly when they have one
length and the same entries (Extensionality), and a set of chains or a
function on chains needs no other normal form. The operations are the
corpus's prepend `family_cons(x, t)` (datatype_universe's countable-family
constructor), the tail `tuple_drop(1, t)`, the prefix `tuple_take(k, t)`,
and the chapter's `tuple_single(x)`, `tuple_snoc(n, t, x)`,
`tuple_map(n, f, t)` and `tuple_delete(i, t)`, the face that deletes the
entry at i (`t ∘ coface(i)`, with simplex_category's coface map). Prepend,
tail, append and delete read no length and keep whatever a function holds
past its range, so they serve as they are a tuple padded with another
default, such as a group's identity. The map
takes the length and pads with junk, because f need not send junk to
junk; on a tuple padded with a default that f fixes, the composite
`f ∘ t` is the map.

- **PrependEntries** — a prepended tuple reads x at 0 and the old tuple
  one place back, the form `COND(j = 0, x, t(j − 1))` in which a chain
  is often written out.
- **TailOfPrepend**, **PrependHeadTail** — the tail of a prepend is the
  tuple, and a tuple is its first entry prepended to its tail.
- **SingleIsPrepend** — the one-tuple is its entry prepended to the
  empty chain.
- **PrependClosed**, **SnocClosed**, **MapClosed** — prepending and
  appending lengthen a chain by one, and the map at length n gives a
  chain of length n.
- **MapPrepend**, **MapTail**, **MapSingle**, **MapSnoc**, **MapTake**,
  **MapCompose** — the map commutes with prepending, the tail, the
  one-tuple, appending and prefixes, and mapping twice is mapping by the
  composite.
- **TakePrepend**, **TakeSnoc**, **SnocDecomposition** — a prefix of a
  prepend is the prepend of a prefix, appending at n leaves the prefixes
  of length at most n alone, and a chain of length n + 1 is its first n
  entries with its last entry appended.
- **DeleteIndexBound** — after deletion each index up to p selects an original index at most p + 1.
- **DeleteClosed** — deleting an entry at a position i ≤ n of a chain of
  length n + 1 gives a chain of length n.
- **DeleteFirstOfPrepend**, **DeleteAfterPrepend** — deleting the first
  entry of a prepend gives the tuple back, and deleting a later one
  deletes in the tuple and prepends after.
- **DeleteTwice** — the face identity: deleting at j + 1 and then at
  i ≤ j is deleting at i and then at j.
- **MapDelete**, **TakeDelete**, **TakeBeforeDelete** — the map commutes
  with deletion at i ≤ n, a deletion inside a prefix is the prefix of the
  deletion, and a prefix that ends at or before i is not touched.
- **EntrywisePrepend**, **EntrywiseDelete** — applying f to every entry
  commutes with putting an entry in front, f(x) going in front of the
  image, and with deleting an entry, at any index and for any f.
- **SingleEntry**, **TakeZero**, **TakeTake** (tuple_entries.go) — the
  one-tuple reads its entry at 0, the prefix of length 0 is the empty
  chain, and the prefix of length i of the prefix of length j ≥ i is the
  prefix of length i.

## The dimension-refined face (vectors.go)

A proof body here may opt into `dimtypes`' refinement: `Inhabit[A, DimN]`
combines a statement binder with its membership antecedent into one
`InhabitedVec[A,N]` — checked, so the phantom label is made TRUE at the
adoption site and cannot later be crossed with another vector — and a
theorem's `AtVec` cites at vectors whose dimension witnesses write themselves
(read off the checked memberships), with the evidence traveling inside
the citation as one premise group. Citing the low-tuple law at the
high dimension is a compile error; crossed evidence is unrepresentable
because it is no longer a separate value. The refinement never reaches
the kernel: an AtVec lowers to exactly the untyped cite plus the membership
premises.

The same face composes evidence rather than dropping it: `Concat`
uses `ConcatClosed` to return an inhabited `(n+m)`-vector, and
`Recast` transports that membership through an explicit resident
dimension equality. Bare `dimtypes.Vec` remains evidence-free; only
the proof-layer wrapper promises inhabitation.

## How this chapter stands to the type-level one

Indexing is 0-BASED throughout — the chapter's own convention: one-atom
guards (`i < n`), a COND-free `tuple_drop`, no index-zero case in any
second-block law, and exponent alignment with the words face and the nat
substrate. The type-level statements guard their components 1-based; the
difference is a change of index variable.
