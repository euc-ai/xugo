# finite_sum — the finite sum of a commutative monoid on a set

A sum over a finite index set is the fold of the family under an
operation from an identity, the step reading the family on the index
set only: `module_sum(op, e, s, F)`. The laws hold for a commutative
monoid on a set, `comm_monoid_on(c, op, e)`, and a family valued in `c`
on the index set, through cardinality's fold laws within a set. A
module's sum is `module_sum(M.add, M.zero, s, F)`, these laws read at
the vectors' monoid under `+` (`module.AddMonoidOn`); a ring's sum is
`module_sum(R.add, R.zero, s, F)` and its finite product
`module_sum(R.mul, R.one, s, F)`, read at `comm_ring.AddMonoidOn` and
`comm_ring.MulMonoidOn`. An abelian group's sum is
`module_sum(G.mul, G.one, s, F)`, the fold of its commutative monoid
(`abelian_group.MonoidOn`); the laws that read its inverse are stated
for an abelian group on a set, `abelian_group_on(G)`, and a module reads
them at the vectors' abelian group (`module.AddAbelianGroupOn`).

The chapter's parts: the definition with the two laws that ask nothing
of the operation, the laws of the fold of a commutative monoid on a set,
the sums over the naturals below a bound and over a segment, double
sums, and the sums in an abelian group.

## The definition

The definition, the empty sum and the congruence hold for any operation
and identity.

| member | statement |
|---|---|
| `ModuleSumDef` | `module_sum(add, zero, s, F) = set_fold(λx a. COND(x ∈ s, add(F(x), a), a), s, zero)` |
| `ModuleSumEmpty` | the empty sum is the zero: no index lies in ∅, so the step is the identity |
| `ModuleSumCongruence` | a sum reads its family on `s` only: the two steps are one function — on `s` the families agree, off `s` both return the accumulator |

## The fold of a commutative monoid on a set

The insert and delete laws, membership, reindexing along an injective
map, the termwise combination, the fold of the identity, a disjoint
union, a double fold and the fibres read only a commutative monoid on a
set. A commutative monoid on the whole type, which has the fold
mechanism's `iterated_op` beside this one, folds the same value either
way (`ModuleSumIteratedOp`).

| member | statement |
|---|---|
| `ModuleSumInsert` | `finite(s)`, `x ∉ s`, `F` in `c` on `insert(x, s)` ⇒ `module_sum(op, e, insert(x, s), F) = op(F(x), module_sum(op, e, s, F))`: the step of an index set on which `F` lies in `c` keeps `c` and left-commutes there (`LeftCommOn`), so the fold over `insert(x, s)` applies the step at `x` last, and over `s` it agrees with the step of `s` |
| `ModuleSumDelete` | `finite(s)`, `x ∈ s`, `F` in `c` on `s` ⇒ `module_sum(op, e, s, F) = op(F(x), module_sum(op, e, delete(s, x), F))`: a ring's finite product singles out one factor by it, read at `comm_ring.MulMonoidOn` |
| `ModuleSumAbsorbing` | `finite(s)`, `x ∈ s`, `F(x) = z`, `F` in `c` on `s`, `op(z, a) = z` for every `a ∈ c` ⇒ `module_sum(op, e, s, F) = z`: a finite product with a zero factor is zero |
| `ModuleSumIn` | a fold of members of `c` over a finite set lies in `c`: by induction on the index set (`FiniteInductFreshOn`), the empty fold is `e`, and a new index combines two members of `c` (`OpIn`) |
| `ModuleSumAsFold` | over a finite set, a sum of a family that lies in `c` at every index of its type, off the index set as well as on it, is the plain fold of its terms, without the index guard `module_sum` puts on each step: both steps keep `c` and left-commute there, and they agree at the indices (`FoldOfAgreeingStepsWithin`). The plain fold reads its step at every index, so the family is asked to lie in `c` everywhere: a step leaving `c` off the index set would leave the plain fold undetermined |
| `ModuleSumImage` | `g` injective on `s` ⇒ the fold over `image(g, s)` of `F` is the fold over `s` of `F ∘ g`: by induction on the index set, `g(x)` is new to the image of the rest by injectivity, so `F(g(x))` peels off both sides (`ModuleSumInsert` twice) |
| `ModuleSumFibres` | `finite(s)`, `finite(t)`, `image(f, s) ⊆ t`, `F` in `c` on `s` ⇒ `module_sum(op, e, s, F) = module_sum(op, e, t, λz. module_sum(op, e, {x \| x ∈ s ∧ f(x) = z}, F))`: a fold is the fold, over any finite set containing the image, of its folds over the fibres of `f`; by induction on `t`, a new point splits its fibre off the points sent into the rest (`ModuleSumDisjointUnion`, `ModuleSumInsert`) |
| `ModuleSumReindex` | `σ` maps the indices below n injectively into themselves, `G` in `c` below n ⇒ `module_sum(op, e, {a \| a < n}, λa. G(σ(a))) = module_sum(op, e, {a \| a < n}, G)`: an injective self-map of the indices below n is onto them, and `ModuleSumImage` reindexes |
| `ModuleSumRightTranslation` | a sum over a finite group `G` of a family `F` valued in `c` is unchanged when the index is translated on the right by `h ∈ G.carrier`: `x ↦ x * h` is one-to-one on the group, so it maps the group onto itself, and `ModuleSumImage` reindexes |
| `ModuleSumMonoidHomomorphism` | `h(e) = e₂` and `h(op(u, v)) = op₂(h(u), h(v))` on `c` ⇒ `h` of the fold is the fold of the images under `op₂` from `e₂`; a ring map's multiplicative part is such an `h` |
| `ModuleSumConstant` | `finite(s)`, `a ∈ c` ⇒ `module_sum(op, e, s, λx. a) = a ^ card(s)`: a fold of one constant is its power by the size of the index set |
| `ModuleSumIdentity` | `finite(s)`, `F = e` on `s` ⇒ `module_sum(op, e, s, F) = e`: a fold of the identity is the identity |
| `ModuleSumAdd` | `finite(s)`, `F` and `G` in `c` on `s` ⇒ `module_sum(op, e, s, λx. op(F(x), G(x))) = op(module_sum(op, e, s, F), module_sum(op, e, s, G))`: the fold of a termwise combination combines the folds |
| `ModuleSumCompare` | In a commutative monoid whose relation holds at zero and is kept by the operation, finite sums compare term by term. |
| `ModuleSumIteratedOp` | `comm_monoid(op, e)`, `finite(s)` ⇒ `module_sum(op, e, s, F) = iterated_op(op, s, F)`: by induction on the index set, both empty folds are the identity, the operation's neutral element (`comm_monoid.Neutral`), and a new index combines its term with the fold before it on both sides (`ModuleSumInsert`, `monoidal.OneTurn`) |
| `ModuleSumDisjointUnion` | `finite(s)`, `finite(t)`, `disjoint(s, t)`, `F` in `c` on `s ∪ t` ⇒ the fold over `s ∪ t` combines the folds over `s` and over `t` |
| `ModuleSumCross` | a double fold of members of `c` over finite `s` and `t` is the fold over `set_cross(s, t)` |
| `ModuleSumIndexedFunctionsInsert` | for a new index `a`, the fold over the indexed functions on `insert(a, K)` is a fold over the value at `a` of the folds over the indexed functions on `K`, the value laid at `a`: those functions are the values of `X(a)` laid at `a` over the functions over `K` (`indexed_functions.IndexedFunctionsInsert`), the lays of the pairs, which laying tells apart since `a ∉ K` (`ModuleSumImage`, then `ModuleSumCross`) |
| `ModuleSumSupport` | A fold over a finite set does not see the indices where its term is the identity |
| `ModuleSumSupportedImage` | If `g` injects finite `s` into finite `t`, and `F` takes values in `c` on `t` and equals `e` there off the image, the fold of `F` over `t` equals the fold of `F ∘ g` over `s` |
| `ModuleSumSingle` | A fold over a part of {x} is the term at x, when that term is the identity should x lie off the part |
| `ModuleSumAtOneIndex` | a fold whose terms are `e` on `s` off one index `x ∈ s` is `F(x)`: `ModuleSumSupport` shrinks it to `{x}`, where `ModuleSumSingle` reads it |
| `PowNatSum` | `x ∈ c`, `finite(s)` ⇒ `x ^ nat_sum(s, m) = module_sum(op, e, s, λi. x ^ m(i))`: the power at a sum of exponents is the fold of the powers (`PowAddOn`, `ModuleSumMonoidHomomorphism`) |
| `SupportSumAdditive` | A sum over the support of a divisor, each point reading its coefficient through a map that carries the coefficients' addition to the monoid's operation, is additive in the divisor |

## Sums over the naturals

A range below a bound and a segment `0 .. n` grow by one index at a
time, which the fold adds beside the rest.

| member | statement |
|---|---|
| `ModuleSumBelowClauses` | the sum below 0 is `e`, and with the terms below suc(k) in `c`, the sum below suc(k) is `op` of the sum below k and F(k) |
| `ModuleSumInterleaved` | under a commutative monoid, the sum below s + 2t is `op` of the sum below s and the sum over l below t of the pairs `op(F(s + 2l), F(s + 2l + 1))` |
| `ModuleSumCyclicPrimitive` | the terms below `d` in `c` summing to `e` ⇒ the prefix sums are a primitive around the cycle 0 → 1 → … → d − 1 → 0: `p(next(i)) = op(p(i), F(i))` for `i < d` |
| `ModuleSumSegmentClauses` | the sum over the segment `0 .. 0` is its one term `F(0)`, and with the terms up to `n + 1` in `c`, the sum over `0 .. n + 1` is `op` of the sum over `0 .. n` and `F(n + 1)` (`num_segment.Rec`, `ModuleSumInsert`) |
| `ModuleSumSegmentFirst` | with the terms up to `n + 1` in `c`, the sum over `0 .. n + 1` is `op` of `F(0)` and the sum of `F(i + 1)` over `0 .. n`: the segment is 0 laid into `1 .. n + 1`, which is `0 .. n` shifted by one (`num_segment.RecLeft`, `num_segment.OffsetImage`) |

## Double sums

| member | statement |
|---|---|
| `RectangularProduct` | `F` in `c` below `m · n` ⇒ the fold over the segment below `m · n` is the fold over the columns `j < n` of the folds over the rows `i < m` of `F(i · n + j)`: the linear index maps the rectangle onto the segment, inverted by the remainder and the quotient by `n` (`ModuleSumImage`), and the fold over the rectangle is the double fold (`ModuleSumCross`) |
| `ModuleSumSwap` | two sums interchange: each double sum is a sum over a product of the index sets (`ModuleSumCross` twice), and `s × t` is the image of `t × s` under the swap of pairs (`CrossSwap`), one to one there, so `ModuleSumImage` carries one sum to the other |
| `ModuleSumMapRows` | A homomorphism carries a double sum to the double sum of the images. Each row sum belongs to the source monoid, so `ModuleSumMonoidHomomorphism` applies both to the sum of the rows and to each row. |
| `ModuleSumTriangleSwap` | a sum over the triangle `i ≤ k ≤ n` grouped by `k` is the sum grouped by `i` with `k = i + j`, `j ≤ n − i`: padded by `e` off the triangle, `G` fills the square, where the two sums interchange (`ModuleSumSwap`); each padded row is its row and each padded column the column read from the diagonal (`ModuleSumSupport`, `ModuleSumImage`) |

## Sums in an abelian group

| member | statement |
|---|---|
| `ModuleSumNeg` | the sum of the inverses is the inverse of the sum: by induction on the finite index set, `G.inv(G.one) = G.one`, and `G.inv(F(x)) * G.inv(rest) = G.inv(F(x) * rest)` (`abelian_group.NegAddOn`) |
| `ModuleSumAdjacentPairsCancel` | a double sum over the rows `0 .. k + 1` and the columns `0 .. k` is `G.one` when `L(i + 1, j) = G.inv(L(j, i))` for `j ≤ i ≤ k`: by induction on k, the new last row cancelling the new last column; the combinatorial core of an alternating double sum of cofaces or faces |
| `ModuleSumAlternatingPairsCancel` | the alternating double sum, the entry at `(j, i)` negated `j + i` times, `alternating_sign(L(j, i), G.inv, j + i)`, is `G.one` when `L(i + 1, j) = L(j, i)` for `j ≤ i ≤ k`: the repetition is negated once more (`group.AlternatingSignDef`), so the entries cancel in adjacent pairs (`ModuleSumAdjacentPairsCancel`); a module reads it through `module.AlternatingSignSmul` |
