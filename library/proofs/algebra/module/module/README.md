# module — a module over a commutative ring, on a carrier set

A module is an abelian group of vectors on which the ring's scalars act.
The ring and the module are each one value of a record type
(module_record): `R : ring_ops(A)` holds the ring's six operations and
the set of scalars, `M : module_ops(A, B)` the vector addition, zero,
negation, the scaling and the set of vectors. `module_on(R, M)` says the
vectors of `M` are a module over the commutative ring `R`:
`comm_ring_on(R)`; `M.carrier` is a group on a set
under `M.add`, which commutes there; `M.carrier` is closed under the
scaling `c • u` by a scalar of `R.carrier`; and scaling distributes over
both additions, associates with the ring's product, and fixes a vector
at `R.one`. The scalars and the vectors live in two types, and the two
additions share the symbol `+`, each read at its own operands; the
scaling carries `•`, read at a scalar and a vector.

Both carriers are parts of the records because a module's submodules
and quotients are modules on sets and a ring's localizations and
quotients are rings on sets, and every law is proved once for a module
on a set over a ring on a set (constitution §Structures, "One proof per
law"). An instance is a packed value: the n-vectors over a ring are
`mk_module(vec_add, vec_zero, vec_neg, vec_scalar_mul, {u | vec⟨n⟩(u)})`
over `restrict_ring(R, 𝕌)` (`vec_space.ModuleOn`), and a law read there
states the packed parts once the record's projections read them off.

## The structure and its axioms

The ring and the additive group are the definition's first two
conjuncts, so the laws of the ring chapter's carrier form apply at a
module through `RingOn`, the laws of the group chapter's carrier form
through `AddGroupOn`, written additively, and those of the abelian group
chapter through `AddAbelianGroupOn`, the group and its commutativity
together, and those of the commutative monoid chapter through
`AddMonoidOn`, the addition and its zero.

| member | statement |
|---|---|
| `ModuleOn` | `module_on(R, M)` ⇔ `R` a commutative ring on its carrier, `M.carrier` a group on a set under `+` that commutes, closed under `•` by scalars of `R.carrier`, and the four scaling laws for scalars of `R.carrier` and members of `M.carrier` |
| `RingOn` | `comm_ring_on(R)` |
| `AddGroupOn` | `group_on(module_additive_group(M))` |
| `AddComm` | `u ∈ M.carrier ∧ v ∈ M.carrier ⇒ u + v = v + u` |
| `AddAbelianGroupOn` | `abelian_group_on(module_additive_group(M))`: `AddGroupOn` and `AddComm` together |
| `AddMonoidOn` | `comm_monoid_on(M.carrier, M.add, M.zero)`: the abelian group's own monoid (`abelian_group.MonoidOn` read at `AddAbelianGroupOn`) |
| `SmulIn` | `c ∈ R.carrier ∧ u ∈ M.carrier ⇒ c • u ∈ M.carrier` |
| `SmulAddLeft` | `c • (u + v) = c • u + c • v` for a scalar and two vectors |
| `SmulAddRight` | `(c + d) • u = c • u + d • u` for two scalars and a vector |
| `SmulMul` | `(c * d) • u = c • (d • u)` for two scalars and a vector |
| `SmulOne` | `u ∈ M.carrier ⇒ R.one • u = u` |

## The zero laws

Each zero is the one element of the additive group that is its own
double. `R.zero • u` is `(R.zero + R.zero) • u`, which distributes to
`R.zero • u + R.zero • u`; `c • M.zero` is `c • (M.zero + M.zero)` the
same way. The group chapter's `IdempotentIsOneOn`, read at the vectors
with `+` for its operation, then names the element the vectors' zero.

| member | statement |
|---|---|
| `ZeroSmul` | `u ∈ M.carrier ⇒ R.zero • u = M.zero` |
| `SmulZero` | `c ∈ R.carrier ⇒ c • M.zero = M.zero` |
| `SmulNeg` | `c • (−u) = −(c • u)` for a scalar and a vector |
| `NegSmul` | `(−c) • u = −(c • u)` for a scalar and a vector: `(−c) • u + c • u = (−c + c) • u = R.zero • u = M.zero` (`SmulAddRight`, `ZeroSmul`), so `(−c) • u` is the inverse of `c • u` (`InvUniqueOn` at `AddGroupOn`) |
| `NegOneSmul` | `u ∈ M.carrier ⇒ (−R.one) • u = −u`: `NegSmul` at `R.one`, and `SmulOne` |
| `AlternatingSignSmul` | `x ∈ M.carrier ⇒ alternating_sign(j) * alternating_sign(i) • x = alternating_sign(x, M.neg, j + i)`: the product of the signs at `j` and `i` scales `x` to `x` negated `j + i` times. By induction the sign at `n` scales `x` to `x` negated `n` times (`SmulOne`, `NegSmul`), and the two signs multiply to the sign at `j + i` (`comm_ring.AlternatingSignAdd`). An alternating double sum of cofaces or faces reads `finite_sum.ModuleSumAlternatingPairsCancel` through it |
| `RegularModuleOn` | `comm_ring_on(R) ⇒ module_on(R, regular_module(R))`, a commutative ring a module over itself: each module axiom is a ring axiom — the additive group and its commutativity, `MulIn`, the two distributive laws, and the associativity and left identity of the multiplicative monoid |
| `RegularModuleOverSubring` | a commutative ring is a module over each of its subrings |
| `ModuleRestrictScalars` | `S` a subring of `R.carrier` ⇒ `module_on(restrict_ring(R, S), M)`: a module over R is one over each subring, its scalars restricted |

## Finite sums

A module's sum over a finite index set is `module_sum(M.add, M.zero, s, F)`,
the finite sum of a commutative monoid on a set (`finite_sum`) read at the
vectors' monoid under `+` (`AddMonoidOn`): a law of that chapter is cited
there, read at `AddMonoidOn`, and a law of an abelian group's sum at the
vectors' abelian group (`AddAbelianGroupOn`). The laws below are stated
for a module: a sum of vectors is a vector, and the scaling passing
through a sum.

## A module's sums

| member | statement |
|---|---|
| `ModuleSumAlternatingFirst` | an alternating sum over `0 .. k + 1` is its first term minus the alternating sum of the shifted terms over `0 .. k`: the first sign is one and each later sign negates the one before (`alternating_sums.go`, by `ModuleSumSegmentFirst` and `ModuleSumNeg`) |
| `ModuleSumIn` | a sum of vectors is a vector: `ModuleSumIn` read at `AddMonoidOn` |
| `ModuleSumConstant` | `finite(s)`, `v ∈ M.carrier` ⇒ `module_sum(M.add, M.zero, s, λi. v) = monoid_pow(R.add, R.zero, R.one, card(s)) • v`: `v` is `R.one • v`, the sum of these scales `v` by the sum of the ones (`ModuleSumSmulRight`), and that sum is `ModuleSumConstant` read at the scalars' additive monoid |
| `ModuleSumSmul` | a scalar passes through a sum: by induction on the finite index set, `c • M.zero = M.zero`, and `c • (F(x) + rest) = c • F(x) + c • rest`, the claim carried to the indices before `x` scaling the rest |
| `ModuleSumSmulRight` | a sum of scalars scales to a sum: by induction on the finite index set, the ring's sum read as the fold of the scalars' additive monoid (`comm_ring.AddMonoidOn` at `RingOn`), each scalar distributed through `SmulAddRight` |
| `AlternatingPairSumZero` | the alternating sum of two values v(0) and v(1) is `N.zero` exactly when they are equal |
| `AlternatingSumFirstTerm` | with the terms up to `n + 1` in M and `G(j) = F(j + 1)` for `j ≤ n`, a vanishing alternating sum of `F` over `0 .. n + 1` gives `F(0)` as the alternating sum of `G` over `0 .. n`: the sum is `F(0)` plus the shifted sum (`ModuleSumSegmentFirst`), and one index up the sign flips (`ModuleSumNeg`) |
| `ModuleOnFromCommonImages` | A module_ops any three of whose elements are images of vectors of one module of a family, under maps keeping the operations, is a module. |
