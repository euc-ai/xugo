# field_automorphism — the automorphisms of a subfield fixing a smaller one, fixed fields, Dedekind and Artin

The automorphisms of a subfield `M` fixing a subfield `K ⊆ M`,
`field_automorphisms(L, K, M)` — Aut_K(M) on paper — are permutations of the
type the field `L` lives in: those that move no point outside `M`, keep the sum
and the product of members of `M`, and fix every member of `K`. Such a
permutation carries `M` onto itself, so it is an automorphism of `M`
fixing `K`, made a permutation of the type by the identity outside `M`;
and every automorphism of `M` fixing `K` arises so, once. The
automorphisms then form a subgroup of the permutations, a group on
their set under composition, `galois_group(L, K, M)` (for any `K ⊆ M`,
Galois or not), with no group of automorphisms built as a type. At `M = L.carrier` they are the automorphisms of the field `L` itself.

The members of `M` that every permutation of a set `H` fixes form the
fixed field `fixed_field(M, H)`, a subfield when `H` is made of
automorphisms of `M`. Distinct automorphisms are linearly independent
over `L` (Dedekind), so a finite extension has at most its degree many
automorphisms fixing `K`; and a finite group `H` of automorphisms of `M`
makes `M` an extension of its fixed field of degree exactly `|H|`, whose
automorphisms are exactly `H` (Artin).

The field record is explicit: under `∀L:field_on(A).` the text writes
`field_automorphisms(L, K, M)`.

## The definitions

| member | statement |
|---|---|
| `FieldAutomorphismsDef` | `field_automorphisms(L, K, M)` = the `p ∈ symmetric_group(M)` keeping `+` and `*` on `M` and fixing each member of `K` |
| `GaloisGroupDef` | `galois_group(L, K, M)` = `restrict_group(permutation_group, field_automorphisms(L, K, M))`: the automorphisms of `M` over `K` as a group of permutations under composition; it is Aut_K(M) for any K ⊆ M, whether or not M is Galois over K |
| `FixedFieldDef` | `fixed_field(M, H) = {x \| x ∈ M ∧ ∀p. p ∈ H ⇒ permutation_map(p, x) = x}` |

## The group, and fixed fields

| member | statement |
|---|---|
| `AutomorphismMapsInto` | an automorphism of `M` over `K` sends each member of `M` into `M` |
| `AutomorphismsSubgroup` | Aut_K(M) is a subgroup of the permutations inside `symmetric_group(M)` |
| `GaloisGroupCarrier` | the carrier of `galois_group(L, K, M)` is `field_automorphisms(L, K, M)` |
| `GaloisGroupOn` | `galois_group(L, K, M)` is a group on its set |
| `GaloisGroupSubgroup` | a subgroup of `galois_group(L, K, M)` is exactly a subgroup of the permutations inside `field_automorphisms(L, K, M)` |
| `GaloisGroupPower` | the powers of any permutation `s` in the monoid of `galois_group(L, K, M)` are its powers under composition, whether or not `s` is an automorphism: the Galois group composes as the permutation group does |
| `AutomorphismPowerIn` | each power of an automorphism of `M` over `K` is one |
| `AutomorphismsTowerSubgroup` | for `K ⊆ E`, `field_automorphisms(L, E, M)` is a subgroup of `galois_group(L, K, M)` |
| `EmbeddingPermutation` | an onto embedding of `M` fixing `K` is represented by an automorphism of `M` over `K`, extended by the identity off `M` |
| `FiniteSubfieldAutomorphism` | a map of a finite extension `M` of `K` that keeps sums, products and one, fixes `K` and keeps `M` is an automorphism of `M` over `K` |
| `AutomorphismFixesUnits` | an automorphism of a subfield `M` fixes `zero` and `one` |
| `AutomorphismRingHomomorphism` | an automorphism of `M` is a ring homomorphism of the restricted field |
| `AutomorphismRingIsomorphism` | The map of a subfield automorphism is a ring isomorphism of that subfield. |
| `FieldAutomorphismsAsRingAutomorphisms` | the automorphisms of a field `L` over `k` are its ring automorphisms fixing `k`, each determined by its values on `L` |
| `DirectedUnionAutomorphism` | Compatible automorphisms of a directed family of subfields induce an automorphism of their union |
| `TowerUnionAutomorphism` | Automorphisms of the fields of an increasing tower, each agreeing with the next on its field, induce an automorphism of the union of the tower |
| `AutomorphismPermutesRoots` | an automorphism fixing `K` sends a root in `M` of a polynomial over `K` to a root |
| `FiniteOrbitPolynomial` | a finite subgroup orbit in `M`, of automorphisms over any base, is the root set of a polynomial over its fixed field, separable and split over `M` |
| `ConjugatePolynomial` | a finite subset `S` of an integral domain that a set `G` of ring endomorphisms permutes is the root set of a polynomial whose coefficients lie in the domain and in the field `G` fixes, its value at `t` the product of the `t − z` over `S` |
| `FixedFieldSubfield` | the field fixed by automorphisms of `M` over any base is a subfield |
| `AutomorphismsAgreeOnGenerators` | two automorphisms of `E(S)`, over any base, that agree on `E` and on `S` are equal |
| `FixedFieldAntitone` | more automorphisms fix fewer points |
| `SubfieldFixed` | `K ⊆ fixed_field(M, Aut_K(M))` |
| `AutomorphismsAntitone` | fixing a larger set leaves fewer automorphisms |
| `FixedFieldAutomorphisms` | a set `H` of automorphisms of `M`, over any base, lies in `field_automorphisms(L, fixed_field(M, H), M)` |
| `AutomorphismSubringHomomorphism` | An automorphism of a subfield M is a ring homomorphism into L from every subring of L inside M |
| `AutomorphismsAgreeOnAdjoin` | Two automorphisms over K, of subfields holding K and S, that agree on S agree on K(S) |
| `FixedFieldOfGenerator` | A set of permutations made of powers of its member p fixes what p fixes |

Multiplying the distinct linear factors indexed by a finite orbit gives
a polynomial whose roots are that orbit (`FiniteOrbitPolynomial`).
The group permutes the factors, so every coefficient lies in its fixed
field.

## Dedekind and Artin

The two dimension arguments share the coordinate relation
(`free_module.CoordinateRelation`) and the independence criterion
(`linear_independence.IndependentImageCriterion`), and differ in the scalars
and in how the coefficients are cleared: `L` for the bound, `M` for Artin's
lemma, where the automorphisms act only on `M`. The automorphism bound evaluates the automorphisms
on a finite basis: a relation among the columns extends K-linearly from the
basis to all of `M`, where Dedekind independence clears it. Artin's lemma
evaluates members of `M` along a finite group `H`: minimality makes the
normalized relation of least support unique, applying an automorphism gives
another such relation, so its coefficients lie in the fixed field, where
independence clears them. The two inequalities meet in Artin's theorem.

| member | statement |
|---|---|
| `Dedekind` | a combination of finitely many automorphisms of `M`, over any base, with coefficients in `L` that vanishes on `M` has every coefficient zero |
| `DedekindOnBasis` | Dedekind tested on a basis: a combination of finitely many automorphisms of `L` fixing `K`, with weights in `L`, that vanishes on a finite `K`-basis of `L` has every weight zero |
| `AutomorphismsBound` | a finite extension has finitely many automorphisms fixing `K`, at most `[M : K]` |
| `AutomorphismOrderFacts` | an automorphism `s` of a finite extension has an order: `0 < permutation_order(s)`, `s^permutation_order(s)` is the identity, and `permutation_order(s) ∣ card(field_automorphisms(L, K, M))` |
| `ArtinIndependentBound` | Artin's lemma: for a finite group `H` of automorphisms of `M` over any base, a subset of `M` independent over `fixed_field(M, H)` has at most `card(H)` members |
| `ArtinFixedField` | a finite group `H` of automorphisms over any base: `[M : fixed_field(M, H)] = card(H)` |
| `ArtinAutomorphisms` | for a finite group `H` of automorphisms of `M` over any base, `field_automorphisms(L, fixed_field(M, H), M) = H` |
| `AutomorphismsOrderPositive` | Above a finite extension of K, the automorphisms fixing a set holding K have a positive count |

## The sum of the conjugates

Under a finite group of automorphisms of a subfield `M` fixing `K`,
`field_automorphisms(L, K, M)`, each automorphism is a
`K`-linear map of `M` (`AutomorphismLinear`), and the sum of the
conjugates of `b`, `Σ_g g(b)` over the group, is fixed by every
automorphism `h`: `h` carries the sum to the sum over the translates
`h ∘ g`, a one-to-one self-map of the finite group (`GaloisTraceFixed`).
The sum is not the zero map, the automorphisms being independent with
the identity among them (`GaloisTraceNonzero`, by `Dedekind`); and an
element integral over a subring `S ⊆ K` has its
conjugates roots of the same monic relation, whose finite sum is
integral (`GaloisTraceIntegral`, by
`integral_element.IntegralModuleSum`). On a Galois extension the
sum lands in `K` and is `K`-linear there:
`galois_correspondence.GaloisTraceLinear`.

| member | statement |
|---|---|
| `AutomorphismLinear` | an automorphism of `M` fixing `K` is a `K`-linear map of `M` |
| `PermutationSumTranslate` | in a commutative monoid, a finite sum over a set `H` of permutations is unchanged when each index `q` becomes `p q`, provided left translation by `p` keeps `H` inside itself |
| `GaloisTraceFixed` | under finitely many automorphisms of `M` fixing `K`, the sum of the conjugates of `b ∈ M` is fixed by each of them |
| `GaloisTraceNonzero` | the sum of finitely many automorphisms of `M` fixing `K` is not the zero map on `M` |
| `GaloisTraceIntegral` | under finitely many automorphisms of `M` fixing `K`, the sum of the conjugates of an element integral over a subring `S ⊆ K` is integral over `S` |

## Hilbert's Theorem 90

A crossed homomorphism from a finite group of automorphisms of `M` to the nonzero elements of `M` is a coboundary: it is `σ ↦ σ(b)/b` for one nonzero `b`. The proof is Dedekind's independence applied to the combination of the automorphisms with the cocycle's values as coefficients. The cyclic case reads: an element of norm one is `σ(b)/b`.


In the cyclic case the cocycle is the twisted norms of a along a generator p: `twisted_norm(L, p, a, n)` starts at one and steps by x ↦ a · p(x) (`nat_arith`'s `function_iterate`), so it is a · p(a) ⋯ pⁿ⁻¹(a), and at the order of p it is the norm of a.

| member | statement |
|---|---|
| `Hilbert90Cocycle` | for a finite set `H` of automorphisms of `M` over any base, closed under composition, a map `f` from `H` to the nonzero elements of `M` with `f(στ) = f(σ)·σ(f(τ))` is `σ ↦ σ(b)/b` for a nonzero `b` in `M` |
| `TwistedNormDef` | `twisted_norm`: field_ops(A) → permutation(A) → A → num → A, the n-th iterate of x ↦ a · p(x) at one |
| `TwistedNormZero` | the zeroth twisted norm is one |
| `TwistedNormSuc` | each twisted norm is a times the image under p of the one before |
| `TwistedNormOne` | the first twisted norm of a ∈ M along an automorphism of M is a |
| `TwistedNormIn` | the twisted norms of a ∈ M along an automorphism of M lie in M |
| `TwistedNormNonzero` | and are nonzero when a is |
| `TwistedNormCocycle` | the twisted norm at i + j is the one at i times the image under pⁱ of the one at j |
| `TwistedNormProduct` | the n-th twisted norm of a is the product of the pʲ(a), j < n; at the order of p, the norm of a |
| `Hilbert90ForGenerator` | for an automorphism p of M over any base, of order n, a nonzero a ∈ M whose twisted norm at n is one is p(b)/b for a nonzero b ∈ M |
| `TwistedNormAgrees` | two permutations agreeing on M, one an automorphism of M, have the same twisted norms of a ∈ M |
| `Hilbert90RootOfUnity` | for an automorphism p of M over any base, of order s·h, a nonzero a ∈ M fixed by pˢ whose twisted norm at s has h-th power one is p(b)/b for a nonzero b ∈ M: pˢ fixes the twisted norms of a, so the norm at s·h is the h-th power of the norm at s |
