# separable_closure — the separable closure of a field inside an algebraically closed one, the directed union of its finite Galois extensions, and its Galois group read at a finite level

`separable_closure(M, K)` is the set of members of the field M separable over
its subfield K. Over an algebraically closed M it is the separable closure of
K in the absolute sense, and the absolute Galois group needs no topology: it is
`galois_group(M, K, separable_closure(M, K))`, the automorphisms of the
separable closure over K as permutations of the whole type that move nothing
outside it.

A finite set of separable elements lies in a finite Galois extension of K
inside the separable closure: the field K generates with the roots of their
minimal polynomials, which split in M and are separable
(`galois_correspondence.SeparableRootFieldGalois`). Two separable elements lie
in one such field, so the separable closure is a subfield. An element separable
over a field between K and the separable closure is separable over K, by
induction on its degree over K: in characteristic p an inseparable element's
p-th power has smaller degree (`perfect_field.InseparablePowerDegree`), and a
separable p-th root of a member of a field lies in it
(`perfect_field.SeparablePrimeRoot`). An automorphism of a field between K and
the separable closure extends to the algebraic elements over K, which form an
algebraically closed field (`algebraic_closure.AlgebraicExtensionEmbedding`),
and the extension keeps the separable closure, onto it: so it extends to the
separable closure.

At a finite Galois level L the absolute automorphisms fixing L have exactly L
as their fixed field, and restriction to L, `permutation_restrict`, is an onto
homomorphism from the absolute Galois group to that of L
(`galois_correspondence.RestrictionHomomorphism`).

## Definitions

| Member | Status | Statement and purpose |
|---|---|---|
| `SeparableClosureDef` | definition | The members of a field that are separable over a subfield. |

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SeparableFiniteGalois` | theorem | Inside an algebraically closed field a finite set of elements separable over K lies in a finite Galois extension of K inside the separable closure. |
| `SeparableClosureSubfield` | theorem | Inside an algebraically closed field the separable closure of K is a subfield containing K. |
| `SeparableClosureIntermediate` | theorem | Inside an algebraically closed field, a field between K and its separable closure has the same separable closure as K. |
| `NthRootSeparable` | theorem | Inside an algebraically closed field, an n-th root of an element separable over K is separable over K when n·1 is not zero. |
| `SeparableClosureUnion` | theorem | Inside an algebraically closed field the separable closure of K is a subfield, every finite subset of it lies in a finite Galois extension of K, and an automorphism of an intermediate field extends to it. |
| `FiniteLevelsDirected` | theorem | Inside an algebraically closed field any two finite Galois extensions of K lie in a third. |
| `FiniteLevelFixedField` | theorem | The automorphisms of the separable closure that fix a finite Galois level L have L as their fixed field. |
| `AbsoluteGaloisRestriction` | theorem | Restriction to a finite Galois level L is an onto homomorphism from the Galois group of the separable closure to that of L, agreeing with each automorphism on L. |
| `FiniteLevelQuotient` | theorem | The automorphisms of the separable closure that fix a finite Galois level L form a normal subgroup, restriction to L identifies the quotient with the Galois group of L, and two automorphisms lie in one coset exactly when they agree on L. |

To read the exact statements and dependencies, run `xugo query family algebra/field/separable_closure`.
