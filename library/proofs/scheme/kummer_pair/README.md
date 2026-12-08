# kummer_pair — Kummer pairs of a curve held by two charts: an invertible lattice pair with a trivialization of its n-th power, and the group of their classes

A Kummer pair of level n is an invertible lattice pair I together with a nonzero function f whose multiples are the n-th power of I. Two are equivalent when one is the other scaled, I by g and f by the n-th power of g. The classes form a group under the componentwise product, `kummer_class_group`, and raising I to the l-th power maps the classes of level l·n to those of level n.

To read the exact statements and dependencies, run `xugo query family scheme/kummer_pair`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `KummerPairDef` | definition | An invertible lattice pair I with a nonzero function f whose multiples are the n-th power of I. |
| `KummerPairGroupDef` | definition | The group of Kummer pairs of level n, multiplied and inverted componentwise, with the structure pair and the function 1 as identity. |
| `PrincipalKummerPairsDef` | definition | The principal Kummer pairs of level n: the principal pair of a unit u together with uⁿ. |
| `KummerPairMultipleDef` | definition | Two Kummer pairs are equivalent when one is the other with I scaled by g and f by the n-th power of g. |
| `KummerPairClassDef` | definition | The class of a Kummer pair. |
| `KummerClassGroupDef` | definition | The group of classes of Kummer pairs, multiplied and inverted componentwise. |
| `KummerTransitionDef` | definition | The map of classes that raises I to the l-th power and keeps f, from level l·n to level n. |
| `KummerPairImageDef` | definition | The transport of a pair with trivialization along a map of the field. |
| `KummerPresentation` | theorem | The Kummer pairs form an abelian group, and the Kummer classes are the cosets of its subgroup of principal Kummer pairs: the class group is the quotient of the one by the other. |
| `KummerClassGroup` | theorem | The classes of Kummer pairs of level n form an abelian group. |
| `KummerClassProjection` | theorem | Taking the class of a Kummer pair is a homomorphism from the group of Kummer pairs onto the group of Kummer classes, and the class of a Kummer pair is its coset of the principal Kummer pairs. |
| `InKummerPairClass` | theorem | A pair lies in the class of a pair P exactly when it is P scaled by a nonzero element g of the field: its lattice pair by g and its function by the n-th power of g. |
| `KummerClassOfMember` | theorem | A pair lies in the class of a Kummer pair P exactly when it is a Kummer pair whose class is the class of P: the class of a Kummer pair holds only Kummer pairs, and is the class of each of them. |
| `KummerClassFirstComponents` | theorem | Forgetting the function of every member of the class of a Kummer pair gives the class of its lattice pair. |
| `KummerPicSequence` | theorem | Forgetting the trivialization maps the Kummer classes of level n onto the classes of pairs whose n-th power is trivial; the kernel is the common units of the two charts modulo n-th powers. |
| `KummerPicClosedConstants` | theorem | On a curve over the line whose constants are algebraically closed, forgetting the trivialization identifies the Kummer classes of positive level n with the classes of degree zero whose n-th power is trivial. |
| `GeometricKummerPic` | theorem | On the geometric curve, for n positive, the Kummer classes of level n are isomorphic to the classes of degree zero whose n-th power is trivial: `KummerPicClosedConstants` at the geometric curve. |
| `KummerTransition` | theorem | Raising the pair to the l-th power is a homomorphism from level l·n to level n, and on classes of pairs it is the l-th power. |
| `KummerTransport` | theorem | Transport along a chart automorphism of the field, a ring automorphism keeping the two charts and their overlap, is an automorphism of the Kummer classes of each level, commuting with forgetting the function and with the transition maps. |
| `KummerFrobenius` | theorem | The Frobenius of the geometric curve acts on its Kummer classes by transport, compatibly with the projection to classes of pairs and with the transition maps. |
