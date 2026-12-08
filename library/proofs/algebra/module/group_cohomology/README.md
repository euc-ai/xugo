# group_cohomology — the cohomology of a group with values in a module it acts on, by inhomogeneous cochains: the long exact sequence, coinduced modules, restriction and corestriction

A module of a group is a module over a commutative ring with the group acting on it by module automorphisms (`group_module`, of [group_module](../group_module/README.md)); an abelian group with an action is the case of the integers, the group written multiplicatively and read as a module through tate_module's `group_integer_module`. Its cohomology is that of the complex of inhomogeneous cochains, `group_cochain_complex`: an n-cochain is a function of n group members with values in the module, and the coboundary is the usual alternating sum whose first term lets the first member act. All degrees stand in one host type, the functions on sequences of group members, an n-tuple being a sequence padded with the identity; so the complex is a `complex_ops` record and everything [cochain_complex](../cochain_complex/README.md) proves of a cochain complex applies to it as stated. `group_cohomology` is its cohomology module, and the cohomology vanishes in a degree when the cocycles of that degree are the coboundaries.

The complex is a cochain complex, its 0-cocycles are the invariants, a short exact sequence of modules of the group gives a short exact sequence of cochain complexes and so the long exact sequence of cohomology_long_exact, and the coinduced module, all functions from the group to a module under right translation, has no cohomology above degree zero. Cochains restrict to a subgroup and inflate from a quotient, both by `group_cochain_pullback`. A class whose restriction to a subgroup of finite index vanishes is annihilated by the index, so the order of a finite group annihilates its cohomology in positive degrees. In degree zero this is the norm over a left transversal of the subgroup, which carries a point fixed by the subgroup to one fixed by the group and multiplies an invariant image by the index; the bound then passes up one degree at a time along a split embedding into a module with no cohomology for the group or the subgroup, by cohomology_long_exact's dimension shifting.

Inflation from a quotient in sequence with restriction is [inflation_restriction](../inflation_restriction/README.md)'s; cyclic groups, Sylow subgroups and Tate's criterion are [finite_group_cohomology](../finite_group_cohomology/README.md)'s.

To read the exact statements and dependencies, run `xugo query family algebra/module/group_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GroupTuplesDef` | definition | The n-tuples of members of a group, as sequences padded with the identity. |
| `groupTupleFaceDef` | definition | The i-th face of an (n+1)-tuple: two neighbours multiplied, or the last entry dropped. |
| `GroupCoboundaryDef` | definition | The coboundary of an inhomogeneous n-cochain, read at one (n+1)-tuple. |
| `GroupCochainComplexDef` | definition | The complex of inhomogeneous cochains of a group with values in a module it acts on. |
| `GroupCohomologyDef` | definition | The cohomology of a group with values in a module, as a module. |
| `GroupCochainPullbackDef` | definition | A cochain of one group read on the tuples of another through a map of groups: restriction and inflation. |
| `GroupCochainComplex` | theorem | The inhomogeneous cochains of a module of a group form a cochain complex: the coboundary is the alternating sum of the cofaces, which are linear and satisfy the cosimplicial identities (cochain_complex's `AlternatingCofaceComplex`). |
| `cochainDegreeModule` | internal | The degree-n module of the cochain complex is the function module on the n-tuples. |
| `groupTupleHeadTail` | internal | The first entry of an (n+1)-tuple lies in the group, and the rest is an n-tuple. |
| `GroupTuplePrepend` | theorem | A member of the group prepended to an n-tuple (cartesian/carrier's `family_cons`) is an (n+1)-tuple. |
| `groupTupleFaceIn` | internal | Each face of an (n+1)-tuple is an n-tuple. |
| `multiplicationFacesCommute` | internal | Two faces of a tuple commute as faces do: face i after face j is face j − 1 after face i, for i < j. |
| `laterFaceHeadTail` | internal | The face at i + 1 keeps the first entry, and its tail is the face of the tail at i. |
| `initialFaceHeadTail` | internal | The face at 0 begins with the product of the first two entries, and its tail skips both. |
| `GroupTupleProductDef` | definition | The product of the first j entries of a sequence of group members, in order: the partial products of a tuple. |
| `GroupTupleProductsIn` | theorem | The partial products of an n-tuple, up to the n-th, lie in the group. |
| `GroupTupleSuccessiveQuotients` | theorem | A sequence of group members starting at the identity is the sequence of partial products of the n-tuple of its successive left quotients. |
| `GroupTuplesDeterminedByProducts` | theorem | Two n-tuples with the same partial products up to the n-th are equal. |
| `GroupTupleProductRestrict` | theorem | A partial product does not change when the carrier of the group is restricted. |
| `groupTupleProductNext` | internal | The partial product of j + 1 entries is that of j entries times the next one. |
| `GroupTupleTailProducts` | theorem | The partial products of an (n + 1)-tuple past the first are its head times the partial products of its tail. |
| `GroupTupleFaceProducts` | theorem | The partial products of the i-th face of an (n + 1)-tuple are those of the tuple with the (i + 1)-th left out. |
| `GroupTuplesZero` | theorem | The only tuple of length zero is the constant identity sequence. |
| `GroupTupleOne` | theorem | A member of the group prepended to the empty tuple is a tuple of length one. |
| `GroupTupleTwo` | theorem | Two members of a group, the first prepended to the one-tuple of the second, form a tuple of length two. |
| `GroupTupleOneCanonical` | theorem | A tuple of length one is its first entry prepended to the empty tuple. |
| `GroupCoboundaryZeroAt` | theorem | At a one-tuple, the degree-zero coboundary is the action of its first entry on the empty tuple's value minus that value. |
| `GroupCoboundaryOneAt` | theorem | At a pair (g, h) the coboundary of a 1-cochain c is g·c(h) − c(gh) + c(g). |
| `GroupCoboundaryOutside` | theorem | A coboundary vanishes outside the tuples of its degree. |
| `GroupCocycleCondition` | theorem | A cochain is a cocycle exactly when it is a cochain of its degree whose coboundary is the zero cochain. |
| `GroupCocycleOneCrossed` | theorem | A 1-cochain is a cocycle exactly when it is a crossed homomorphism, c(gh) = c(g) + g·c(h). |
| `GroupCohomologyZero` | theorem | Evaluation at the empty tuple is an isomorphism from the 0-cocycles onto the invariants. |
| `GroupFirstCohomologyCokernel` | theorem | For a short exact sequence of modules of a group whose middle has no first cohomology, the first cohomology of the first is the cokernel of the invariants. |
| `GroupCochainMapDifferential` | theorem | Composing with a homomorphism of modules of the group commutes with the coboundary, for any function with values in the source module. |
| `GroupCoefficientCochainMap` | theorem | A homomorphism of modules of the group induces a cochain map of their cochain complexes, composing each cochain with it. |
| `GroupTupleImages` | theorem | A homomorphism of groups carries the n-tuples of its source to n-tuples of its target. |
| `GroupTupleImagesOnto` | theorem | Along a homomorphism onto its target every n-tuple of the target is the image of an n-tuple of the source. |
| `GroupHomCochainPullback` | theorem | A homomorphism of groups f : H → G pulls the cochains of G back to cochains of H acting through f, as a map of cochain complexes. |
| `SubgroupRestrictionCochainMap` | theorem | Restriction of cochains to a subgroup is a map of cochain complexes, the pullback along the inclusion. |
| `GroupCohomologyLongExact` | theorem | A short exact sequence of modules of a group gives a short exact sequence of cochain complexes, hence the long exact sequence of cohomology. |
| `kernelSequence` | internal | The kernel of a homomorphism of modules of a group onto a module is a module of the group, and gives a short exact sequence of cochain complexes. |
| `CoinducedAcyclic` | theorem | The coinduced module is a module of the group and has no cohomology in positive degrees: prepending a point to a tuple and reading the cochain at the identity is a contracting homotopy (cochain_complex's `ContractingHomotopyAcyclic`). |
| `CoinducedEmbedding` | theorem | A module of the group embeds in its coinduced module by x ↦ (t ↦ t·x), linearly, equivariantly and one-to-one. |
| `CoinducedAugmentationEquivariant` | theorem | For a finite group the augmentation, the sum of x⁻¹ applied to the value at x, maps the coinduced module onto the coefficients, commuting with the action. |
| `CoinducedAugmentationSequence` | theorem | For a finite group the kernel of the augmentation is a module of the group, and the inclusion and the augmentation give a short exact sequence of cochain complexes. |
| `CoinducedInvariantConstants` | theorem | The invariant functions of the coinduced module are the constants, and taking constants is linear and one-to-one. |
| `CoinducedAugmentationConstant` | theorem | For a finite group the augmentation of a constant function is the norm of its value. |
| `coinducedRestrictAcyclic` | internal | The coinduced module has no cohomology in positive degrees on any subgroup: by coset representatives it is a retract of the subgroup's own coinduced module. |
| `GroupTupleHeadTailCurrying` | theorem | A function of a group element and a sequence is a function of one sequence and back, by the head and the tail. |
| `CoinducedSequenceTransport` | theorem | For a module whose vectors are functions of sequences, the coinduced module carried back into the same type: the module embeds in it with a linear retraction, and it has no cohomology in positive degrees on any subgroup. The degree induction of `RestrictionCorestriction` keeps its coefficients in one type this way. |
| `SplitCoefficientAcyclicity` | theorem | A retract, by homomorphisms of modules of the group, of a module with no cohomology in a degree has none there (cochain_complex's `RetractAcyclic`). |
| `RestrictionCorestriction` | theorem | The index annihilates a class that restricts to zero. The order of a finite group annihilates its cohomology in positive degrees. |
