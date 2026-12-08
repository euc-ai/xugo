# derived_limit — lim and lim¹ of a tower of modules as the cohomology of a two-term Polish complex

A tower is a sequence of modules on one host type with a homomorphism from each to the one below. Its two-term complex has the sequences in degrees zero and one, id − shift as the differential and zero above: the inverse limit is the kernel, the compatible sequences, and the derived limit lim¹ is the cokernel, the first cohomology. Nothing here is new homological algebra: the complex is a complex_ops record and lim¹ is cochain_complex's cohomology of it, so every mechanism of [polish_cohomology](../polish_cohomology/README.md) applies to it as stated.

For a tower of countable modules the sequences form a countable product of countable discrete groups, the degrees are Polish by polish_group.DiscreteProductGroupPolish and id − shift is continuous since each output reads two coordinates, so lim¹ carries its Polish cover: the sequence group over the actual image of id − shift. The finitely supported sequences lie in that image and are dense; with the dichotomy of [borel_subgroup](../../group/borel_subgroup/README.md) read through polish_cohomology this is Gray's theorem, lim¹ is zero or has at least continuum many elements. For a tower of surjections id − shift is onto and lim¹ is zero. The worked example of a nonzero lim¹ is the tower of the integers under doubling, whose lim¹ is ℤ₂/ℤ: [dyadic_integers](../dyadic_integers/README.md).

```mermaid
flowchart TD
  T[tower, tower_complex] --> Z[InverseLimitCocycles, TowerOneCocycles]
  T --> P[CountableTowerPolishModel]
  P --> C[DerivedLimitHasPolishCover]
  F[FiniteSupportInShiftImage] --> G[DerivedLimitZeroOrContinuum]
  D[polish_space.FiniteSupportDense] --> G
  P --> G
  Y[polish_cohomology dichotomy] --> G
  O[TowerOntoShiftOnto] --> M[milnor_sequence]
```

The sequence module and the inverse limit as a set are proved here: membership coordinate by coordinate, the coordinatewise operations, and the additive groups they carry. The theorems about the complex, its cohomology and its Polish cover are cards. To read their exact statements and dependencies, run `xugo query family algebra/module/derived_limit`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `TowerDef` | definition | A descending sequence of modules on one host type with homomorphisms from each to the one below. |
| `TowerOntoDef` | definition | Every transition map of the tower is onto. |
| `SequenceModuleDef` | definition | The product of the sequence of modules, with pointwise operations; every coordinate is active. |
| `SequenceModuleCoordinates` | proved | Evaluation at an index gives the zero, sum, negation and scalar multiplication in that coordinate module. |
| `SequenceModuleMembership` | proved | A sequence belongs to the product exactly when each coordinate belongs to its factor. |
| `SequenceModuleAdditiveGroup` | proved | The vectors of a sequence module form a group once the vectors of every factor do: the group laws hold coordinate by coordinate. |
| `TowerShiftDef` | definition | The map id − shift of a tower, read at one coordinate. |
| `TowerTermsDef` | definition | Degrees zero and one are the sequences; above, only the zero sequence. |
| `TowerComplexDef` | definition | The two-term cochain complex of a tower: id − shift in degree zero, zero above. |
| `TowerTopologiesDef` | definition | The product of the discrete coordinate modules in degrees zero and one, the one-point topology above. |
| `InverseLimitDef` | definition | The compatible sequences, as a set. |
| `InverseLimitMembership` | proved | Membership requires a point in each factor and compatibility with every transition map. |
| `InverseLimitAdditiveGroup` | proved | For a tower, the compatible sequences form an abelian subgroup of the additive group of the product. |
| `InverseLimitMapInto` | proved | A levelwise map carrying each level of one tower into the matching level of another, and compatible with the bonds, carries the first inverse limit into the second coordinate by coordinate. |
| `DerivedLimitDef` | definition | lim¹ as the first cohomology of the two-term complex. |
| `TowerComplexCochain` | card | The two-term complex of a tower is a cochain complex. — card |
| `InverseLimitCocycles` | card | The 0-cocycles of the tower complex are the compatible sequences. — card |
| `TowerOneCocycles` | card | Every 1-cochain is a cocycle and the 1-coboundaries are the image of id − shift. — card |
| `CountableTowerPolishModel` | card | A tower of countable modules gives a Polish cochain model of its two-term complex, the product of the discrete coordinate modules in degrees zero and one. — card |
| `DerivedLimitHasPolishCover` | card | lim¹ of a tower of countable modules has a Polish cover: the sequence group over the image of id − shift. — card |
| `FiniteSupportInShiftImage` | card | A finitely supported sequence is in the image of id − shift. — card |
| `TowerOntoShiftOnto` | card | For a tower of surjections, id − shift is onto the sequences. — card |
| `DerivedLimitZeroOrContinuum` | card | Gray: lim¹ of a tower of countable modules is zero or has at least continuum many elements. — card |

## Polish towers

The Polish tower interface permits nondiscrete stage groups, provided transitions are continuous. Products, limits and id-minus-shift retain their actual topologies. Finite-support density gives the same zero-or-continuum alternative.

| Member | Status | Statement and purpose |
|---|---|---|
| `PolishTowerDef` | definition | A tower of modules whose additive groups are Polish and whose transitions are continuous. |
| `PolishTowerTopologiesDef` | definition | The two nonzero tower degrees use the supplied Polish factors; later degrees have only the zero sequence. |
| `PolishTowerModel` | card | A Polish tower gives a Polish cochain model of its two-term complex, and lim¹ has a Polish cover. — card |
| `PolishInverseLimitClosed` | card | The inverse limit of a Polish tower is closed in the product, and is a Polish abelian group in the subspace topology. — card |
| `PolishDerivedLimitZeroOrContinuum` | card | For a Polish tower, id − shift is onto, or lim¹ has at least continuum many elements. — card |
