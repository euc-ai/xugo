# group_module — modules with a group acting linearly: equivariant maps, invariants, the norm, coinduced and coset actions, modules restricted along group maps, split embeddings

A module of a group is a module over a commutative ring with the group acting on it by module automorphisms (`group_module`); an abelian group with an action is the case of the integers, the group written multiplicatively and read as a module through tate_module's `group_integer_module`.

`group_module` and `group_module_homomorphism` are structures, and a proof reads one of their clauses through a reading rather than unfolding the definition: `GroupModuleModule`, `GroupModuleAction` and `GroupModuleLinear` say that a module of the group is a module, that the group acts on its carrier, and that each member acts linearly; `GroupModuleHomSource`, `GroupModuleHomTarget`, `GroupModuleHomLinear` and `GroupModuleHomEquivariant` that a homomorphism of modules of the group runs between two of them, is linear, and commutes with the actions.

To read the exact statements and dependencies, run `xugo query family algebra/module/group_module`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GroupModuleDef` | definition | A module over a ring with a group acting on it by module automorphisms; a structure, its subject `M`. |
| `GroupModuleModule` | theorem | A module of a group is a module over its ring. |
| `GroupModuleAction` | theorem | The group acts on the carrier of a module of it. |
| `GroupModuleLinear` | theorem | Each member of the group acts on a module of it by a linear map. |
| `GroupModuleHomomorphismDef` | definition | A module homomorphism between two modules of one group that commutes with the actions; a structure, its subject `f`. |
| `GroupModuleHomSource` | theorem | The source of a homomorphism of modules of a group is a module of the group. |
| `GroupModuleHomTarget` | theorem | The target of a homomorphism of modules of a group is a module of the group. |
| `GroupModuleHomLinear` | theorem | A homomorphism of modules of a group is a homomorphism of the modules. |
| `GroupModuleHomEquivariant` | theorem | A homomorphism of modules of a group commutes with the actions. |
| `GroupInvariantsDef` | definition | The members of a set that every member of the group fixes. |
| `CoinducedActionDef` | definition | The action of a group on the functions from it to a module, by right translation of the argument. |
| `GroupModuleNormDef` | definition | The sum of the translates of a member of a module under a finite group. |
| `GroupModuleNormLinear` | theorem | The norm of a module of a finite group, the sum of the translates, is linear. |
| `CosetActionDef` | definition | The action of a coset on a member of a module, through a representative. |
| `GroupModuleAlongHom` | theorem | A linear action of G pulls back along a homomorphism f : H → G to a linear action of H on the same module. |
| `GroupModuleRestrict` | theorem | A group module restricts to any subgroup. |
| `GroupModuleHomRestrict` | theorem | An equivariant map of modules of G is an equivariant map of modules of any subgroup H. |
| `SplitGroupModuleProjection` | theorem | An equivariant embedding with a linear retraction splits: the complement, the kernel of the retraction, is a module of the group, the projection onto it is a homomorphism of modules of the group, and the sequence is exact. |
| `moduleEmbeddingTransport` | internal | A module carried along a map with a left inverse is a module, and the two maps are linear. |
| `GroupModuleEmbeddingTransport` | theorem | The same with the action of a group carried along, both maps commuting with the actions. |
| `GroupCoefficientHomCompose` | theorem | The composite of two homomorphisms of modules of a group is one. |
| `GroupModuleIsomorphismInverse` | theorem | The inverse of an isomorphism of modules of a group is again a homomorphism of modules of the group. |
| `GroupModuleHomInverse` | theorem | A linear map back that undoes a homomorphism of modules of a group on both sides is a homomorphism of modules of the group. |
| `QuotientInvariantsModule` | theorem | The invariants of a normal subgroup form a module of the quotient group, each coset acting by a representative. |
| `EquivariantQuotientFixedMap` | theorem | A homomorphism of modules of G is one of modules of G/H between the invariants of the normal subgroup H. |
| `CosetActionOnRepresentative` | theorem | A coset of a subgroup acts on a point fixed by the subgroup as any of its representatives does. |
| `GroupInvariantsMembership` | theorem | A fixed vector lies in the acted-on set and is fixed by every element of the acting group. |
| `GroupInvariantsSubmodule` | theorem | The vectors fixed by a group acting linearly form a submodule. |
