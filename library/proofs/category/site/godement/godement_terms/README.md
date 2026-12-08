# godement_terms — the terms of the Godement resolution, degree 0 the families of germs and degree n + 1 the families of germs of degree n

A tree of degree n + 1 is read as a tree of degree 0 whose sections are classes of degree n: at each chain it keeps the object and the lift, and puts the class of its subtree after the first lift in place of the section; a tree of degree 0 of classes is rebuilt by choosing a representative of each class and grafting it under its leaf. This is the identification of degree n + 1 with the families of germs of degree n. The classes of degree n over an object are the sections of the (n+1)-fold iterate (`GodementDegreeZeroGerms`, `GodementSuccessorGerms`), restricted by pushing the first lift forward.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_terms`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementUnitDef` | definition | The class of the family of germs of a section: the augmentation of the resolution. |
| `GodementLevelsSheaves` | theorem | Every term of the Godement resolution of a presheaf of modules is a sheaf of modules, for any family of points. |
| `GodementDegreeZeroGerms` | theorem | The term of degree 0 is the sheaf of families of germs of the presheaf, compatibly with the restrictions. |
| `GodementSuccessorGerms` | theorem | The term of degree n + 1 is the sheaf of families of germs of the term of degree n, compatibly with the restrictions. |
| `GodementLevelGermIsomorphisms` | theorem | The term of degree 0 is isomorphic, by a map of sheaves of modules, to the sheaf of families of germs of the presheaf, and the term of degree n + 1 to the sheaf of families of germs of the term of degree n. |
| `GodementUnitRestriction` | theorem | Restricting the unit of a section along a morphism gives the unit of the restricted section. |
| `GodementZeroNaturalMaps` | theorem | Reading the germs of classes of degree 0 and the units of sections are maps of presheaves of modules. |
| `GodementLevelClassRepresented` | theorem | Over an object, a tree of degree n lies in its class, every class is inhabited, and each member of a class is a tree with that class. |
| `GodementLevels` | theorem | Every term of the resolution is a sheaf of modules whose restriction pulls back trees and whose combination law reads combinations of trees. |
| `GodementZeroSheaf` | theorem | The term of degree 0 of the resolution is a sheaf of modules. |
| `GodementSuccessorSheafIdentification` | theorem | The term of degree n + 1 is identified, naturally, with the sheaf of families of germs of the term of degree n, the class of a tree reading the germs of its subtrees. |
| `GodementPullFlattenedLeaf` | theorem | Flattening a tree pulled back along an arrow reads, at the chain of a lift, the flattening of the tree at the pushed lift. |
| `GodementSuccessorIdentification` | theorem | The classes of degree n + 1 over U are identified, by reading the families of germs of their subtrees, with the families of germs of the classes of degree n over U. |
| `GodementUnitInjective` | theorem | For a conservative family of points the unit of a sheaf is injective. |
| `GodementUnitSheafMap` | theorem | The units form a map of presheaves of modules from the sheaf to the term of degree 0. |
| `GodementUnitLinear` | theorem | The unit from the sections over U to the classes of degree 0 is linear. |
| `GodementUnitTree` | theorem | A section s over U gives the tree of degree 0 that chooses U, the lift and s at every chain of one lift. |
| `GodementUnitValues` | theorem | The unit of a section is a class of degree 0, and reading its germs gives the family of germs of the section. |
| `GodementZeroClassValues` | theorem | The class of a tree of degree 0 is the fiber of its family of leaf germs, and reading the germs of the class gives that family back. |
| `GodementZeroClassesAgree` | theorem | Two trees of degree 0 with the same leaves at every lift have one class. |
| `GodementZeroIdentification` | theorem | The classes of trees of degree 0 over an object are the families of germs over it. |
