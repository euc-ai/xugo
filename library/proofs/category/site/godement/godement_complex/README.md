# godement_complex — the cofaces and the differential of the Godement resolution, and its complex of sections, exact at every point and on covers

The cofaces insert a level whose neighbourhood is the object above with the lift itself. The complex of sections, `godement_complex`, has as its points the families of classes, one for each degree, and `sheaf_cohomology` is its cohomology module.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_complex`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementDifferentialDef` | definition | The differential of the resolution on classes of trees: the alternating sum of the classes of the cofaces. |
| `GodementComplexDef` | definition | The supported complex of the Godement terms over an object, with the alternating coface differential. |
| `GodementComplexes` | theorem | Over every object the sections of the terms of the resolution form a cochain complex. |
| `GodementRestrictionCochainMap` | theorem | Restriction along a morphism is a cochain map between the corresponding Godement complexes of sections. |
| `GodementCochainCoordinates` | theorem | The coordinates of the complex of sections over U. |
| `GodementLocallyExact` | theorem | The complex of sections is exact at every point: over a pointed neighbourhood of a lift, a cocycle of positive degree restricts to a coboundary. |
| `GodementExactOnCover` | theorem | For a conservative family of points, a cocycle of positive degree is a coboundary on a covering family. |
| `GodementDifferentialRestriction` | theorem | The differential of the Godement resolution commutes with restriction along every arrow. |
| `GodementBoundarySection` | theorem | Reads the boundary relation on the active coordinate of a supported cochain. |
| `GodementSupportedFamily` | theorem | Recovers a cochain from the class in its support degree. |
| `GodementCycleSectionMap` | theorem | Identifies the linear evaluation on cocycles and its surjectivity onto the class kernel. |
| `GodementDifferentialLinear` | theorem | The direct class differential read from the supported cochain differential. |
| `GodementDifferentialSheafMap` | theorem | Combines linearity and restriction compatibility for the direct differential. |
| `GodementClassCoboundaryTwice` | theorem | Reads the square-zero law on the section classes. |
| `GodementClassPackedCocycle` | theorem | Characterizes cocycles by the differential on their active class. |
| `GodementCofaceViaGerms` | theorem | A coface on classes is a map of presheaves of modules as soon as its subtree germs on representatives are a map h of presheaves. |
| `GodementFirstCofaceGerms` | theorem | The subtree germs of the first coface of a tree are, at each lift over U, the germ of the class of the tree. |
| `GodementFirstCofaceMap` | theorem | The first coface on classes of degree n is a map of presheaves of modules, acts on representatives, and reads in subtree germs as the unit of degree n. |
| `GodementSecondZeroCofaceLeaves` | theorem | The coface 1 of a tree of degree 0 keeps its value at a chain of one lift q, and at the chain q, r keeps the object and section of the root at q with the lift of r. |
| `GodementSecondZeroCofaceGerms` | theorem | The subtree germs of the coface 1 of a tree of degree 0 are, at each lift, the germs of the unit at the root of the tree. |
| `GodementSecondCofaceUnit` | theorem | Below a lift q, the subtree of the coface 1 of a tree of degree 0 has the class of the unit of the section at the root of q. |
| `GodementSecondCofaceMap` | theorem | The second coface in degree zero acts on representatives and induces the augmentation on families of germs. |
| `GodementShiftCofaceGerms` | theorem | The root germs of the coface j + 1 of a tree of degree n + 1 are the stalk maps of the coface j of degree n applied to the root germs of the tree. |
| `GodementCofaces` | theorem | For every degree n and every j ≤ n + 1, the coface j on classes of degree n is a map of presheaves of modules, and on the class of a tree it is the class of the coface tree. |
| `GodementDegreeEvaluation` | theorem | The isomorphism between the supported cochain term and its active class. |
| `GodementDifferentialClassIn` | theorem | The differential of a class of degree n is a class of degree n + 1. |
| `GodementDifferentialRepresentative` | theorem | The differential of a class of degree n is the alternating sum of the classes of the cofaces of any of its trees. |
| `GodementDifferentialValues` | theorem | Over an object U the differential of degree n is linear and is the alternating sum of the cofaces of degree n. |
| `GodementExactIffTermOnto` | theorem | The Godement complex over U is exact in degree n + 1 exactly when every section of degree n + 1 that the differential kills is the differential of a section of degree n. |
| `GodementTermsLocallyExact` | theorem | On a site with conservative points, a cycle of a Godement term is locally a boundary. |
| `GodementPaddedCycle` | theorem | A section of the n-th Godement term killed by the differential, padded by zeros, is a degree-n cocycle of the Godement complex over U. |
