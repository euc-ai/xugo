# first_cech — the first Čech cohomology of an object: classes of covering cocycles, their module, and the maps a map of presheaves induces

The first cohomology of an object is the colimit of the first Čech cohomology groups over its covering families, taken as classes of pairs of a covering family and a 1-cocycle: `site_first_cohomology`.

The first Čech cohomology of a presheaf of modules over an object U. A class is the set of covering cocycles compatible with one of them: two cocycles are compatible when they become cohomologous on a common refinement. Compatibility is an equivalence, a class is zero exactly when its cocycle is a coboundary on its own family, and three classes have representatives on one covering family, where the module operations of classes are those of cocycles; so the classes form a module.

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/first_cech`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteCechClassDef` | definition | `site_cech_class(R, C, J, F, res, U, S, c)`: the pairs of a covering family of U and a 1-cocycle that differ from (S, c) by a coboundary on a common refinement. |
| `SiteFirstCohomologyDef` | definition | `site_first_cohomology(R, C, J, F, res, U)`: the module of classes of 1-cocycles on the covering families of U. |
| `SiteFirstCohomologyMapDef` | definition | `site_first_cohomology_map(R, C, J, G, res', U, φ, γ)`: the class of the images of the representatives of a class under a map of presheaves. |
| `CechMapRefinement` | theorem | The Čech map of a map of presheaves commutes with refinement: mapping the pullback of a cochain along a refinement is pulling back its image. |
| `CechRefinementAugmentation` | theorem | Refinement carries the augmentation of a section to its augmentation. |
| `FirstCechClassRefine` | theorem | Refining a covering 1-cocycle to another covering family keeps its class. |
| `FirstCechRepresented` | theorem | A first Čech class over U is the class of a 1-cocycle on some covering family of U. |
| `FirstCechClassMembership` | theorem | A pair (T, d) lies in the class of (S, c) exactly when T covers U, d is a 1-cocycle on T, and the two cocycles are compatible. |
| `FirstCechClassOwnRepresentative` | theorem | A covering 1-cocycle lies in its own class, by the identity refinement of its family. |
| `FirstCechClassEquality` | theorem | Two covering 1-cocycles have the same class exactly when they are compatible. |
| `FirstCechZeroValue` | theorem | The zero of the first Čech cohomology over U is the class of the zero cocycle of any covering family of U. |
| `FirstCechClassBoundary` | theorem | The class of a covering 1-cocycle is zero exactly when the cocycle is a coboundary on its own family. |
| `FirstCechCommonRepresentatives` | theorem | Any three first Čech classes over U have cocycle representatives on one covering family. |
| `FirstCechCoverOperations` | theorem | On a covering family S, the class map from the cocycle module of S takes values in the first cohomology and carries its zero, sums, negatives and scalar multiples to those of classes. |
| `FirstCechAddition` | theorem | The sum of the classes of two cocycles of one covering family is the class of their sum. |
| `FirstCechSubtractBoundary` | theorem | Subtracting a coboundary from a cocycle of a covering family leaves a cocycle with the same class. |
| `FirstCohomologyMapClass` | theorem | The map of first cohomology induced by a map of presheaves of modules sends the class of a covering cocycle to the class of its image cocycle. |
| `FirstCohomologyMapLinear` | theorem | The map of first cohomology induced by a map of presheaves of modules is linear. |
| `FirstCohomologyMapInto` | theorem | A map of presheaves of modules carries the first Čech cohomology of an object into that of its target. |
| `FirstCohomologyMapCompose` | theorem | On first Čech cohomology, the map a composite of maps of presheaves induces is the composite of the induced maps. |
| `FirstCechModuleOn` | theorem | The first cohomology of an object, with the operations its classes carry from their cocycle representatives, is a module. |
| `CechRefinementCoset` | theorem | Refinement carries a 1-cocycle to a 1-cocycle, and its induced map on first cohomology carries the cocycle's class to the refined cocycle's class. |
