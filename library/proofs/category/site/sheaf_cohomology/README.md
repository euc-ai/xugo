# sheaf_cohomology — the cohomology of a sheaf of modules on a site with a conservative family of points, by the Godement resolution written on one host type

The cohomology of a sheaf of modules on a site of [site](../site/README.md) is defined here in every degree, where [first_cech](../cech/first_cech/README.md) has it in degree one. The site is given with a family of points. Most members ask only that each index be a point of the site; conservativity, that the points detect covering families, is asked where a property is read back from the stalks onto a covering family: exactness on a cover, degree zero, degree one and the theorems built on them. A presheaf F has its sheaf of families of germs, `godement_sheaf`: a section over an object gives every lift of every point a germ of F at that point, with no condition between the germs. The functor is exact, its values are sheaves without higher cohomology, and F maps to it by the germs of its sections. Iterating it gives the Godement resolution, and the cohomology of F over an object is the cohomology of the complex of sections of the resolution.

The members are the properties a cohomology theory is used through. Degree zero is the sections (`SheafCohomologyZero`). A short exact sequence of sheaves gives a short exact sequence of the complexes, hence the long exact sequence of [cohomology_long_exact](../../../algebra/module/cohomology_long_exact/README.md) (`SheafCohomologyLongExact`). Sheaves of families of germs have no cohomology and no Čech cohomology in positive degrees (`GodementAcyclic`, `GodementCechAcyclic`). Degree one is the first Čech cohomology of first_cech, by a comparison that carries one connecting map to the other (`FirstCohomologyIsCech`). A sheaf without Čech cohomology on any covering family has no cohomology (`CechAcyclicIsAcyclic`, Cartan's criterion), and on a covering family whose overlaps' components carry no cohomology of the sheaf in positive degrees a fixed comparison maps the Čech cohomology isomorphically onto the cohomology (`LerayAcyclicCover`). An isomorphism of sites that carries the points and the sheaf acts on cohomology (`SheafCohomologyTransport`). Cartan's criterion, Leray's comparison and the transport run along the cocycle sheaves of the resolution, which stay on the one host type.

Every theorem member is proved. The topic files hold degree zero and the exact row of every degree. To read their exact statements and dependencies, run `xugo query family category/site/sheaf_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SheafCohomologyDef` | definition | The cohomology of a sheaf of modules over an object: the cohomology of the complex of sections of its Godement resolution. |
| `GodementSectionClassDef` | definition | `godement_section_class(R, C, X, P, a, F, res, U)`: the class in degree-0 Godement cohomology over U of a section, the class of the cochain its germs make in degree 0. |
| `GodementZeroSections` | theorem | For a conservative family of points, the class of a section is an isomorphism of the sections over U onto the cohomology of degree 0. |
| `GodementZeroSectionsNaturality` | theorem | A map of sheaves carries the class of a section to the class of its image. |
| `GodementSectionClassRestriction` | theorem | Restriction sends the degree-zero Godement class of a section to the class of its restricted section. |
| `SheafAcyclicDef` | definition | A sheaf whose cohomology vanishes in positive degrees over every object. |
| `SheafCohomologyTrivialIffExact` | theorem | The cohomology of a presheaf of modules over an object vanishes in a degree exactly when the complex of sections of its Godement resolution over the object is exact there. |
| `SheafCohomologyZero` | theorem | The cohomology of a sheaf in degree zero is its sections: the augmentation is an isomorphism onto the 0-cocycles, natural in the sheaf. |
| `GodementZeroAugmentation` | theorem | For a conservative family of points, the sections of a sheaf are, through the unit, the 0-cocycles of its complex of sections. |
| `GodementZeroAugmentationMap` | theorem | A map of presheaves carries the augmented unit of a section to the augmented unit of its image. |
| `GodementZeroClassKernel` | theorem | For a conservative family of points, a class of degree 0 is killed by the differential exactly when it is the unit of a section. |
| `SheafCohomologyLongExact` | theorem | A short exact sequence of sheaves gives a short exact sequence of the complexes of sections of the Godement resolutions, hence the long exact sequence of cohomology. |
| `GodementKernelSequences` | theorem | The kernels of the successive differentials of the resolution and its terms form short exact sequences of sheaves 0 → Z(n) → G(n) → Z(n + 1) → 0. |
| `GodementKernelRows` | theorem | The rows of the Godement resolution of a sheaf of modules over a site with conservative points. |
| `SheafCohomologyModuleOn` | theorem | The cohomology of a presheaf of modules over an object is a module over the ring in every degree. |
| `SheafCohomologyScaling` | theorem | On a presheaf of modules, the map that multiplies every section by a scalar r induces multiplication by r on every cohomology module. |
| `SheafCohomologyTorsion` | theorem | A scalar that kills every section of a presheaf of modules kills every cohomology module. |
| `GodementAugmentationShortExact` | theorem | For a sheaf F, the augmentation into the degree-zero Godement term and the first differential onto the first cycle sheaf form a short exact sequence of sheaves. |
| `OneCochainExact` | theorem | A cochain complex with at most one cochain in degree n is exact there. |
| `EmptyCoverGodementExact` | theorem | Over an object the empty family covers, the Godement complex of a presheaf of modules on a site with points is exact in every degree. |
| `GodementDegreeRows` | theorem | Proves exactness of every degree by applying families of germs to the previous short exact sheaf row. |
