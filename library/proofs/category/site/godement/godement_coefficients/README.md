# godement_coefficients — the cochain maps of the Godement complexes that a map of presheaves induces

The maps of the resolutions a map of presheaves induces: on trees, on classes, natural in the restrictions, and a cochain map of the complexes of sections. In degree 0 the map of classes is read through the leaf germs, in degree n + 1 through the subtree germs; it commutes with every coface, so it is a cochain map of the supported complexes (`GodementCoefficientMap`).

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_coefficients`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementComplexMapDef` | definition | The map of the complexes of sections of two Godement resolutions that a map of presheaves induces. |
| `GodementCoefficientTermMap` | theorem | A map of coefficient presheaves induces a map of presheaves in each Godement degree. |
| `GodementCoefficientCycleMap` | theorem | For a family of site points, a map of coefficients induces a map of the Godement cycle sheaves in every degree, by commutation with the differential on the term modules. |
| `GodementCoefficientSquare` | theorem | A commuting square of coefficient presheaves induces a commuting square on supported Godement cochains over an object. |
| `GodementCoefficientRestriction` | theorem | Changing coefficients commutes with restriction on supported Godement cochains. |
| `GodementCoefficientMap` | theorem | A map of presheaves of modules induces, over every object, a cochain map of the complexes of sections. |
| `GodementCoefficientComposition` | theorem | The cochain maps a composite of maps of presheaves induces are the composites of the induced cochain maps. |
| `GodementMapCongruence` | theorem | Two maps of sheaves of modules that agree on every section induce the same map of Godement cochains. |
| `GodementCoefficientIsomorphism` | theorem | A map of presheaves that is an isomorphism over every object induces an isomorphism on every term of the resolution over every object. |
| `GodementCochainIsomorphism` | theorem | Such a map induces, over every object, a cochain map of the complexes of sections that is an isomorphism in every degree. |
| `GodementCohomologyExactnessTransport` | theorem | Exactness of the complex of sections in a degree passes along a map of presheaves that is an isomorphism over every object. |
| `GodementClassCoefficientSquare` | theorem | Reads the cochain map square on the active Godement classes. |
| `GodementCycleCoefficientSheafMap` | theorem | Restricts the degree-one coefficient map to cycles. |
| `GodementCoefficientClass` | theorem | Reads the map on a carrier element from any one of its representatives. |
| `GodementMappedRepresentatives` | theorem | Chooses a tree for a section and a compatible tree for its image. |
| `GodementCoefficientLeafValues` | theorem | In degree 0 the class map of φ, read in leaf coordinates, is the product of the stalk maps of φ. |
| `GodementCoefficientTermAt` | theorem | Evaluates the all-degree coefficient theorem at one object. |
| `GodementCoefficientRead` | theorem | Expresses the map on cochains using its individual term maps. |
| `GodementCoefficientResolution` | theorem | Extracts the cochain-map and presheaf-map forms of the coefficient morphism. |
| `GodementCoefficientSubtrees` | theorem | Identifies the successor coefficient map with stalk maps of the previous degree. |
| `GodementCoefficientTree` | theorem | Applying a coefficient morphism to the leaf sections keeps a valid tree. |
