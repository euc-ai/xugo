# godement_germ_families — the sheaf of families of germs of a presheaf of modules along a family of points

A presheaf F has its sheaf of families of germs, `godement_sheaf`: a section over an object gives every lift of every point a germ of F at that point, with no condition between the germs. The functor is exact, its values are sheaves without higher cohomology, and F maps to it by the germs of its sections. Sheaves of families of germs have no Čech cohomology in positive degrees (`GodementCechAcyclic`).

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_germ_families`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `CechAcyclicDef` | definition | A presheaf of modules with no Čech cohomology in positive degrees on any covering family of any object. |
| `GodementSheafDef` | definition | The sheaf of families of germs of a presheaf of modules: over an object, the product of the stalks over the lifts of the points. |
| `GodementSheafRestrictionDef` | definition | The restriction of families of germs: composition with the push-forward of lifts. |
| `GodementCechAcyclic` | theorem | The sheaf of families of germs of a presheaf of modules has no Čech cohomology in positive degrees on any covering family. |
| `GodementFamiliesMap` | theorem | A map of presheaves of modules induces a map of their sheaves of families of germs, the stalk map at every lift. |
| `GodementFamiliesMapIsomorphism` | theorem | When the components of a map of presheaves are isomorphisms, so are the induced maps of families of germs. |
| `GodementFamilyProjection` | theorem | Reading a family of germs at a lift to U is linear onto the stalk there. |
| `GodementFamiliesIdentity` | theorem | The identity of a presheaf of modules induces the identity on its germ families. |
| `GodementFamiliesLiftMap` | theorem | A map of presheaves of modules φ lifts along two isomorphisms onto germ families. |
| `GodementFamiliesPresheaf` | theorem | The families of germs of a presheaf of modules form a presheaf of modules, restricted by pushing the lifts forward. |
| `GodementFamiliesSheaf` | theorem | The families of germs of a presheaf of modules form a sheaf of modules. |
| `GodementFamiliesShortExact` | theorem | Gives an objectwise short exact sequence from the products of stalks. |
| `GodementFamiliesSquare` | theorem | A commuting square of maps of presheaves of modules induces a commuting square of the maps of their germ families. |
| `GodementFamiliesUnitSquare` | theorem | The map of germ families induced by a map of presheaves φ carries the family of germs of a section s to the family of germs of φ(U, s). |
| `GodementFamilyCounit` | theorem | Evaluation of the germs of germ families at the lifts is a map of presheaves from the double germ families back to the germ families, and it retracts their unit. |
| `GodementFamilyMembership` | theorem | A family of germs over an object takes a germ of the stalk at each lift and the stalk zero off the lifts. |
| `GodementSectionGermsNatural` | theorem | Taking a section to its family of germs is a map of presheaves of modules into the families of germs. |
| `GodementSectionGermsLinear` | theorem | Over an object U, taking a section to its family of germs at the lifts to U is linear into the germ families. |
| `GodementReadLeaf` | theorem | Gives the coordinate of a degree-zero class at a lift using one of its trees. |
