# godement_acyclic — the sheaves of families of germs and the terms of the Godement resolution have no cohomology in positive degrees

Sheaves of families of germs have no cohomology and no Čech cohomology in positive degrees (`GodementAcyclic`, `GodementCechAcyclic`). An isomorphism of sheaves carries exactness of the complexes of sections across, so a sheaf isomorphic to a sheaf of families of germs has no cohomology in positive degrees (`GodementAcyclicFromGermFamilies`). Every term of the Godement resolution of a presheaf of modules is acyclic (`GodementTermsAcyclic`): the term of degree zero is the sheaf of families of germs of the presheaf, and the term of degree q + 1 that of the term of degree q, up to natural isomorphisms (`GodementLevelGermIsomorphisms`).

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_acyclic`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementAcyclicFromGermFamilies` | theorem | A presheaf naturally isomorphic to the sheaf of families of germs of a presheaf has no cohomology in positive degrees. |
| `GodementTermsAcyclic` | theorem | Every term of the Godement resolution of a presheaf of modules has no cohomology in positive degrees. |
| `GodementAcyclic` | theorem | The sheaf of families of germs of a presheaf of modules is a sheaf with no cohomology in positive degrees. |
| `GodementCohomologyTower` | theorem | At an object U, the Godement complexes of the kernels Z(k) of the successive differentials and of the terms G(k) of the resolution form short exact sequences 0 → Z(k) → G(k) → Z(k + 1) → 0, with 0 → F → G(0) → Z(1) → 0 at their foot, and the complexes of the terms have no cohomology in positive degrees (GodementTermsAcyclic). |
| `GodementTermsCechAcyclic` | theorem | Every term of the Godement resolution of a presheaf of modules is Čech-acyclic. |
