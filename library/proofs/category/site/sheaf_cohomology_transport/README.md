# sheaf_cohomology_transport — the cohomology of a sheaf along an isomorphism of sites that carries the points and the sheaf

An isomorphism of sites that carries the points and the sheaf acts on cohomology (`SheafCohomologyTransport`). The transport of a class of degree n over W is the cochain transport at the family constantly equal to the class.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/sheaf_cohomology_transport`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementComplexTransportDef` | definition | The map of the complexes of sections of two Godement resolutions that an isomorphism of sites with points and sheaves induces. |
| `SheafCohomologyTransport` | theorem | An isomorphism of sites carrying the points and the sheaf induces an isomorphism of cohomology, compatible with composition, with maps of sheaves and with the comparison in degree one, and trivial for an automorphism naturally isomorphic to the identity. |
| `TransportLongExact` | theorem | A transport of a pointed site that fixes W and respects a short exact sequence 0 → F′ → F → F″ → 0 of sheaves of modules acts on H^k(W, F) by an automorphism and commutes with H^k of the inclusion and with the connecting map H^k(W, F″) → H^{k+1}(W, F′). |
| `GodementZeroSectionsTransport` | theorem | The identification of degree-zero cohomology with the sections commutes with the transport along an isomorphism of sites that carries the points and the sheaf. |
