# sheaf_cech_comparison — the first cohomology of a sheaf is its first Čech cohomology, with Cartan's criterion and Leray's theorem

Degree one is the first Čech cohomology of first_cech, by a comparison that carries one connecting map to the other (`FirstCohomologyIsCech`). A sheaf without Čech cohomology on any covering family has no cohomology (`CechAcyclicIsAcyclic`, Cartan's criterion), and on a covering family over whose refinements a sheaf is acyclic the Čech cohomology is the cohomology (`LerayAcyclicCover`). The proofs run along the cocycle sheaves of the resolution, which stay on the one host type.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/sheaf_cech_comparison`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SheafCechComparisonDef` | definition | The comparison from the first cohomology of a sheaf to its first Čech cohomology. |
| `FirstCohomologyIsCech` | theorem | The first cohomology of a sheaf is its first Čech cohomology, by a comparison natural in the sheaf that carries the connecting map of the long exact sequence to that of Čech cohomology. |
| `GodementFirstCechIsomorphism` | theorem | The comparison is an isomorphism from the first cohomology of the resolution over U to the first Čech cohomology at U, the map induced by the signed connecting map of the row 0 → F → G⁰ → Z¹ → 0. |
| `CechAcyclicIsAcyclic` | theorem | Cartan's criterion: a sheaf with no Čech cohomology in positive degrees on any covering family of any object has no cohomology in positive degrees. |
| `LerayAcyclicCover` | theorem | Leray's theorem: on a covering family on whose finite overlaps a sheaf has no cohomology in positive degrees, Čech cohomology is the cohomology of the sheaf. |
| `GodementFirstComparisonRow` | theorem | Over conservative points a sheaf of modules, the degree-zero term of its Godement resolution and the degree-one cycles form a short exact sequence of sheaves 0 → F → G⁰ → Z¹ → 0. |
