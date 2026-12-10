# sheaf_cech_comparison — the first cohomology of a sheaf is its first Čech cohomology, with Cartan's criterion and Leray's theorem

Degree one is the first Čech cohomology of first_cech, by a comparison that carries one connecting map to the other (`FirstCohomologyIsCech`). A sheaf without Čech cohomology on any covering family has no cohomology (`CechAcyclicIsAcyclic`, Cartan's criterion), and Leray's theorem compares Čech cohomology on a covering family with the cohomology of the sheaf by a fixed map, `leray_comparison`, two towers of connecting maps on the rows of the Godement resolution: the map is an isomorphism when the components of the family's overlaps carry no cohomology of the sheaf in positive degrees (`LerayAcyclicCover`), and it commutes with refinement and with maps of sheaves (`LerayComparisonRefinement`). The proofs run along the cocycle sheaves of the resolution, which stay on the one host type.

LerayComparisonRefinement is a card; every other theorem member is proved. Leray's theorem (LerayAcyclicCover) reads the Čech tower on the acyclic cover and the Godement tower over U on the sections of the kernel sheaves over U, where both are onto with one kernel; the comparison is the isomorphism such a pair induces. To read their exact statements and dependencies, run `xugo query family category/site/sheaf_cech_comparison`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SheafCechComparisonDef` | definition | The comparison from the first cohomology of a sheaf to its first Čech cohomology. |
| `FirstCohomologyIsCech` | theorem | The first cohomology of a sheaf is its first Čech cohomology, by a comparison natural in the sheaf that carries the connecting map of the long exact sequence to that of Čech cohomology. |
| `GodementFirstCechIsomorphism` | theorem | The comparison is an isomorphism from the first cohomology of the resolution over U to the first Čech cohomology at U, the map induced by the signed connecting map of the row 0 → F → G⁰ → Z¹ → 0. |
| `CechAcyclicIsAcyclic` | theorem | Cartan's criterion: a sheaf with no Čech cohomology in positive degrees on any covering family of any object has no cohomology in positive degrees. |
| `LerayComparisonDef` | definition | `leray_comparison(R, C, X, P, a, F, res, U, S, k)`: from the degree-k Čech cohomology of F on S to its degree-k cohomology over U: in degree 0 `godement_section_class` after a preimage (`inverse_on`) under `cech_section_class`, in degree k ≥ 1 the Godement tower after a preimage under the Čech tower, both read on the sections of Z^k over U through those classes. |
| `LerayAcyclicCover` | theorem | Leray's theorem: on a covering family of U whose overlaps, in a decomposition of each degree into components, carry no cohomology of the sheaf in positive degrees, the comparison is an isomorphism from Čech cohomology to the cohomology of the sheaf over U. |
| `LerayComparisonRefinement` | card | The comparison commutes with the refinement map between two covering families that satisfy Leray's hypothesis, and with a map of two sheaves that satisfy it on the family. — card |
| `LerayRefinementIsomorphism` | theorem | Refining a covering family of U by another, both with acyclic overlaps, is an isomorphism on Čech cohomology through which Leray's comparisons agree. |
| `GodementFirstComparisonRow` | theorem | Over conservative points a sheaf of modules, the degree-zero term of its Godement resolution and the degree-one cycles form a short exact sequence of sheaves 0 → F → G⁰ → Z¹ → 0. |
