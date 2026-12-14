# sheaf_cech_comparison — the first cohomology of a sheaf is its first Čech cohomology, with Cartan's criterion and Leray's theorem

In degree one the comparison identifies sheaf cohomology with first Čech cohomology and carries one connecting map to the other (`FirstCohomologyIsCech`).

Cartan’s criterion (`CechAcyclicIsAcyclic`) turns Čech vanishing on all covers into sheaf cohomology vanishing. The induction uses a direct lifting argument on each short exact row of the Godement resolution. The differences of local lifts give a Čech 1-cocycle of the kernel. When this is a coboundary, subtracting the image of a primitive from the lifts makes them agree on overlaps, so they glue to a global lift.

Leray’s theorem (`LerayAcyclicCover`) identifies Čech cohomology on a cover with sheaf cohomology over U when the components of the overlaps have no positive cohomology. On sections of the cycle sheaves the Čech and Godement towers of connecting maps are both onto with the same kernel. They induce the isomorphism `leray_comparison`. Both naturality proofs evaluate classes on sections of the original sheaf in degree zero and of the cycle sheaves in positive degrees. Refinement acts on the Čech tower (`LerayComparisonRefinement`), while coefficient maps act on both towers (`LerayComparisonCoefficients`).

To read their exact statements and dependencies, run `xugo query family category/site/sheaf_cech_comparison`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SheafCechComparisonDef` | definition | The comparison from the first cohomology of a sheaf to its first Čech cohomology. |
| `FirstCohomologyIsCech` | theorem | The first cohomology of a sheaf is its first Čech cohomology, by a comparison natural in the sheaf that carries the connecting map of the long exact sequence to that of Čech cohomology. |
| `GodementFirstCechIsomorphism` | theorem | The comparison is an isomorphism from the first cohomology of the resolution over U to the first Čech cohomology at U, the map induced by the signed connecting map of the row 0 → F → G⁰ → Z¹ → 0. |
| `CechAcyclicIsAcyclic` | theorem | Cartan's criterion: a sheaf with no Čech cohomology in positive degrees on any covering family of any object has no cohomology in positive degrees. |
| `LerayComparisonDef` | definition | `leray_comparison(R, C, X, P, a, F, res, U, S, k)`: from the degree-k Čech cohomology of F on S to its degree-k cohomology over U: in degree 0 `godement_section_class` after a preimage (`inverse_on`) under `cech_section_class`, in degree k ≥ 1 the Godement tower after a preimage under the Čech tower, both read on the sections of Z^k over U through those classes. |
| `LerayAcyclicCover` | theorem | Leray's theorem: on a covering family of U whose overlaps, in a decomposition of each degree into components, carry no cohomology of the sheaf in positive degrees, the comparison is an isomorphism from Čech cohomology to the cohomology of the sheaf over U. |
| `LerayComparisonRefinement` | theorem | Between two covers satisfying Leray’s hypothesis, the finer comparison after refinement is the coarser comparison. |
| `LerayComparisonCoefficients` | theorem | On a cover satisfying Leray’s hypothesis for two sheaves, the comparison commutes with the maps induced by a sheaf morphism. |
| `LerayRefinementIsomorphism` | theorem | Refining a covering family of U by another, both with acyclic overlaps, is an isomorphism on Čech cohomology through which Leray's comparisons agree. |
| `GodementFirstComparisonRow` | theorem | Over conservative points a sheaf of modules, the degree-zero term of its Godement resolution and the degree-one cycles form a short exact sequence of sheaves 0 → F → G⁰ → Z¹ → 0. |
