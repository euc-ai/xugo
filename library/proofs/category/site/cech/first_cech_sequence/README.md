# first_cech_sequence — the exact sequence from the sections to the first Čech cohomology of a short exact sequence of sheaves, and its connecting map

A short exact sequence of sheaves gives the exact sequence from the sections to the first cohomology of the three sheaves (`CechFirstSequence`), which needs no decomposition and stops at the first cohomology of the quotient.

The exact sequence of first Čech cohomology of a short exact sequence 0 → F' → F → F'' → 0 of sheaves of modules over an object U. Degreewise the Čech cochains form a left exact sequence, and a cochain of F that p kills comes from F'. A section s of F'' lifts locally: on some covering family a 0-cochain b of F maps to the augmentation of s, and d(b) comes from a 1-cocycle c of F', whose class δ(s) does not depend on the choices. The sequence F'(U) → F(U) → F''(U) → Ȟ¹(F') → Ȟ¹(F) → Ȟ¹(F'') is exact, δ is linear, and the sequence is natural in maps of short exact sequences.

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/first_cech_sequence`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteConnectingMapDef` | definition | `site_connecting_map(R, C, J, F', res', F, res, F'', res'', i, p, U, s)`: the class of a cocycle of the kernel whose image is the coboundary of a local lift of s. |
| `CechFirstSequence` | theorem | A short exact sequence of sheaves on a coverage gives the exact sequence from the sections of the quotient through the first cohomology of the three sheaves, with a connecting map natural in the sequence. |
| `CechTermKernelPreimage` | theorem | For a short exact sequence of sheaves, a Čech cochain of the middle sheaf killed by the quotient map comes from the kernel. |
| `CechCoefficientSquare` | theorem | A commuting square of maps of presheaves gives a commuting square of Čech cochain maps. |
| `CechLiftConnectingCocycle` | theorem | A 0-cochain lifting the restrictions of a section of the quotient of a short exact sequence has a coboundary that is the image of a 1-cocycle of the kernel. |
| `CechEqualProjectionsDifference` | theorem | Two cochains of the middle term with one image in the quotient differ by the image of a cochain of the kernel. |
| `CechConnectingOntoKernel` | theorem | When the middle term has no first Čech cohomology at U, the connecting map is linear and onto the first Čech cohomology of the kernel, with kernel the image of the middle sections. |
| `CechConnectingWitnessExists` | theorem | A section of the quotient has a connecting witness: on a covering family, a lift to the middle sheaf and a 1-cocycle of the kernel mapping to its coboundary. |
| `CechFirstVanishingSectionsOnto` | theorem | For a short exact sequence of sheaves, if first Čech cohomology of the kernel vanishes on each cover of U, the projection is onto on sections over U. |
| `CechConnectingWitnessValue` | theorem | The connecting map sends a section of the quotient to the class of the cocycle of any of its connecting witnesses. |
