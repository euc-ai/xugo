# acyclic_resolution — the comparison of the cohomology of an acyclic resolution of a sheaf with its Godement cohomology

Sheaf cohomology is defined by one resolution, Godement's, but computed by any resolution whose terms are acyclic: the cohomology of its complex of sections over an object is the cohomology of the sheaf there. This chapter names the map that says so. A resolution is a sheaf of cochain complexes E with an augmentation of F into the cocycles of degree 0; its rows 0 → Z^j → E^j → Z^(j+1) → 0 are short exact sequences of sheaves when the cocycles are locally coboundaries, Godement's functor turns them into short exact sequences of complexes over the object, and the connecting maps down that tower carry the sections of the cocycle sheaf of degree k to the degree-k cohomology of F. The map is fixed, not only shown to exist, so two resolutions related by a map, and one resolution over two objects, give commuting squares. Sheaves of cochain complexes, their maps and resolutions are structures of [site](../site/README.md) (`site_sheaf_complex`, `site_sheaf_complex_map`, `site_resolution`); a map of resolutions, `site_resolution_map`, is this chapter's structure, read clause by clause through its axioms.

The naturality proof treats the augmentation in degree zero and the two maps of connecting towers in positive degrees. Its supporting sections construct the map of cocycle sheaves and the two tower maps, one for a change of resolution and one for restriction.

For the exact statements, proof status and dependencies, run `xugo query family category/site/acyclic_resolution`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteResolutionMapDef` | structure | `site_resolution_map(R, C, F, res, E, r, ε, F', res', E', r', ε', φ, e)`: e is a map from the resolution E of F to the resolution E' of F' over the map of sheaves φ. |
| `ResolutionMapOverSheafMap`, `ResolutionMapComplexMap`, `ResolutionMapAugmentation` | axioms | Its three clauses: φ a map of sheaves, e a map of the sheaves of complexes, and e carrying the first augmentation to the second along φ. |
| `ResolutionMapIdentity` | theorem | The identity of a resolution is a map of resolutions over the identity of the sheaf. |
| `SheafResolutionComparisonDef` | definition | `sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, k)`: from the degree-k cohomology of the sections of E over U to the Godement cohomology of F there. |
| `ResolutionMapComparison` | theorem | Read at a resolution E of F: a map of resolutions from E to a second resolution of F, over the identity of F, carries the comparison of E to that of the second. It is the first resolution's law: the right side is E's comparison and c a class of E's cohomology, while a law of site_resolution_map could not pin its map of sheaves to the identity. |
| `ResolutionKernelRows` | theorem | The cocycle and term sheaves of a resolution form short exact rows. At the foot the augmentation identifies the first kernel with F. |
| `ResolutionGodementRows` | theorem | Over an object, the Godement complexes of these rows form a short exact tower starting at the Godement complex of F. |
| `ResolutionComparisonZeroValue` | theorem | The degree-zero evaluation reads the inverse augmentation on a class: the comparison sends the class of an augmented section to the Godement class of that section. |
| `ResolutionZeroClassSection` | theorem | Every degree-zero resolution class is represented by the augmentation of a section. |
| `ResolutionComparisonPositiveValue` | theorem | In positive degree the comparison evaluates the connecting tower on any cocycle representative. |
| `AcyclicResolutionComparison` | theorem | For a resolution of F by a sheaf of cochain complexes with locally exact rows, whose terms have no cohomology in positive degrees over U, the comparison is an isomorphism from the cohomology of its sections over U to the cohomology of F there. |
| `AcyclicResolutionComparisonNaturality` | theorem | The comparison commutes with maps of resolutions over maps of sheaves and with restrictions along morphisms into U. The degree-zero identification uses the augmentation, and the higher-degree identifications use maps of connecting towers. |
| `AcyclicResolutionVanishing` | theorem | The one-step case: a sheaf with a short exact sequence 0 → F → K → Q → 0 where, over an object, K has no cohomology from degree two on and Q none in positive degrees, has no cohomology there in degrees two and above. |
