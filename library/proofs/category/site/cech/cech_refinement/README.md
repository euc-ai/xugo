# cech_refinement — the map of Čech complexes a refinement induces, the prism homotopy between two refinements, and injectivity on first cohomology for a sheaf

A refinement pulls cochains back, two refinements give homotopic maps, and for a sheaf the map on first cohomology is injective (`CechRefinement`).

The map of Čech complexes a refinement induces. A refinement ρ of S by S' sends a tuple of S' to the tuple of S whose entries are the chosen factorizations: the object it lives over does not change, and refining commutes with deleting an entry and with pulling back. Reading a cochain at the refined tuples is therefore linear and commutes with every coface, so it is a cochain map; the prism makes any two refinements homotopic, and on first cohomology a covering refinement is injective.

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/cech_refinement`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `OverlapRefineDef` | definition | `overlap_refine(C, ρ, t)`: a tuple of the refining family read as a tuple of the refined one. |
| `SiteCechRefinementDef` | definition | `site_cech_refinement(C, F, S', ρ, α, t)`: the pullback of a cochain along a refinement. |
| `OverlapRefineTuple` | theorem | A tuple of S read through a refinement of T by S is a tuple of T of the same degree, over the same object. |
| `OverlapRefineIdentity` | theorem | The identity refinement, each member refined by the identity of its source, reads every tuple as itself. |
| `OverlapRefineCompose` | theorem | Reading a tuple through two refinements in turn is reading it through the composite refinement. |
| `OverlapRefineDelete` | theorem | In positive degree, reading a tuple through a refinement commutes with deleting a face. |
| `OverlapRefinePull` | theorem | Reading a tuple through a refinement commutes with pulling it back along a morphism into its object. |
| `CechReadingLinear` | theorem | Reading cochains at a map φ of tuples is linear when the reading lands in the cochains and φ carries a tuple of degree n of S' to a tuple of degree m of S over an object with the same sections. |
| `CechRefinementAtDegree` | theorem | On a cochain of degree n the refinement map reads it at the refined tuple of each tuple of degree n, and is zero elsewhere. |
| `CechRefinementTerms` | theorem | The refinement map carries a cochain of degree n of S to a cochain of degree n of the refining family S'. |
| `CechRefinementLinear` | theorem | In every degree the refinement map is linear. |
| `CechRefinementCochainMap` | theorem | Refinement is a map of Čech complexes. |
| `CechRefinementDifferential` | theorem | The refinement map commutes with the Čech differentials, one square of the cochain map. |
| `OverlapImageRefineCollapse` | theorem | Under a functor that sends each member and the member a refinement names for it to one morphism, and the refining morphism to an identity, reading a tuple through the refinement does not change its image. |
| `CechIdentityRefinement` | theorem | The identity refinement refines a family by itself, and pulling back along it is the identity on cochains of every degree. |
| `CechRefinementCompose` | theorem | Refinements compose, and pulling back along the composite is pulling back along each in turn. |
| `CechRefinementEquivalence` | theorem | Two families of morphisms that refine each other have homotopy-equivalent Čech complexes, the pullbacks along the two refinements inverse up to homotopy. |
| `CechRefinement` | theorem | A refinement induces a map of Čech complexes, two refinements give homotopic maps (through the alternating sum of the faces of the prism, `cochain_complex.CofaceCochainHomotopy`), and for a sheaf the map on first cohomology is injective when the refining family covers U and the members of the refined one are morphisms into U. |
| `CechRefinementFirstInjective` | theorem | On first Čech cohomology of a sheaf, the map of a refinement S' of S is injective when S' covers U and every member of S is a morphism into U. |
| `RefinementPrismTupleMembers` | theorem | The members of the i-th prism tuple of t are the members of t read through τ up to i, and from there on the members of t read through ρ, one index back. |
| `RefinementPrismEndFaces` | theorem | Deleting the first entry of the first prism tuple gives t refined by ρ, deleting the last entry of the last gives t refined by τ. |
| `RefinementPrismAdjacentFaces` | theorem | The i-th and (i + 1)-th prism tuples agree once their entry i + 1 is deleted. |
| `RefinementPrismOuterFaces` | theorem | Deleting entry j of the i-th prism tuple of a tuple of degree n + 1 is the (i − 1)-th prism tuple of the face j when j < i, and the i-th prism tuple of the face j − 1 when i + 1 < j. |
| `RefinementPrismOverlap` | theorem | A prism tuple of a tuple of degree n of S' is a tuple of degree n + 1 of S over the same object. |
| `RefinementPrismPull` | theorem | Taking a prism tuple commutes with pulling back. |
| `RefinementPrismTupleDef` | definition | `refinement_prism_tuple(C, ρ, τ, i, t)`: the i-th prism tuple over a tuple t of degree n, of degree n + 1: carrier's concatenation at the cut i + 1 of the entries of t refined by τ and the entries of t from i on refined by ρ. |
| `CechRefinementZeroFromSections` | theorem | A family u of sections over the members of S defines a 0-cochain, whose value at the leg (f, g) is u(f) restricted along g. |
