# field_etale_cohomology — the cohomology of the étale site of a field: the Galois group acting on the stalks, the cohomology of a sheaf as the Galois cohomology of its stalk, and the multiplicative group, with Hilbert 90 and its acyclicity over a quasi-algebraically closed field

In every degree the cohomology of a sheaf over an object E, taken along the point by [sheaf_cohomology](../../../category/site/sheaf_cohomology/README.md), is the Galois cohomology of E with values in the stalk of the sheaf (`FieldSiteCohomology`). An automorphism σ of the separable closure of E over E moves a lift x to σ ∘ x (`field_etale_lift_action`), naturally in the object, so the Galois group acts on every stalk by moving the lift of each germ, site's `site_stalk_action(field_etale_lift_action)`. The action is discrete: a germ is the germ of a section over a finite Galois extension L of E, and the germs of the sections over L are exactly those the automorphisms fixing L fix, by Galois descent (`fieldEtaleStalkInvariantModule`). In degree zero both cohomologies are the sections over E. In positive degrees the proof shifts dimension along the Godement resolution: a short exact sequence of sheaves gives one of the Godement complexes and, through the stalks, one of Galois cochain complexes ([galois_cohomology](../../../algebra/field/galois_cohomology/README.md)'s `GaloisCochainsShortExact`), and the terms of the resolution are acyclic in both theories. For the Galois side a term is Čech-acyclic; at each finite Galois level L the Čech complex of the cover of E by L is the cochain complex of Gal(L/E) on the sections over L (`GaloisCoverCechComplex`), which the germ map at the inclusion of L and restriction to L identify with the level galois_cohomology's `GaloisCohomologyVanishesFromLevels` asks about.

To read their exact statements and dependencies, run `xugo query family scheme/etale/field_etale_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `FieldEtaleLiftActionDef` | definition | An automorphism of M moves a lift x of an object to the composite with x, normalized on the object. |
| `FieldUnitsSheaf` | theorem | The multiplicative groups of the objects, as modules over the integers restricted along the maps of morphisms, are a sheaf of modules on the site. |
| `FieldSiteCohomology` | theorem | The cohomology of a sheaf on the site over an object E is the Galois cohomology of E with values in the stalk of the sheaf at the point of the site. |
| `FieldUnitsStalk` | theorem | Evaluation of germs is an isomorphism of modules over the integers from the stalk of the units onto the units of the separable closure, moving with every permutation. |
| `FieldUnitsAcyclic` | theorem | Over a quasi-algebraically closed field the units on its étale site have no Čech cohomology in positive degrees. |
| `FieldUnitsFirstVanishing` | theorem | Hilbert's Theorem 90 on the field site: every Čech 1-cocycle of the units on a covering family is a coboundary. |
