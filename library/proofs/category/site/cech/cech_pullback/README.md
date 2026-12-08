# cech_pullback — Čech cochains pulled back along a functor, and the faithful functors that lift tuples

Pulling a Čech cochain of a presheaf G on D back along Θ reads it at the image tuples: a cochain of the presheaf G∘Θ on S (`site_cech_pullback`), and a map of Čech complexes (`CechPullbackCochainMap`). Θ lifts tuples over an object U when every tuple of the image of a family of morphisms into U is the image of a tuple of the family, with any members Θ carries to its members. Along a faithful functor that lifts tuples, a cochain of G∘Θ restricts along the image of a morphism and takes one value on two tuples with the same members and the same image. So where Θ is one-to-one on S, pulling back is an isomorphism in every degree (`CechPullbackIsomorphism`). On any family into U it is a cochain homotopy equivalence (`CechPullbackHomotopyEquivalence`): Θ is one-to-one on a subfamily T with the image of S, where the isomorphism applies, and restriction from S to T followed by its inverse is homotopic to the identity by the prism of lifted tuples. Such a functor also carries a decomposition of the tuples of S to one of the image family's (`OverlapDecompositionImage`).

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/cech_pullback`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteCechPullbackDef` | definition | `site_cech_pullback(C, Θ, G, S, α, t)`: a cochain of a presheaf `G` on the image of `S` under a functor `Θ`, pulled back to a cochain on `S` of `U ↦ G(Θ.obj(U))`: its value at the image tuple, zero off the tuples. |
| `OverlapImageInjective` | theorem | Under a faithful functor one-to-one on S, two tuples of S of one degree over one object with one image are one. |
| `CechPullbackCochainMap` | theorem | Pulling Čech cochains back along a functor is a map of complexes, from the Čech complex of a presheaf of modules on the image family to that of the pulled-back presheaf on the family. |
| `OverlapDecompositionImage` | theorem | A faithful functor that lifts tuples over U and is one-to-one on a family of morphisms into U carries a decomposition of the family's tuples to a decomposition of the image family's tuples, by the images of its components. |
| `CechPullbackIsomorphism` | theorem | Along a faithful functor that lifts tuples over U and is one-to-one on a family into U, pulling Čech cochains back is an isomorphism in every degree. |
| `CechPullbackHomotopyEquivalence` | theorem | Along a faithful functor that lifts tuples over U, on any family into U, pulling Čech cochains back is a cochain homotopy equivalence, so an isomorphism on cohomology in every degree. |
