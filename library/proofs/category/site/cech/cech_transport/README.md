# cech_transport — Čech cochains and first Čech cohomology carried along an isomorphism of sites

An isomorphism of sites carrying one presheaf to another carries first cohomology along (`CechTransport`).

Čech cochains carried along a transport. On the tuples of the image family the transported cochain of α is θ of α at the preimage tuple, over the preimage's object; off them it is zero. It is a cochain of the image family, it is determined by its values at the images of tuples, and in every degree it is linear: into the product over all tuples it is the family of θ after evaluation at the preimage (function_module.IndexedFamilyHom). Since the image of a tuple commutes with deleting an entry, the transport commutes with every coface and so is a cochain map (cochain_complex.CofaceCochainMap). It commutes with maps of coefficients, refinements and the augmentation, and two transports compose.

First Čech cohomology carried along a transport. The class of a cocycle c on a covering family S of U goes to the class of its transported cocycle on the image of S, a covering family of the image of U; compatible cocycles go to compatible ones, because the transport commutes with refinements and is a cochain map. The class map is linear, transporting along a composite is the composite of the two class maps, and with the inverse transport it is a two-sided inverse, so it is an isomorphism. It commutes with the maps a map of coefficients induces and with the connecting maps, and an automorphism of the site with a natural transformation from the identity, the identity at U, along which ψ is undone by restriction, fixes every class: the image of a covering family refines the family along the components of the transformation, and refining the transported cocycle gives the cocycle back.

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/cech_transport`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteFirstCohomologyTransportDef` | definition | `site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ)`: the class, in the target site, of the images of the representatives of a class. |
| `TransportTargetDecomposableCoverage` | theorem | A site isomorphic to one with a decomposable coverage has a decomposable coverage: the image of a decomposition of the tuples of a covering family decomposes the tuples of its image. |
| `CechTransport` | theorem | A transport of a presheaf of modules along an isomorphism of sites (`site_isomorphism.SiteTransportDef`) induces an isomorphism of first cohomology, compatible with composing transports, with the maps that maps of presheaves induce and with connecting maps (the target's maps and sequences are so by transport), and it is the identity for an automorphism with a natural transformation from the identity, the identity at U, along which restriction undoes the presheaf isomorphism. |
