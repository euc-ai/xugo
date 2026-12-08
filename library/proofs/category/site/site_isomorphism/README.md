# site_isomorphism — what an isomorphism of sites carries: its coverage, presheaves and sheaves of modules, their maps and short exact sequences, and points

Isomorphisms of sites and the transport of a presheaf of modules along one.

An isomorphism of sites is an isomorphism of categories that carries the covering families of each object onto those of its image; a transport of presheaves of modules over it is an isomorphism of the modules of sections over each object onto those over its image, commuting with the restrictions. Everything a site holds is carried across: the target's covering families are a coverage, the inverse maps are an isomorphism of sites back, two isomorphisms compose, and the target presheaf is a presheaf, a sheaf, and a map or a short exact sequence of them when its source is.

A point of a site carried along an isomorphism of sites by bijections of its lifts natural in the morphisms is a point of the target site; so a family of points transported to a second family makes the second a family of points, conservative when the first is.

For the exact statements, proof status and dependencies, run `xugo query family category/site/site_isomorphism`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `IsomorphismOfSitesDef` | structure | `isomorphism_of_sites(C, J, C', J', Θ)`: an isomorphism of categories carrying the covering families of each object onto those of its image. |
| `IsomorphismOfSitesCategories`, `IsomorphismOfSitesCovers` | axioms | Its two clauses: the isomorphism of categories, and the covering families of the image of U are the images of those of U. |
| `SiteTransportDef` | structure | `site_transport(R, C, J, F, res, C', J', F', res', Θ, θ)`: an isomorphism of sites Θ and over it an isomorphism of presheaves of modules θ from F to F': isomorphisms of the sections over each object onto those over its image, commuting with the restrictions. |
| `SiteTransportSites`, `SiteTransportSections`, `SiteTransportNatural` | axioms | Its three clauses: the isomorphism of sites, the isomorphisms of sections, and their commuting with the restrictions. |
| `SitePointsTransportDef` | structure | `site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)`: β carries the indices of one family of points one-to-one onto those of the other, and for each index μ(i) is a natural isomorphism of the point i with the point β(i) along Θ: its component μ(i, W) carries the lifts of i to an object W bijectively onto the lifts of β(i) to the image of W, commuting with pushing lifts forward (`points_transport.go`). |
| `SitePointsTransportIndices`, `SitePointsTransportIndicesOnto`, `SitePointsTransportLifts`, `SitePointsTransportNatural` | axioms | Its four clauses. |
| `SitePointsTransportInverse` | theorem | Along the inverse of an isomorphism of categories, the inverse bijection of the indices and the inverses of the components, at the preimage of each object, are a transport of the points back. |
| `SitePointsTransportRoundTrip` | theorem | A transport of points followed by its inverse, in either order, is the identity on the indices and on the lifts. |
| `SitePointsTransportCompose` | theorem | Two transports of points compose along the composite functor, the components composed object by object. |
| `SitePointAlongIsomorphism` | theorem | A point carried along an isomorphism of sites by bijections of its lifts, natural in the morphisms, is a point of the target site (`isomorphism_transport.go`). |
| `SitePointsTransportPoints` | theorem | Along a transport of points, the indices of the target family name points of the target site. |
| `SitePointsTransportConservative` | theorem | A transport of a conservative family of points is conservative. |
| `IsomorphismOfSitesCoverImages` | theorem | Under an isomorphism of sites on a coverage a covering family of an object consists of morphisms and is carried to a covering family of its image, and every covering family of the image is the image of one. |
| `IsomorphismOfSitesCoverage` | theorem | A site isomorphic to one with a coverage has a coverage. |
| `IsomorphismOfSitesInverse` | theorem | The inverse maps of an isomorphism of sites on a coverage are an isomorphism of sites back. |
| `IsomorphismOfSitesCompose` | theorem | Two isomorphisms of sites on a coverage compose. |
| `TransportSiteInverse` | theorem | The inverse of a transport of a presheaf of modules on a coverage is a transport back, over the inverse isomorphism of sites. |
| `TransportSiteCompose` | theorem | Two transports compose, over the composite isomorphism of sites, by the composites of the isomorphisms of sections. |
| `TransportRoundTrip` | theorem | A transport followed by its inverse, in either order, is the identity on objects, morphisms and sections. |
| `TransportTargetPresheaf` | theorem | The target of a transport of a presheaf of modules is a presheaf of modules. |
| `TransportTargetSheaf` | theorem | The target of a transport of a sheaf of modules on a coverage is a sheaf of modules. |
| `TransportSheafMap` | theorem | A map of presheaves of modules carried along two transports over one isomorphism of sites is a map of presheaves. |
| `TransportShortExact` | theorem | A short exact sequence of sheaves on a coverage, carried term by term along transports that commute with its maps, is short exact. |
