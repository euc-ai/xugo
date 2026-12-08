# site — a coverage on a category with no fibre products asked, its presheaves and sheaves of sets and of modules, their maps, kernels and short exact sequences, and refinements of families of morphisms

A site here is a category with a coverage: for each object U a set `J(U)` of covering families, each a set of morphisms into U. The category is not asked to have fibre products. A covering family pulls back along a morphism only up to refinement, the identity covers, and a covering family composed with covering families of its members covers; so the covering families of one object are directed under refinement. The sites this is written for are of that kind: the finite separable extensions of a field inside a fixed algebraically closed field, and the étale charts of a curve inside its function field, where two objects have several composites and no single one is their product.

A presheaf is a set of sections over each object with a restriction along each morphism, all sections in one host type, as the sheaves of [presheaf](../../../topology/presheaf/README.md) are on the open sets of a space. The sheaf condition is the one of a coverage: a family of sections over the members of a covering family glues, uniquely, when its restrictions agree on every pair of morphisms from one object that the members carry to the same morphism. A presheaf of modules is a module record over each object with linear restrictions, and a sheaf of modules is one whose carriers are a sheaf of sets. A sequence of sheaves is short exact when it is left exact over every object and onto locally: a section of the quotient lifts over the members of some covering family. The open sets of a topological space with their open covers are a coverage, and its sheaves are the sheaves on the space (`SpaceCoverage`).

The Čech cohomology of these presheaves is [cech_complex](../cech/cech_complex/README.md) and the chapters under [cech](../cech/); their points and stalks are [site_points](../site_points/README.md).

For the exact statements, proof status and dependencies, run `xugo query family category/site/site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `CoverageDef` | definition | `coverage(C, J)`: covering families of morphisms into each object, holding the identity, pulling back along every morphism up to refinement, and composing. |
| `CoverageCategory`, `CoverageArrows` | clauses | Two clauses of a coverage: it lives on a category, and each member of a covering family of U is a morphism with target U. |
| `SitePresheafDef` | definition | `site_presheaf(C, F, res)`: a set of sections over each object, restricted along each morphism, functorially. |
| `SiteSheafDef` | definition | `site_sheaf(C, J, F, res)`: sections are determined by, and glue from, compatible restrictions to a covering family. |
| `ModuleSitePresheafDef` | structure | `module_site_presheaf(R, C, F, res)`: a module over each object on one host type, over a commutative ring, with linear restrictions. |
| `ModulePresheafRing`, `ModulePresheafSets`, `ModulePresheafModule`, `ModulePresheafLinear` | axioms | Its four clauses: the commutative ring, the presheaf of carriers, the module over each object, and the linear restrictions. |
| `ModulePresheafPullback` | theorem | A presheaf of modules on D pulled back along a functor Θ from C to D (the sections over U those over Θ(U), restricted along Θ(f)) is a presheaf of modules on C. |
| `ScalingSheafMap` | theorem | Multiplying every section by a scalar r is a map of a presheaf of modules to itself. |
| `RestrictedSheafMap` | theorem | A map of presheaves of modules restricts to sets of sections it carries into each other, once those sets are modules under the operations of F(U) and G(U) over each object and C is a category: S(U) inside F(U). |
| `ModuleSiteSheafDef` | definition | `module_site_sheaf(R, C, J, F, res)`: a presheaf of modules whose carriers are a sheaf of sets. |
| `SiteSheafMapDef` | structure | `site_sheaf_map(R, C, F, res, G, res', φ)`: a linear map over each object, commuting with the restrictions. |
| `SheafMapLinear`, `SheafMapNatural` | axioms | Its two clauses: linear over each object, and commuting with the restrictions. |
| `SiteSheafIsomorphismDef` | structure | `site_sheaf_isomorphism(R, C, F, res, G, res', φ)`: a map of presheaves of modules whose component over every object is an isomorphism of modules. |
| `SheafIsomorphismMap`, `SheafIsomorphismComponent` | axioms | Its two clauses: a map of presheaves, and an isomorphism of modules over each object. |
| `SiteShortExactDef` | definition | `site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)`: three sheaves and two maps, left exact over every object and onto locally. |
| `SectionwiseShortExact` | theorem | Sheaves of modules with maps of sheaves whose row over every object is short exact form a short exact sequence of sheaves. |
| `SiteSheafIsomorphismInverse` | theorem | The inverses of the components of an isomorphism of presheaves of modules are an isomorphism of presheaves back. |
| `SiteSheafMapIdentity` | theorem | The identity of a presheaf of modules, object by object, is a map of presheaves of modules. |
| `SiteSheafMapSections` | theorem | A map of presheaves of modules carries each section over an object to a section over the same object. |
| `SiteSheafMapThroughInjection` | theorem | Linear maps between two presheaves of modules that, followed by a map of presheaves injective at every object, form a map of presheaves are themselves a map of presheaves. |
| `ModuleSheafAlongIsomorphism` | theorem | Modules over the objects of a site with restrictions, carried by isomorphisms commuting with restriction onto a sheaf of modules, form a sheaf of modules. |
| `SiteShortExactReplaceKernel` | theorem | A short exact sequence of sheaves stays short exact when its kernel is replaced by an isomorphic sheaf, the inclusion composed with the isomorphism. |
| `KernelSheaf` | theorem | The kernel of a map of sheaves of modules, with the restrictions of the source, is a sheaf of modules. |
| `CoveringFamilyArrows` | theorem | The members of a covering family of U are morphisms with target U. |
| `ModuleSitePresheafInverseArrow` | theorem | Restriction of a module presheaf along an arrow with a two-sided inverse is an isomorphism of the modules of sections. |
| `SiteRefinementDef` | definition | `site_refinement(C, S, S', ρ)`: each member of S' factors through the member of S that ρ names, by the morphism ρ names. |
| `RefinementImage` | theorem | A functor one-to-one on morphisms carries a refinement of one family of morphisms by another to a refinement of their images. |
| `CommonCoverRefinement` | theorem | Two covering families of an object have a common covering refinement: the composites of one with the pullbacks of the other. |
| `SiteSheafMapCompose` | theorem | Maps of presheaves of modules compose: the composite is linear on each object and commutes with restriction. |
| `SheafOfSubmodules` | theorem | Submodules of the sections of a sheaf of modules that restriction keeps, with membership decided on a covering family, form a sheaf of modules. |
| `ScalarTorsionSheaf` | theorem | The sections of a sheaf of modules that a scalar kills form a sheaf of modules. |
