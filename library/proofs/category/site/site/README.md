# site — a coverage on a category with no fibre products asked, its presheaves and sheaves of sets and of modules, their maps, kernels and short exact sequences, and refinements of families of morphisms, sheaves of cochain complexes and resolutions by them

A site here is a category with a coverage: for each object U a set `J(U)` of covering families, each a set of morphisms into U. The category is not asked to have fibre products. A covering family pulls back along a morphism only up to refinement, the identity covers, and a covering family composed with covering families of its members covers; so the covering families of one object are directed under refinement. The sites this is written for are of that kind: the finite separable extensions of a field inside a fixed algebraically closed field, and the étale charts of a curve inside its function field, where two objects have several composites and no single one is their product. A sheaf of cochain complexes is a cochain complex over each object whose degrees are sheaves of modules and whose differentials are maps of sheaves, all on one host type; a resolution of a sheaf of modules F by one is an isomorphism of F onto its sheaf of 0-cocycles with every cocycle of positive degree a coboundary on the members of a covering family.

A presheaf is a set of sections over each object with a restriction along each morphism, all sections in one host type, as the sheaves of [presheaf](../../../topology/presheaf/README.md) are on the open sets of a space. The sheaf condition is the one of a coverage: a family of sections over the members of a covering family glues, uniquely, when its restrictions agree on every pair of morphisms from one object that the members carry to the same morphism. A presheaf of modules is a module record over each object with linear restrictions, and a sheaf of modules is one whose carriers are a sheaf of sets. A sequence of sheaves is short exact when it is left exact over every object and onto locally: a section of the quotient lifts over the members of some covering family. The open sets of a topological space with their open covers are a coverage, and its sheaves are the sheaves on the space (`SpaceCoverage`).

The Čech cohomology of these presheaves is [cech_complex](../cech/cech_complex/README.md) and the chapters under [cech](../cech/); their points and stalks are [site_points](../site_points/README.md).

For the exact statements, proof status and dependencies, run `xugo query family category/site/site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `CoverageDef` | definition | `coverage(C, J)`: covering families of morphisms into each object, holding the identity, pulling back along every morphism up to refinement, and composing. |
| `CoverageCategory`, `CoverageArrows`, `CoverageIdentity`, `CoveragePullback`, `CoverageCompose` | clauses | Its five clauses: it lives on a category, each member of a covering family of U is a morphism with target U, the identity of U covers U, a covering family of U pulls back along a morphism into U up to refinement, and the composites of a covering family with covering families of its members cover. |
| `SitePresheafDef` | structure | `site_presheaf(C, F, res)`: a set of sections over each object, restricted along each morphism, functorially. |
| `PresheafCategory`, `PresheafRestricts`, `PresheafIdentity`, `PresheafCompose` | axioms | Its four clauses: the category, restriction carrying sections over the target to sections over the source, restriction along an identity fixing each section, and restriction along a composite in two steps. |
| `SiteSheafDef` | definition | `site_sheaf(C, J, F, res)`: sections are determined by, and glue from, compatible restrictions to a covering family. |
| `SheafPresheaf`, `SheafSeparated`, `SheafGlues` | clauses | Three clauses of a sheaf of sets: it is a presheaf, two sections agreeing on every member of a covering family are equal, and a compatible family over a covering family glues. |
| `ModuleSitePresheafDef` | structure | `module_site_presheaf(R, C, F, res)`: a module over each object on one host type, over a commutative ring, with linear restrictions. |
| `ModulePresheafRing`, `ModulePresheafSets`, `ModulePresheafModule`, `ModulePresheafLinear` | axioms | Its four clauses: the commutative ring, the presheaf of carriers, the module over each object, and the linear restrictions. |
| `ModulePresheafPullback` | theorem | A presheaf of modules on D pulled back along a functor Θ from C to D (the sections over U those over Θ(U), restricted along Θ(f)) is a presheaf of modules on C. |
| `ScalingSheafMap` | theorem | Multiplying every section by a scalar r is a map of a presheaf of modules to itself. |
| `RestrictedSheafMap` | theorem | A map of presheaves of modules restricts to sets of sections it carries into each other, once those sets are modules under the operations of F(U) and G(U) over each object and C is a category: S(U) inside F(U). |
| `ModuleSiteSheafDef` | definition | `module_site_sheaf(R, C, J, F, res)`: a presheaf of modules whose carriers are a sheaf of sets. |
| `ModuleSheafPresheaf`, `ModuleSheafSets` | clauses | A sheaf of modules is a presheaf of modules, and its carriers are a sheaf of sets. |
| `SiteSheafMapDef` | structure | `site_sheaf_map(R, C, F, res, G, res', φ)`: a linear map over each object, commuting with the restrictions. |
| `SheafMapLinear`, `SheafMapNatural` | axioms | Its two clauses: linear over each object, and commuting with the restrictions. |
| `SiteSheafIsomorphismDef` | structure | `site_sheaf_isomorphism(R, C, F, res, G, res', φ)`: a map of presheaves of modules whose component over every object is an isomorphism of modules. |
| `SheafIsomorphismMap`, `SheafIsomorphismComponent` | axioms | Its two clauses: a map of presheaves, and an isomorphism of modules over each object. |
| `SiteShortExactDef` | definition | `site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)`: three sheaves and two maps, left exact over every object and onto locally. |
| `ShortExactSubSheaf`, `ShortExactSheaf`, `ShortExactQuotientSheaf`, `ShortExactInclusion`, `ShortExactProjection`, `ShortExactAtObjects`, `ShortExactLocallyOnto` | clauses | Its seven clauses: the three sheaves of modules, the two maps of presheaves, injectivity and exactness at the middle over each object, and the lift of a section of the quotient over some covering family. |
| `SectionwiseShortExact` | theorem | Sheaves of modules with maps of sheaves whose row over every object is short exact form a short exact sequence of sheaves. |
| `SiteSheafIsomorphismInverse` | theorem | The inverses of the components of an isomorphism of presheaves of modules are an isomorphism of presheaves back. |
| `SiteSheafMapIdentity` | theorem | The identity of a presheaf of modules is a map of presheaves of modules: SiteSheafMapIdentityOnModules where the modules form a presheaf. |
| `SiteSheafMapIdentityOnModules` | theorem | The identity of a module over each object is a map of presheaves of modules under any one restriction on both sides; neither linear restrictions nor a presheaf is asked. |
| `SiteSheafComplexDef` | structure | `site_sheaf_complex(R, C, J, E, r)`: E, with restriction r(j) in each degree, is a sheaf of cochain complexes on the site; the modules and the linearity of d are asked both of each complex and of each degree's sheaf. |
| `SheafComplexCochainComplex`, `SheafComplexTermSheaf`, `SheafComplexDifferentialMap` | axioms | Its three clauses: a cochain complex over each object, a sheaf of modules in each degree, and the differential in each degree a map of sheaves. |
| `SheafComplexRestrictionCochainMap` | theorem | The degreewise restrictions of a sheaf of complexes form a cochain map on its sections. |
| `SiteSheafComplexMapDef` | structure | `site_sheaf_complex_map(R, C, E, r, E', r', e)`: in each degree a map of sheaves, and over each object a cochain map; neither side is asked to be a sheaf of complexes. |
| `SheafComplexMapTermMap`, `SheafComplexMapCochainMap` | axioms | Its two clauses: a map of sheaves in each degree, a cochain map over each object. |
| `SheafComplexMapOfCochainMaps` | theorem | Cochain maps over each object that commute with the restrictions are a map of sheaves of cochain complexes. |
| `SiteResolutionDef` | structure | `site_resolution(R, C, J, F, res, E, r, ε)`: a sheaf of cochain complexes E with ε an isomorphism of F onto its 0-cocycles, locally exact in positive degrees; F is asked to be neither a sheaf nor a presheaf of modules. |
| `ResolutionComplex`, `ResolutionAugmentation`, `ResolutionLocallyExact` | axioms | Its three clauses: a sheaf of cochain complexes, the augmentation an isomorphism onto the 0-cocycles, and a cocycle of positive degree a coboundary on the members of a covering family. |
| `SiteLocallyExactDef` | definition | `site_locally_exact(C, J, E, r)`: every cocycle of positive degree of E over an object is a coboundary on the members of a covering family of it. |
| `SiteResolutionLocallyExact` | theorem | A resolution is a sheaf of cochain complexes with the augmentation an isomorphism onto the 0-cocycles that is `site_locally_exact`: the third clause of `site_resolution` is the predicate. |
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
