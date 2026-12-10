# cech_complex — the tuples of a family of morphisms of a site without fibre products, and the Čech complex of a presheaf of modules on them

On a space the overlap of two members of a cover is their intersection. On a site of [site](../../site/README.md) there may be no fibre product to play that part, so the overlap is taken as what a fibre product would represent: a tuple of degree p of a family S is a morphism from one object W into the source of each of p + 1 members of S, with one composite. A Čech cochain of degree p assigns to every tuple a section over its object W, compatibly with composing the tuple with a morphism into W, and the differential is the alternating sum over the faces of a tuple. All tuples, and so the cochains of all degrees, live in one host type, as in the Čech complex of [cech_cohomology](../../../../topology/cech_cohomology/README.md) on a space; the complex is a complex_ops record of [chain_complex](../../../../algebra/module/chain_complex/README.md) and its cohomology is [cochain_complex](../../../../algebra/module/cochain_complex/README.md)'s.

A decomposition of the tuples of degree p is a set of components through exactly one of which every tuple factors, by exactly one morphism: the presheaf of tuples is then a coproduct of representables, and the cochains are the product of the sections over the components (`SiteCechComplex`). Where fibre products exist the tuples of projections are the components. In the site of finite separable extensions of a field the components of the overlaps of a Galois extension with itself are indexed by tuples of elements of the Galois group, and the Čech complex is the complex of group cochains. The complex itself reads no choice of components; a decomposition is what makes a short exact sequence of presheaves give a short exact sequence of Čech complexes (`CechPresheafShortExact`), and what makes a presheaf of functions on the points of a covering acyclic (`PointedPresheafCechAcyclic`). A coverage every covering family of which has decompositions in every degree is a `decomposable_coverage`.

A functor Θ from C to D carries a tuple of a family S to a tuple of the image family, each morphism mapped by Θ, over the image of the tuple's object (`FunctorOverlapTuples`).

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/cech_complex`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `OverlapTuplesDef` | definition | `overlap_tuples(C, S, p)`: the degree p and a sequence of pairs of a member of S and a morphism into its source, the morphisms from one object and with one composite. |
| `OverlapSourceDef` | definition | `overlap_source(C, t)`: the object a tuple lives over. |
| `OverlapPullDef` | definition | `overlap_pull(C, t, h)`: a tuple composed with a morphism into its object. |
| `OverlapDeleteDef` | definition | `overlap_delete(t, i)`: a tuple with its i-th entry deleted (carrier's `tuple_delete`, cut to the lower degree by `tuple_take`), a face. |
| `OverlapDecompositionDef` | definition | `overlap_decomposition(C, S, p, N)`: every tuple of degree p factors through exactly one component of N, by exactly one morphism. |
| `DecomposableCoverageDef` | definition | `decomposable_coverage(C, J)`: a coverage whose covering families have a decomposition in every degree. |
| `DecomposableCoverageCoverage` | clause | A decomposable coverage is a coverage. |
| `SiteCechTermsDef` | definition | `site_cech_terms(C, F, res, S, p)`: the families of sections over the tuples of degree p compatible with composition, zero off those tuples. |
| `SiteCechDifferentialDef` | definition | `site_cech_differential(R, C, F, S, n, α, t)`: the alternating sum of a cochain over the faces of a tuple of degree n + 1. |
| `SiteCechComplexDef` | definition | `site_cech_complex(R, C, F, res, S)`: one complex record holding every degree, with coordinatewise operations. |
| `SiteCechMapDef` | definition | `site_cech_map(C, G, S, φ, α, t)`: the cochain of the target presheaf a map of presheaves makes of a cochain. |
| `SiteCechAugmentationDef` | definition | `site_cech_augmentation(C, F, res, S, s, t)`: the 0-cochain of the restrictions of a section over U. |
| `OverlapImageDef` | definition | `overlap_image(Θ, t)`: the image of a tuple under a functor between two categories, both morphisms of each entry mapped by `Θ.map`. |
| `FunctorOverlapTuples` | theorem | A functor carries a tuple of a family to a tuple of the image family of the same degree, over the image of the tuple's object. |
| `OverlapImagePull` | theorem | The image under a functor of a tuple pulled back along h is the image tuple pulled back along the image of h. |
| `OverlapImageDelete` | theorem | Deleting an entry of a tuple of positive degree commutes with taking its image under a functor. |
| `OverlapImageEntry` | theorem | An entry of a tuple up to its degree is mapped by Θ in the image tuple. |
| `OverlapImageByEntries` | theorem | A tuple of the second category of degree p is the image of a pair recording p exactly when the functor carries each entry of the pair to the corresponding entry. |
| `OverlapSourceObject` | theorem | The source of every valid overlap tuple is an object of the category. |
| `InOverlapTuples` | theorem | A pair is a tuple of degree p exactly when it records p, pairs members of S with morphisms into their sources from one object with one composite, and is junk past p. |
| `OverlapPullIdentity` | theorem | Pulling a tuple back along the identity of its object leaves it unchanged. |
| `OverlapPullCompose` | theorem | Pulling a tuple back twice is pulling it back along the composite. |
| `OverlapPullIff` | theorem | A tuple is the pullback of another of the same degree along k exactly when they have the same members and its legs are the other's composed with k. |
| `ZeroOverlapTuple` | theorem | One family member with an arrow into its source gives a tuple of degree zero. |
| `OneOverlapTuple` | theorem | Two family members with arrows of equal source and equal composite give a tuple of degree one. |
| `OverlapPullTuple` | theorem | Pulling a tuple back along a morphism into its object gives a tuple of the same degree over the morphism's source. |
| `OverlapTuplesPresheaf` | theorem | The tuples of one degree form a presheaf on the category, restricted by pulling back. |
| `OverlapDecompositionCriterion` | theorem | A class of tuples into which every tuple factors, uniquely, and whose members reached from one tuple are linked by a factor, gives a decomposition: one member for each class, chosen by ε. |
| `InSiteCechTerms` | theorem | A function on the tuples is a cochain of degree n exactly when it takes sections over the tuples of degree n, is zero off them, and commutes with pulling back. |
| `CechDegreeSubmodule` | theorem | The cochains of one degree are a submodule of the product of the section modules over all tuples. |
| `OverlapDeleteTwice` | theorem | Deleting the later entry and then the earlier one gives the same tuple as deleting the earlier entry and then the shifted later one. |
| `OverlapDeletePull` | theorem | In positive degree, precomposing a tuple commutes with deleting a face. |
| `OverlapFaceTuple` | theorem | Deleting an entry of a tuple of degree n + 1 gives a tuple of degree n over the same object. |
| `SiteCechAmbientModule` | theorem | The product of section modules over all valid tuples is a module over the coefficient ring. |
| `SiteCechDegreeModule` | theorem | The module record in each degree restricts the ambient operations to the natural cochains of that degree. |
| `CechComponentsDetermine` | theorem | Two cochains agreeing on the components of a decomposition agree everywhere. |
| `CechComponentsLift` | theorem | A family on the components extends to all tuples by restriction along their unique factorizations, with prescribed values outside the degree. |
| `CechExtendComponentValues` | theorem | Values at the components of a decomposition, natural in the object each component lives over, extend to a cochain. |
| `CechMapLiftComponents` | theorem | Through a map of presheaves, a cochain whose values at the components lift lifts to a cochain. |
| `SiteCechComplexTerms` | theorem | The terms of the Čech complex are the Čech cochains: «cech»(S).terms = site_cech_terms(C, F, res, S). |
| `SiteCechComplexDifferential` | theorem | The differential of the Čech complex is the alternating face sum: «cech»(S).d = site_cech_differential(R, C, F, S). |
| `SiteCechComplex` | theorem | The Čech complex of a presheaf of modules on a family of morphisms is a cochain complex, and under a decomposition its cochains of degree p are the product of the sections over the components. |
| `CechDifferentialCochain` | theorem | The differential carries a cochain of degree n to a cochain of degree n + 1. |
| `CechDifferentialAlternating` | theorem | The differential of the Čech complex is the alternating sum of its cofaces, written in the operations of the complex. |
| `CechDegreeModuleOn` | theorem | Each degree of the Čech complex of a presheaf of modules is a module. |
| `CechCocycleTerms` | theorem | A cocycle of the Čech complex is a cochain of its degree. |
| `CechCochainMap` | theorem | A map of presheaves of modules induces a cochain map of Čech complexes, applied coordinate by coordinate. |
| `CechZero` | theorem | For a sheaf, the sections over U are the 0-cocycles on a covering family of U, through the augmentation. |
| `CechSectionClassDef` | definition | `cech_section_class(R, C, F, res, S)`: the class in degree-0 Čech cohomology on S of a section, the class of its augmentation. |
| `CechZeroSections` | theorem | For a sheaf on a covering family S of U, the class of a section is an isomorphism of the sections over U onto the Čech cohomology of degree 0. |
| `CechZeroSectionsNaturality` | theorem | A map of presheaves carries the class of a section on S to the class of its image. |
| `OverlapZeroTupleCoordinates` | theorem | A tuple of degree zero is one member of the family with one morphism into its source. |
| `OverlapZeroTuplePrecompose` | theorem | The pullback along h of the degree-zero tuple of f with g is the degree-zero tuple of f with g ∘ h. |
| `OverlapZeroTupleIdentityPull` | theorem | The degree-zero tuple of a member f with the identity of its source is a tuple over that source, and its pullback along g is the degree-zero tuple of f with g. |
| `OverlapDeleteMembers` | theorem | Deleting one entry from two tuples of one degree with the same members leaves tuples with the same members. |
| `CechPresheafShortExact` | theorem | A sequence of presheaves of modules that is short exact over every object (`short_exact_modules`) gives a short exact sequence of Čech complexes on a family with a decomposition in every degree. |
| `CechPresheafShortExactOnComponents` | theorem | The same from a sequence left exact over every object and onto over the components of a decomposition in each degree. |
| `CechSheafShortExactOnComponents` | theorem | A short exact sequence of sheaves whose projection is onto at the components of a decomposition in each degree gives a short exact sequence of Čech complexes on S. |
| `CechAugmentationCocycle` | theorem | The augmentation of a section over U is a 0-cocycle on every covering family of U. |
| `CechZeroGlue` | theorem | On a sheaf, a 0-cocycle of a covering family of U is the augmentation of a section over U, glued from the cocycle's values at the degree-zero tuples whose legs are identities. |
| `CechAugmentationNaturality` | theorem | The augmentation commutes with the Čech map of a map of presheaves. |
| `CechDegreeOperations` | theorem | A degree of the Čech complex has the cochains of that degree as carrier, and its operations are computed tuple by tuple in the sections over the tuple's source. |
| `CechDegreeMapInjective` | theorem | A family of maps injective over the source of every tuple of a degree is injective on the Čech cochains of that degree. |
| `CechDegreeUniqueLift` | theorem | A cochain of G whose value at every tuple has a preimage section, under a map of presheaves injective over the tuples, is the image of a cochain of F. |
| `CechDegreeMapBijection` | theorem | An isomorphism of presheaves of modules is a bijection of Čech cochains in every degree. |
| `CechCochainExtensionality` | theorem | Two cochains of degree n that agree at the tuples of degree n are equal. |
| `CechMapZeroCochain` | theorem | A map of presheaves whose components kill the values of a cochain at its tuples sends it to the zero cochain. |
| `CechExactTransport` | theorem | An isomorphism of presheaves of modules carries the exactness of the Čech complex of the target in a degree back to the source. |
| `CechCofaceCochain` | theorem | A coface of a cochain of degree n is a cochain of degree n + 1. |
| `CechCofaceLinear` | theorem | Each coface is a linear map from the cochains of degree n to those of degree n + 1. |
| `CechCoordinateModule` | theorem | Over a tuple of any degree the sections form a module. |
| `CechEvaluationLinear` | theorem | At a tuple of degree n, evaluation is a linear map from the cochains of degree n to the sections over the tuple's object. |
| `CechLeftExactDegree` | theorem | Over an injective, exact-in-the-middle sequence of presheaves of modules, the Čech cochains of one degree map injectively into the middle, and the composite of the two maps is zero. |
| `CechMapAtDegree` | theorem | At a tuple of degree n the induced map of cochains is the map of sections over the object the tuple lives over. |
| `CechMapTerms` | theorem | A map of presheaves carries the cochains of degree n of F to the cochains of degree n of G. |
| `CechMapLinear` | theorem | In every degree the map of cochains a map of presheaves induces is linear. |
| `CechZeroDifferentialFormula` | theorem | The differential of a 0-cochain α at a tuple t of degree 1 is the difference of α at the two faces of t. |
