# field_etale_site — the étale site of a field inside an algebraically closed field: its finite separable extensions under embeddings, the sheaves on it as Galois descent data, and the Čech complex of a Galois cover as the cochain complex of the Galois group

The small étale site of the spectrum of a field K is held inside a fixed algebraically closed field M, as the curve chapters hold a curve inside its function field. An object is a subfield of M that is finite and separable over K, standing for its spectrum, and a morphism from V to U is an embedding of U into V over K: `field_etale_site(M, K)` is that category, built by `category_from_hom`, and `field_etale_morphism(V, U, ι)` names the morphism of an embedding ι. The spectrum of a field is a point, so every nonempty family of morphisms into an object covers it (`field_etale_coverage`). The site has one point, the spectrum of M: its lifts to an object are the embeddings of the object into M (`field_etale_lifts`, `field_etale_push`).

The category has no fibre products among its objects, since the tensor product of two fields is a product of fields. What stands in for them is [cech_complex](../../../category/site/cech/cech_complex/README.md)'s decomposition of overlaps: the common refinements of members of a covering family factor uniquely through components, each living over a composite inside M of the images of the member fields. A decomposition is built from generated cores: a tuple corestricted to the field that K and the images of its legs generate. A tuple factors into a generated tuple by one arrow at most, two generated tuples one tuple factors into are isomorphic, and cech_complex's `OverlapDecompositionCriterion` keeps one generated core for each isomorphism class, chosen by ε. For the cover of L by one finite Galois extension L' the components of the (n+1)-fold overlap are copies of the spectrum of L' named by the n-tuples of the Galois group (`galois_overlap_tuple`, its legs the automorphisms of the partial products of the tuple, group_cohomology's `group_tuple_product`): an overlap tuple is the pullback, along its first leg, of the component named by the successive quotients of the automorphisms by which its legs differ from the first, two embeddings of L' that agree on L differing by an automorphism ([galois_correspondence](../../../algebra/field/galois_correspondence/README.md)'s `NormalEmbeddingsDifferByAutomorphism`); and reading a Čech cochain at them (`galois_cech_comparison`) is an isomorphism from the Čech complex of the cover onto the complex of inhomogeneous cochains of the Galois group with values in the sections over L', of [group_cohomology](../../../algebra/module/group_cohomology/README.md). That comparison is the test the Čech complex of a site without fibre products was designed against: the direction of the restriction maps, the indexing of the components and the signs all enter it. A presheaf of sets on the site is a sheaf exactly when restriction identifies the sections over L with the invariants of the Galois group in the sections over L', for every Galois L' over L; a presheaf of modules is a sheaf when its presheaf of carriers is.

To read their exact statements and dependencies, run `xugo query family scheme/etale/field_etale_site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `FieldEtaleSiteDef` | definition | The category of the étale site of a field: the finite separable extensions of K inside M, a morphism from V to U being an embedding of U into V over K. |
| `FieldEtaleCoverageDef` | definition | The coverage: every nonempty family of morphisms into an object covers it. |
| `FieldEtaleMorphismDef` | definition | The morphism of the site from V to U that an embedding of U into V gives. |
| `FieldEtaleLiftsDef` | definition | The lifts of the point of the site to an object: the embeddings of the object into M over K. |
| `FieldEtalePushDef` | definition | A lift of the point carried along a morphism: the embedding composed with the morphism's map. |
| `GaloisOverlapTupleDef` | definition | The component of the (n+1)-fold overlap of the cover of L by L' that a tuple of n automorphisms names. |
| `GaloisCechComparisonDef` | definition | A Čech cochain of the cover of L by L' read as a cochain of the Galois group: its values at the components. |
| `FieldEtaleCategory` | theorem | Normalized embeddings over K compose in reverse order to form the category of finite separable extensions. |
| `FieldEtaleMorphismIdentity` | theorem | A map that fixes U pointwise names the identity of U. |
| `FieldEtaleMorphismComposite` | theorem | The morphism of a composite map is the composite of the morphisms, when the inner map carries U into W. |
| `FieldEtaleInclusionLift` | theorem | The normalized inclusion of an object into M is a lift over that object. |
| `FieldEtaleConservative` | theorem | If the embeddings into M form a site point, any nonempty family of copies of that point detects covers. |
| `FieldEtaleLiftEmbedding` | theorem | A lift of U into M extends along an embedding of U into another object V over K. |
| `FieldEtaleImageObject` | theorem | The image of an object under a lift is again a finite separable extension of the base. |
| `FieldEtaleCommonOverfield` | theorem | Any two objects lie together in an object Galois over K inside the closed ambient field. |
| `FieldEtaleObjectIff` | theorem | An object is a subfield of M containing K, finite over K, all of whose elements are separable over K. |
| `FieldEtaleArrowIff` | theorem | An arrow consists of two objects and a normalized ring homomorphism over the base in the reverse direction. |
| `FieldEtaleCopresheaf` | theorem | The sets of lifts with push along field embeddings form a covariant functor. |
| `FieldEtalePushEqIff` | theorem | A pushed lift equals a normalized function exactly when the underlying maps agree on the target field. |
| `FieldEtaleLiftArrow` | theorem | A field W containing the image of a lift of U maps to U by an arrow that pushes the inclusion of W to the given lift. |
| `FieldEtalePointInhabited` | theorem | Some object carries a lift: K itself, with its inclusion. |
| `FieldEtalePushFaithful` | theorem | Parallel arrows that carry a lift to the same lift are equal. |
| `FieldEtaleAdjoinObject` | theorem | Adjoining a subset of an object gives an intermediate field that is again an object. |
| `FieldEtaleLiftAlongArrow` | theorem | A lift over the target of an arrow extends to a lift over its source. |
| `FieldEtalePointPair` | theorem | Two lifts are the images of an inclusion lift along arrows out of a common object. |
| `FieldEtaleSite` | theorem | Over an algebraically closed M the site is a coverage with decomposable overlaps, every component lives over the composite of the images of its member fields, and the embeddings into M are a point of the site that is conservative alone. |
| `FieldSheafGaloisDescent` | theorem | A presheaf of sets on the site is a sheaf exactly when, for every Galois L' over L among the objects, restriction identifies the sections over L with the invariants of the Galois group in the sections over L'. |
| `FieldStructureSheaf` | theorem | Over a subfield of an algebraically closed field, the fields of the étale site, each restricted along the map of a morphism, are a sheaf of sets. |
| `GaloisCoverCechComplex` | theorem | For L' Galois over L the tuples of the Galois group name a decomposition of the overlaps of the one-member cover, the Galois group acts on the sections over L', and reading cochains at the components is an isomorphism of the Čech complex onto the cochain complex of the group. |
| `FieldEtaleArrowEmbedding` | theorem | The map of an arrow is a lift on its target whose image lies in its source. |
| `FieldEtaleInclusionArrow` | theorem | An object U inside an object W gives the arrow from W to U whose map is the inclusion. |
| `FieldEtaleCoverArrow` | theorem | Each member of a covering family of U is an arrow into U. |
| `FieldEtaleSingletonCover` | theorem | One arrow into U alone covers U. |
| `FieldEtaleCoverageOn` | theorem | Over an algebraically closed M the nonempty families form a coverage of the field site; a covering family pulls back along g by the common refinement of the inclusion of the source of g with a lift of it to a member. |
| `FieldEtaleCoverMembers` | theorem | A family covers U exactly when it has a member and every member is an arrow into U. |
| `FieldEtaleEndpoints` | theorem | The source and target of an arrow of the field site are the two fields its triple records. |
| `FieldEtaleGaloisArrowRefinement` | theorem | Every arrow f of the field site is refined by a finite Galois extension E of its target. |
| `FieldGaloisRestrictionsInjective` | theorem | A presheaf of the field site whose restrictions along the Galois inclusions are one-to-one has every restriction one-to-one. |
| `FieldEtaleSitePointOn` | theorem | Over an algebraically closed M the embeddings of the objects into M, pushed along arrows, are a point of the field site. |
| `FieldGaloisDescentForward` | theorem | Galois descent for a sheaf of the field site: for L' Galois over L, restriction from L to L' is one-to-one, with image the sections over L' the Galois group fixes. |
| `GaloisCoverAutomorphismArrow` | theorem | Each automorphism g of L' over L is an arrow of the field site from L' to itself, acting on L' as g. |
| `GaloisCoverSectionsModule` | theorem | Restriction along the arrows of the Galois group of L' over L makes the sections over L' a module of the group. |
