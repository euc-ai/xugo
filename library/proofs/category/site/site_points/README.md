# site_points — the points of a site: filtering copresheaves of lifts, germs and stalks, maps of stalks, conservative families of points, exactness tested on stalks, and a group acting on a point's lifts acting on its stalk

A point of a site is a covariant functor to sets: the set of lifts of the point to each object. The pairs of an object and a lift are cofiltered, which makes the functor a filtering copresheaf and reads no coverage, and every lift to U comes from a lift to a member of each covering family of U. The stalk of a presheaf of modules over a filtering copresheaf is the module of germs, the filtered colimit of the section modules over those pairs (`StalkModule`); a point of a site has one at its lifts. A family of points is conservative when a family of morphisms into U that reaches every lift of every point is refined by a covering family; exactness of a sequence of sheaves is then tested on the stalks (`ExactIffStalks`).

For the exact statements, proof status and dependencies, run `xugo query family category/site/site_points`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SiteCopresheafDef` | structure | `site_copresheaf(C, P, a)`: a set over each object, pushed forward along each morphism, functorially. |
| `CopresheafCategory`, `CopresheafPushes`, `CopresheafIdentity`, `CopresheafCompose` | axioms | Its four clauses: the category, a morphism carrying the set over its source into the set over its target, the identity of an object fixing each element over it, and a composite acting as its two factors in turn. |
| `SitePointSpanDef` | definition | site_point_span(C, P, a, U, x, V, y, g, h, z): g and h are morphisms out of one object into U and V, and z a lift to that object which they carry to x and y — a pointed common refinement of (U, x) and (V, y). |
| `SitePointArrowDef` | definition | `site_point_arrow(C, P, a, U, x, f, y)`: f is a morphism into U and y a lift over its source which f carries to x — a pointed arrow into (U, x). |
| `SitePointArrowMorphism`, `SitePointArrowTarget`, `SitePointArrowLift`, `SitePointArrowPush` | readings | Its four clauses: f is a morphism, its target is U, y lies over its source, and f carries y to x. |
| `FilteringCopresheaf` | structure | `filtering_copresheaf(C, P, a)`: a covariant functor to sets whose elements are cofiltered: some object has one, two have a pointed common refinement, and two morphisms agreeing at one are equalized on a refinement of it. |
| `FilteringFunctor`, `FilteringNonempty`, `FilteringSpan`, `FilteringEqualize` | axioms | Its four clauses. |
| `SitePointDef` | structure | `site_point(C, J, P, a)`: a filtering copresheaf of lifts which covering families cover. |
| `SitePointFiltering`, `SitePointCovers` | axioms | Its two clauses: the lifts are a filtering copresheaf, and every lift to U comes from a lift to a member of each covering family of U. |
| `SiteGermDef` | definition | `site_germ(C, P, a, F, res, U, x, s)`: the triples of an object, a lift and a section that agree with (U, x, s) along a pointed common refinement. |
| `SiteStalkDef` | definition | `site_stalk(C, P, a, F, res)`: the module of germs of a presheaf of modules at a point. |
| `SiteStalkMapDef` | definition | `site_stalk_map(C, P, a, G, res', φ, γ)`: the germ, in the target, of the images of the representatives of a germ. |
| `ConservativePointsDef` | definition | `conservative_points(C, J, X, P, a)`: a family of points such that a family of morphisms reaching every lift of every point is refined by a covering family. |
| `ConservativePointsArePoints`, `ConservativePointsRefine` | clauses | Its two clauses: each member of the family is a point, and a family of morphisms reaching every lift of every point is refined by a covering family. |
| `ConservativePointCover` | theorem | At a conservative family of points, a family of morphisms into an object that is closed under restriction and reaches every lift of every point contains a covering family. |
| `ShortExactOnStalks` | theorem | At a point of a site, the stalks of a short exact sequence of sheaves of modules form a short exact sequence of modules. |
| `InSiteGerm` | theorem | A triple lies in a germ exactly when it is an object, a lift to it and a section over it that agrees with the germ's section along a pointed span. |
| `PointSpanRefinement` | theorem | Two morphisms into one object that carry lifts over their sources to one lift have a pointed common refinement of the two lifts along which they agree. |
| `FilteringFiniteRefinement` | theorem | Finitely many lifts of one image along morphisms into one object factor through one lift along one morphism into it: `FilteringSpan` for n + 1 lifts. |
| `FilteringFiniteEqualize` | theorem | Finitely many parallel pairs out of one object that agree at a lift over it are equalized, all of them, along one morphism carrying a lift to it: `FilteringEqualize` for n + 1 pairs. |
| `SiteGermEquivalence` | theorem | Over a filtering copresheaf of lifts, lying in the germ of a triple is an equivalence relation on the triples of an object, a lift and a section. |
| `SiteGermEqual` | theorem | Two sections over objects with lifts have one germ exactly when they agree along a pointed common refinement of the lifts. |
| `SiteGermRestrict` | theorem | Restricting a section preserves its germ at a lift over the source of the arrow. |
| `InSiteStalk` | theorem | A stalk element has a representative given by an object, a lift and a section. |
| `SiteStalkMapGerm` | theorem | A family of maps of sections that commutes with restriction takes the germ of a section to the germ of its image. |
| `SiteStalkMapGermImage` | theorem | At a point, a map of presheaves of modules carries a section to a section, and its map of stalks carries the germ of the section to the germ of its image. |
| `SiteGermOperation` | theorem | An operation on the sections of a presheaf of modules that keeps sections and commutes with restriction acts on germs; the stalk's negation and scalar multiplication are its instances. |
| `StalkModule` | theorem | Over a filtering copresheaf of lifts the germs of a presheaf of modules are a module: germs are equal exactly when the sections agree on a common refinement, taking the germ is linear, and a map of presheaves induces a linear map of stalks given on germs by the map of sections. |
| `GermCombinationOnSpan` | theorem | On a pointed span refining two lifts, the combination of the restricted sections with two scalars is a section whose germ is the same combination of the two germs. |
| `GermCombinationEquation` | theorem | A germ is a linear combination of two others exactly when the restricted sections satisfy the equation on some pointed span refining the three lifts. |
| `StalkElementContainingGerm` | theorem | An element of the stalk that contains the germ of a section is that germ. |
| `SiteStalkMapIsomorphism` | theorem | An isomorphism of presheaves of modules induces an isomorphism of the stalks at a filtering copresheaf of lifts. |
| `SiteStalkActionDef` | definition | `site_stalk_action`: a group acting on the lifts of a point acts on the stalk, moving the lift of a germ's representative. |
| `SiteStalkActionGerm` | theorem | When q(g) and q(h) are mutually inverse natural automorphisms of the lifts, g moves the germ of a section s at a lift x of U to the germ of s at q(g, U, x). |
| `SiteStalkActionModule` | theorem | A group acting on the lifts of a point by natural automorphisms acts on the stalk of a presheaf of modules there by linear maps. |
| `ExactIffStalks` | theorem | With a conservative family of points, a sequence of sheaves of modules is short exact exactly when the sequence of its stalks at every point is a short exact sequence of modules. |
