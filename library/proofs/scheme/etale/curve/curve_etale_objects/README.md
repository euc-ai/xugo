# curve_etale_objects — the étale site of a curve held by two charts, over any base: triples of subrings of one field that are towers of standard étale extensions of the charts, embeddings of function fields as morphisms, finite families onto closed points as covers; over the geometric curve every object is a regular curve

The curves of the corpus are held by the coordinate rings of two charts inside a function field, and the étale site here keeps that discipline. An object is a triple of subrings of one ambient field, the rings of an étale scheme over the first chart, over the second and over their overlap, each chart ring a tower of standard étale extensions of the base's ([etale_algebra](../../../../algebra/ring/etale_algebra/README.md)). Nothing is glued and no ring sits on a type of its own: an object is connected because its rings are subrings of a field, and two objects with the same rings are the same object. A morphism is its map of functions, an embedding of the function field of the target in that of the source over the base that carries chart rings into chart rings; a cover has automorphisms, so a morphism is not an inclusion in general. A covering family is a finite family of morphisms into one object that is onto on closed points. The definitions take any base of two charts in any field; the site is a coverage in the sense of [site](../../../../category/site/site/README.md).

The theorems are about the geometric curve of [geometric_curve](../../../geometric_curve/README.md), the curve over the algebraic closure of its finite field of constants, with the separable closure of its function field as the ambient field. There every object is a regular curve: its chart rings have invertible ideals, each closed point has an order function, and morphisms keep points and orders.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_objects`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `EtaleChartFieldDef` | definition | The function field of a triple of rings: the fractions of its overlap ring inside the ambient field. |
| `EtaleChartPairDef` | definition | An object over a base of two charts: a triple of rings, biaffine at the base's parameter, whose chart rings are towers of standard étale extensions of the base's. |
| `EtaleChartEmbeddingDef` | definition | The map of functions of a morphism: an embedding of the function field of the target in that of the source, fixing the base's charts and carrying chart rings into chart rings, zero off the function field. |
| `EtaleChartPointsDef` | definition | The closed points of a triple of rings, as pairs of chart ideals. |
| `EtalePointImageDef` | definition | The image of a closed point under a morphism: the pair of the preimages of its two ideals. |
| `CurveEtaleCategoryDef` | definition | The category of the site: the objects with the embeddings of function fields as morphisms. |
| `CurveEtaleCoverageDef` | definition | The covering families of an object: the finite families of morphisms into it that are jointly onto on closed points. |
| `EtalePlaceDef` | definition | A geometric point: a valuation ring of the ambient field that contains one of the base's chart rings. |
| `EtalePlaceLiftsDef` | definition | The lifts of a geometric point to an object: the embeddings of its function field over the base that carry one of its chart rings into the valuation ring. |
| `ChartFieldSubfield` | theorem | The function field of a triple whose overlap ring is a subring of the field is a subfield, the field that ring generates. |
| `ChartFieldIsFractionField` | theorem | The function field of a triple is any subfield of the field that holds its overlap ring and whose every member is a fraction of that ring. |
| `CurveEtaleCategory` | theorem | The étale site over any field and any base is a category. |
| `InclusionMorphism` | theorem | Over any field and base, when the chart rings of an object U lie in those of V, the inclusion of function fields is a morphism from V to U, carrying a point of V to its traces on the chart rings of U. |
| `BaseTerminal` | theorem | Over any field, a base whose overlap ring lies in the field and is biaffine at t is an object of the site and its terminal object; the only morphism into it is the inclusion of its function field. |
| `EtaleChartIsCurve` | theorem | An object is a regular curve: function field finite over the curve's, chart ideals invertible, infinitely many closed points, an order function with a uniformizer at each, finitely many zeros and poles, and the functions on both charts are those without poles. |
| `EtaleMorphismKeepsOrders` | theorem | A morphism into an object sends closed points to closed points keeping orders, with finite fibres and cofinite image. |
| `ObjectFromTowers` | theorem | Over a base glued at t, two towers over its charts that become one ring when t, respectively 1/t, is inverted make an object with that ring as its overlap ring. |
| `OverlapInFunctionField` | theorem | The overlap ring of a triple, a subring of the field, lies in the function field of the triple. |
| `EtaleChartPairRings` | theorem | The rings of a chart pair over a base: the chart rings hold the base's charts; the three rings are subrings of the field, inside it; the chart rings lie in the overlap ring, which lies in the function field of the pair, and that in the field; and the overlap ring is each chart ring with t, or its inverse, inverted. |
| `DivisorPointsCopresheaf` | theorem | The closed points of the objects of the étale site of the geometric curve are a covariant functor to sets under the images of points. |
| `FunctionMapKeepsInverses` | theorem | The map of functions of a morphism carries a nonzero function to a nonzero function and its inverse to the inverse. |
| `FunctionMapKeepsUnits` | theorem | The map of functions of a morphism carries a unit of the functions regular on the target to a unit of the functions regular on the source. |
| `ObjectFunctionField` | theorem | The ambient field of the étale site of the geometric curve is a field, an object of the site is a pair of charts over the base, and its function field is a subfield of the ambient field. |
| `FunctionMapInjective` | theorem | The map of functions of a morphism is injective on the function field of its target. |
| `CoveringFamilyNonempty` | theorem | A covering family of an object of the étale site of the geometric curve has a member, a morphism into the object. |
| `EtaleObjectRingsInField` | theorem | The chart rings and the function field of an object of the étale site of the geometric curve lie in the separable closure, the ambient field of the site. |
| `ChartRegularRing` | theorem | The functions regular on an object of the étale site, the common members of its two chart rings, are a subring of the ambient field and lie in the function field of the object. |
| `PlaceLiftGeneric` | theorem | A lift of any set to an object of the étale site is a lift of the whole field, its generic point. |
| `EtaleSiteRightUnit` | theorem | The map of a morphism of the étale site followed by the inclusion of the function field of its source is the map. |
| `SeparableFieldOn` | theorem | The ambient field of the étale site, the separable closure of the geometric function field in M, is a field, on a subfield of M. |
| `PlaceChartRings` | theorem | The three rings of an object of the étale site are subrings of the ambient field; the chart rings hold the base's charts and lie in the overlap ring, which is each of them with the base's parameter or its inverse inverted; and the function field of the object is a subfield of the ambient field that holds the overlap ring. |
| `EtaleCategoryObjectIff` | theorem | The objects of the étale site over a base are the triples that satisfy etale_chart_pair. |
| `EtaleCategoryMorphismIff` | theorem | A morphism of the étale site is a triple of two objects and an embedding of the function field of its target in that of its source. |
| `EtaleCategoryOperations` | theorem | The source, target, identity and composition of the étale site. |
| `PlaceLiftAlongMorphism` | theorem | A lift of a valuation ring to the source of a morphism, composed with the map of functions of the morphism, is a lift to its target. |
| `BaseChartsRegular` | theorem | The charts of the geometric curve are Dedekind charts over the closed constants inside the ambient field of its site. |
| `ChartPrimeResidues` | theorem | A nonzero prime ideal of a chart ring of an object of the étale site is maximal, with the closed constants as residue field. |
| `PointIdealsNonzero` | theorem | Neither ideal of a closed point of an object of the étale site is zero. |
| `ChartIdealPoint` | theorem | A nonzero maximal ideal of either chart ring of an object is the ideal on that chart of exactly one closed point of the object. |
| `PointDeterminedOnChart` | theorem | Two closed points of an object with one ideal on a chart where it is proper are one point. |
| `EtaleArrowLift` | theorem | The map of functions of a morphism of the étale site is a lift of the generic point to its target. |
| `EtaleChartFieldLeast` | theorem | The function field of an object of the étale site lies in every subfield of the ambient field that holds its first chart ring. |
| `EtaleMorphismsAgreeOnChart` | theorem | Two parallel morphisms of the étale site whose maps agree on one chart ring of their target are equal. |
| `EtaleOverlapLegs` | theorem | The j-th entry of a tuple of common refinements of the étale site pairs a member of the family with a morphism from the object the tuple lives over to the member's source, and the members followed by their legs share one target and one map of functions. |
| `EtaleOverlapPullLegs` | theorem | When a tuple c of common refinements of the étale site is the pullback of a tuple d along a morphism h, the two have the same members, and each leg of c starts where h does, ends where the leg of d ends and has the map of h after that of the leg of d. |
| `EtalePointImageBase` | theorem | The image of a pair of ideals along a morphism cuts out, in the base's two charts, the ideals the pair cuts out. |
| `EtalePointImageCompose` | theorem | The image of a pair of ideals along a composite of morphisms is the image along the second of its image along the first. |
| `EtalePointImageIdentity` | theorem | The image of a closed point of an object along the identity of the object is the point. |
| `EtaleSiteArrowIff` | theorem | An arrow of the site is a triple whose ends are chart pairs and whose map is an embedding of the function field of its target in that of its source. |
| `EtaleSiteCategory` | theorem | The étale site of the geometric curve is a category. |
| `GeometricBaseBiaffine` | theorem | The geometric curve's charts lie in the separable field as a biaffine base, and the function field of that base there is the geometric function field. |
