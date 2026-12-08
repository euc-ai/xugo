# curve_etale_automorphism — an automorphism of the ambient field that keeps the two charts acts on the étale site of a curve, with its covers, closed points, orders and geometric points

The theorems are about the geometric curve of [geometric_curve](../../../geometric_curve/README.md), the curve over the algebraic closure of its finite field of constants, with the separable closure of its function field as the ambient field. An automorphism of the ambient field that keeps the two charts acts on the whole site; that one which fixes the function field of the curve acts trivially on its first cohomology is [curve_etale_sheaves](../curve_etale_sheaves/README.md)'s (`DeckAutomorphismTrivial`).

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_automorphism`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `EtaleChartImageDef` | definition | The transport of a triple of rings along a map of the field. |
| `CurveEtaleAutomorphismDef` | definition | The functor of the site that an automorphism of the ambient field induces by transport. |
| `ChartAutomorphismActs` | theorem | An automorphism of the ambient field that maps the two charts onto themselves induces an automorphism of the site with its covers, closed points, orders and geometric points. |
| `ChartAutomorphismSiteIsomorphism` | theorem | An automorphism of the separable closure that maps the two charts onto themselves induces an isomorphism of the étale site with itself, carrying the covering families of each object onto those of its image. |
| `ChartAutomorphismPointsTransport` | theorem | An automorphism of the separable closure that maps the two charts onto themselves transports the geometric points of the site: each place goes to its image and its lifts go to their conjugates. |
| `AutomorphismTransportFunctor` | theorem | Over a biaffine base in a field, the transport along an automorphism of the field that keeps the base's rings is a functor of the étale site to itself. |
| `AutomorphismTransportBijective` | theorem | The transport along an automorphism that keeps a biaffine base is one-to-one on the objects and on the morphisms of the étale site and maps each onto itself. |
| `AutomorphismTransportCovers` | theorem | The covering families of the transport of an object are the transports of its covering families. |
| `AutomorphismTransportFixesBase` | theorem | The transport along an automorphism that keeps the three rings of the base fixes the base's triple. |
| `AutomorphismTransportChartData` | theorem | The function field and the closed points of the transport of an object are the images of its function field and of its closed points. |
| `AutomorphismTransportOrder` | theorem | The order of the image of a function at the image of a closed point of the transport of an object is the order of the function at the point. |
| `AutomorphismTransportPointImage` | theorem | The image of a transported pair of ideals under the transport of a morphism is the transport of its image under the morphism. |
| `AutomorphismTransportPlaces` | theorem | The image of a geometric point under an automorphism that keeps the base is a geometric point, and its lifts to the transport of an object are the conjugates of the lifts of the point to the object. |
| `SeparableClosureChartAutomorphism` | theorem | An automorphism of the separable closure of the geometric function field that maps the two charts of the geometric curve onto themselves is a chart automorphism of the separable closure, a field in which the geometric curve is biaffine. |
| `ChartBiaffineImage` | theorem | A chart automorphism of a base biaffine at t carries a triple biaffine at t whose chart rings hold the base's charts to a triple biaffine at t. |
| `ChartPairImage` | theorem | A chart automorphism of a biaffine base carries an object of the étale site to an object. |
| `ChartEmbeddingImage` | theorem | The conjugate of the map of a morphism of the étale site by a chart automorphism, normalized on the function field of the image of its target, is the map of a morphism between the images. |
| `AutomorphismTransportCoverImage` | theorem | The transport along a chart automorphism of a biaffine base carries a covering family of an object to a covering family of its transport. |
| `AutomorphismTransportIdentity` | theorem | The transport along a chart automorphism carries the identity of an object to the identity of its transport. |
| `AutomorphismTransportCompose` | theorem | When the étale site is a category, the transport along a chart automorphism of a biaffine base keeps composites. |
| `PlaceImage` | theorem | A chart automorphism carries a geometric point of the étale site over the base to a geometric point. |
| `PlaceLiftImage` | theorem | The conjugate of a lift of a geometric point to an object by a chart automorphism is a lift of the image of the point to the transport of the object. |
| `TransportValues` | theorem | The transport along a permutation sends an object to the triple of the images of its rings and a morphism to the conjugate of its map, normalized on the function field of the image of its target, between the images of its source and target. |
| `ChartImageComponents` | theorem | The three rings of the image of a triple under a map are the images of its three rings. |
| `EtaleSiteParts` | theorem | The étale site over a base read by its definition. |
| `ChartFieldImage` | theorem | A ring automorphism of a field carries the function field of a triple whose overlap ring lies in the field to the function field of the image triple. |
| `ChartPointsImage` | theorem | A ring automorphism of a field carries the closed points of a triple of rings in the field onto the closed points of the image triple. |
| `ChartImageInverse` | theorem | The transport of a triple of sets along a permutation and then along its inverse, in either order, is the triple. |
| `AutomorphismTransportInSite` | theorem | The transport along a chart automorphism of a biaffine base carries the objects of the étale site to objects and its morphisms to morphisms. |
| `AutomorphismTransportInverse` | theorem | The inverse of a chart automorphism is a chart automorphism of the same base, and the transport along the automorphism undoes the transport along its inverse. |
