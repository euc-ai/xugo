# curve_etale_site — the étale site of the geometric curve: a coverage whose overlaps decompose, the places a conservative family of points, and taking function fields a functor to the site of the function field

The theorems are about the geometric curve of [geometric_curve](../../../geometric_curve/README.md), the curve over the algebraic closure of its finite field of constants, with the separable closure of its function field as the ambient field. The site has no fibre products, since an overlap of two connected objects is not connected; what it has instead is the decomposition of every overlap into finitely many components, the composites of the chart rings inside the ambient field, which is what the Čech cohomology of [cech_complex](../../../../category/site/cech/cech_complex/README.md) asks of a site. The geometric points are the valuation rings of the ambient field that have a centre on the curve, and they form a conservative family.

Taking function fields is a functor from the site to the étale site of the function field of the curve, [field_etale_site](../../field_etale_site/README.md): `etale_generic_fibre`. It carries covering families to covering families, and a presheaf that depends on an object only through its function field has the same Čech cohomology on a covering family and on its image (`GenericFibreCovers`). The complexes themselves agree only where the functor is injective on the family: an object and a basic open of it have one function field, and the image family holds them once. This is how the units of the function field are computed on the curve's site by Galois cohomology.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `EtaleGenericFibreDef` | definition | The functor to the étale site of the function field: an object to its function field, a morphism to its map of functions. |
| `CurveEtaleSite` | theorem | The site of the geometric curve is a coverage whose overlaps decompose; the curve is its terminal object, with the curve's function field and closed points. |
| `EtaleSiteCoverage` | theorem | The covering families of the étale site of the geometric curve are a coverage. |
| `OverlapComponents` | theorem | The overlaps of a finite family of morphisms into one object decompose in every degree into finitely many components, whose closed points are the tuples of points of the members over one point. |
| `EtalePlacesConservative` | theorem | The valuation rings of the ambient field that contain a chart of the curve are points of the site and form a conservative family. |
| `GenericFibreCovers` | theorem | Taking function fields is a functor to the étale site of the function field that carries covering families to covering families and identifies the Čech cohomology of a presheaf that depends only on the function field; where it is injective on the family it carries decompositions to decompositions and identifies the complexes. |
| `EtaleGenericFibreFunctor` | theorem | Taking function fields is a functor from the étale site of the geometric curve to the étale site of its function field. |
| `FieldArrowGenericLift` | theorem | A morphism of the field's site into the function field of an object, cut off outside that field, is a lift of the generic point to the object. |
| `EtaleGenericTupleLift` | theorem | A tuple of the field's site over the image of a family into one object lifts to a tuple of the family with prescribed members. |
| `PointedCompositeChart` | theorem | Two closed points of two objects that lie over one point of the geometric curve are the images of one closed point of an object that maps to both. |
| `MorphismDeterminedAtPoint` | theorem | Two morphisms between the same objects of the étale site that carry one closed point to the same point are equal. |
| `PlaceLiftsCopresheaf` | theorem | The lifts of a set V to the objects of the étale site, pushed along a morphism by composing with its map of functions, are a covariant functor to sets. |
| `PlaceLiftsInhabited` | theorem | Every place has a lift. |
| `PlaceOverClosedPoint` | theorem | Every closed point of an object is the centre of a place. |
| `PlaceLiftsFiltering` | theorem | The lifts of a place are a filtering copresheaf. |
| `PlacesDetectCover` | theorem | A family of morphisms into an object that reaches every lift of every place holds a covering family. |
