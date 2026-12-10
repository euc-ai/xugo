# curve_etale_sheaves — the sheaves of the étale site of a curve over the algebraic closure of a finite field: the units, the roots of unity, the rational units and the divisors, the divisor and Kummer sequences, and the transport of each sheaf along an automorphism of the separable closure that keeps the two charts, an extension of the Frobenius among them; an automorphism that fixes the function field acts trivially on cohomology

The étale site of the geometric curve is [curve_etale_site](../curve_etale_site/README.md)'s. Four sheaves of abelian groups live on it: the units of the regular functions, the n-th roots of unity among them, the nonzero functions of the function field, and the divisors. A function has a divisor, and a divisor is locally the divisor of a function, so the units, the rational units and the divisors form a short exact sequence; for n prime to the characteristic a unit is locally an n-th power, so the roots of unity, the units and the units again form another, the Kummer sequence.

The Frobenius of the geometric function field does not act on the site by itself: the objects of the site live in the separable closure of that field. An automorphism of the separable closure that keeps the two charts of the curve acts on the site, and each sheaf is transported along it. An extension of the Frobenius keeps the charts (`FrobeniusExtensionKeepsCharts`), and so does an automorphism that fixes the function field, in which the charts lie. Two extensions of the Frobenius differ by an automorphism that fixes the function field, and those act trivially on cohomology (`DeckAutomorphismTrivial`), so an automorphism of the function field, the Frobenius among them, acts on cohomology independently of how it is extended.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_sheaves`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `EtaleUnitsDef` | definition | The units of the functions regular on an object, as a module over the integers. |
| `EtaleRootsOfUnityDef` | definition | The n-th roots of unity among the functions regular on an object. |
| `EtaleRationalUnitsDef` | definition | The nonzero members of the function field of an object, as a module over the integers. |
| `EtaleDivisorsDef` | definition | The divisors of an object: the integer functions of finite support on its closed points. |
| `EtaleDivisorMapDef` | definition | The divisor of a function on an object: its order at each closed point. |
| `MultiplicativeSheaves` | theorem | The units, the n-th roots of unity, the units of the function field and the divisors are sheaves of abelian groups on the site. |
| `DivisorSequenceExact` | theorem | The units, the units of the function field and the divisors form a short exact sequence of sheaves, a function going to its divisor. |
| `DivisorsCarrier` | theorem | A divisor of an object is an integer function on closed points, zero off the closed points of the object and nonzero at finitely many of them. |
| `UnitsInclusionSheafMap` | theorem | The inclusion of the units in the units of the function field is a map of sheaves. |
| `DivisorSheafMap` | theorem | The divisor map from the units of the function field to the divisors is a map of sheaves. |
| `UnitsOrderZero` | theorem | A nonzero function of an object is a unit of the functions regular on it exactly when its order is zero at every closed point. |
| `DivisorLocallyPrincipal` | theorem | Near any closed point a divisor on an object is the divisor of a function: some morphism into the object hits the point, misses only finitely many closed points, and pulls the divisor back to the divisor of a nonzero function. |
| `KummerSequenceExact` | theorem | For n prime to the characteristic, the n-th roots of unity, the units and the units form a short exact sequence of sheaves, the second map the n-th power. |
| `UnitsPowerSheafMap` | theorem | For every l, the l-th power is a map of the sheaf of units to itself. |
| `RootsOfUnityInclusionSheafMap` | theorem | The inclusion of the n-th roots of unity in the units is a map of sheaves. |
| `UnitsInRationalUnits` | theorem | The units of an object are nonzero functions of it: they lie among its rational units. |
| `DivisorsPresheaf` | theorem | The divisors on the étale site of the geometric curve are a presheaf of modules over the integers under pullback along the images of closed points. |
| `ChartAutomorphismDivisorsTransport` | theorem | An automorphism p of the separable closure that keeps the two geometric charts transports the divisors of the étale site of the geometric curve to themselves, a divisor on an object going to the divisor on its image whose value at the image of a point is the value at the point. |
| `ChartAutomorphismRootsOfUnityTransport` | theorem | An automorphism p of the separable closure that keeps the two geometric charts transports the n-th roots of unity of the étale site of the geometric curve to themselves, a section going to its image under p. |
| `DivisorReindex` | theorem | A divisor of an object U read through a map ψ of pairs of ideals is a divisor of an object V, when ψ carries the closed points of V exactly onto closed points of U and has a left inverse φ. |
| `ChartAutomorphismDivisorMap` | theorem | The divisor of the image under an automorphism p of the separable closure that keeps the two geometric charts of a nonzero function g on an object is the divisor of g carried along p, on the image of the object. |
| `FrobeniusExtensionKeepsCharts` | theorem | An automorphism of the separable closure that agrees with the geometric Frobenius on the geometric function field keeps the two charts of the geometric curve. |
| `ChartAutomorphismPullbackNatural` | theorem | The automorphism induced on the étale site by an automorphism of the separable closure that keeps the two charts carries the map of functions of each morphism to the map of functions of its image. |
| `ChartAutomorphismUnitsTransport` | theorem | An automorphism p of the separable closure that keeps the two geometric charts transports the units of the étale site of the geometric curve to themselves, a section going to its image under p. |
| `ChartAutomorphismRationalUnitsTransport` | theorem | An automorphism p of the separable closure that keeps the two geometric charts transports the rational units of the étale site of the geometric curve to themselves, a section going to its image under p. |
| `DeckAutomorphismTrivial` | theorem | An automorphism that fixes the function field of the curve is naturally isomorphic to the identity of the site and acts as the identity on the first Čech cohomology of the curve. |
| `GeometricBaseUnits` | theorem | The units over the geometric curve are the nonzero closed constants. |
| `GeometricBaseDivisors` | theorem | The divisors of the geometric curve as an object of its site are the divisors of the geometric curve, added coefficient by coefficient; the divisor of a function there is its divisor on the curve; and its rational units are the nonzero functions of the geometric function field. |
| `RationalUnitsSheaf` | theorem | The nonzero functions of the function fields are a sheaf of abelian groups on the étale site of the geometric curve. |
| `UnitsSheaf` | theorem | The units of the functions regular on the objects are a sheaf of abelian groups on the étale site of the geometric curve. |
| `RootsOfUnityTorsion` | theorem | The n-th roots of unity of an object are the n-torsion of its units as a module over the integers. |
| `RootsOfUnitySheaf` | theorem | The n-th roots of unity among the functions regular on the objects are a sheaf of abelian groups on the étale site of the geometric curve. |
| `DivisorsSheaf` | theorem | The divisors are a sheaf of abelian groups on the étale site of the geometric curve. |
| `RationalUnitsPresheaf` | theorem | The nonzero functions of the function fields are a presheaf of modules over the integers on the étale site of the geometric curve. |
| `FunctionsSeparated` | theorem | Two functions of an object of the étale site of the geometric curve with the same images under the members of a covering family are equal. |
| `FunctionsGlue` | theorem | A compatible family of functions on a covering family of an object of the étale site of the geometric curve comes from one function of the object. |
| `RegularFunctionsLocal` | theorem | A function of an object of the étale site of the geometric curve whose images under the members of a covering family are regular is regular. |
| `UnitsLocal` | theorem | A nonzero function of an object of the étale site of the geometric curve whose images under the members of a covering family are units is a unit. |
