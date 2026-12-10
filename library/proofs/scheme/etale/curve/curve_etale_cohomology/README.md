# curve_etale_cohomology — the étale cohomology of a curve over the algebraic closure of a finite field, with coefficients the roots of unity, in every degree with the Frobenius on it

The second half uses the cohomology of [sheaf_cohomology](../../../../category/site/sheaf_cohomology/README.md) in every degree, taken along the geometric points of the site. The rational units are acyclic, by Tsen's theorem on the function field of a curve over an algebraically closed field, and so are the divisors; hence the units have no cohomology above degree one. The Kummer sequence then gives the cohomology of the roots of unity: the roots of unity of the constants in degree zero, the Kummer classes in degree one, the classes of pairs modulo n-th powers in degree two, and nothing above. Since the classes of degree zero are divisible by ℓ, the three groups with coefficients the ℓ^r-th roots of unity are products of 1, 2g and 1 cyclic groups of order ℓ^r, and the Frobenius multiplies by the number of constants in degree zero and is the identity in degree two: `EtaleCohomologyOfCurve`.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `RootsOfUnityMultipleIn` | theorem | An l-th root of unity among the functions regular on an object is an l·n-th root of unity. |
| `RootsOfUnityRootIn` | theorem | A unit of an object whose l-th power is an n-th root of unity is an l·n-th root of unity. |
| `RootsOfUnitySequenceExact` | theorem | For l prime to the characteristic, the l-th roots of unity, the l·n-th roots of unity and the n-th roots of unity form a short exact sequence of sheaves, the first map the inclusion and the second the l-th power. |
| `RootsCohomologyTower` | theorem | The l-th power maps make the cohomology modules of the l^j-th roots of unity in each degree a tower. |
| `ChartAutomorphismGodementTransport` | theorem | An automorphism of the separable closure that keeps the two geometric charts acts on the Godement complex at the curve of every sheaf it transports to itself: by a cochain map and automorphisms of the cohomology, sending the class of a section to the class of its image, commuting with the comparison with Čech cohomology and with the maps of sheaves it respects. |
| `CurveCohomologyTrivialIffExact` | theorem | The cohomology of a sheaf of modules over an object vanishes in a degree exactly when the complex of sections of its Godement resolution over the object is exact there. |
| `RootsOfUnityComparisonTransport` | theorem | The comparison of the first cohomology of the n-th roots of unity with their first Čech cohomology carries the transport along an automorphism of the separable closure that keeps the two geometric charts to the Čech transport. |
| `RootsOfUnityFirstCohomology` | theorem | For n prime to the characteristic, the first cohomology of the n-th roots of unity is the n-torsion of the classes of degree zero, compatibly with the Frobenius. |
| `AdicFirstCohomologyIsCech` | theorem | For l prime to the characteristic, the l-adic first cohomology of the roots of unity is the l-adic limit of their first Čech cohomology, compatibly with every automorphism of the separable closure that keeps the two geometric charts. |
| `RationalUnitsAcyclic` | theorem | The units of the function field have no cohomology in positive degrees over any object, by Tsen's theorem. |
| `DivisorsAcyclic` | theorem | The divisors have no Čech cohomology in positive degrees on any covering family and no cohomology in positive degrees over any object. |
| `EtaleCohomologyOfUnits` | theorem | The units have no cohomology in degrees two and above over any object. |
| `EtaleCohomologyOfRootsOfUnity` | theorem | For n prime to the characteristic the n-th roots of unity have the roots of unity of the constants as sections, the classes of pairs modulo n-th powers as second cohomology, and no cohomology in degrees three and above. |
| `UnitsScalarPower` | theorem | On the units of an object, read as a module over the integers, a natural number n acts as the n-th power. |
| `UnitsComparisonTransport` | theorem | The comparison of the first cohomology of the units with their first Čech cohomology carries the transport along an automorphism of the separable closure that keeps the two geometric charts to the Čech transport. |
| `UnitsGodementFirstCohomology` | theorem | The first cohomology of the units is the group of classes of invertible pairs, as modules over the integers and compatibly with the Frobenius. |
| `KummerConnectingTransport` | theorem | For n prime to the characteristic, the transport along an automorphism of the separable closure that keeps the two geometric charts keeps the first cohomology of the units and commutes with the connecting map of the Kummer sequence into the second cohomology of the n-th roots of unity. |
| `CurveAdicCohomology` | theorem | With coefficients the ℓ^r-th roots of unity the cohomology is cyclic of order ℓ^r in degrees zero and two, the Frobenius multiplying by the number of constants in degree zero and acting trivially in degree two; the ℓ-adic limits there are free of rank one. |
| `EtaleCohomologyOfCurve` | theorem | The étale cohomology of the curve: products of 1, 2g and 1 cyclic groups of order ℓ^r in degrees 0, 1, 2 and nothing above, the first being the ℓ^r-torsion of the classes of degree zero with its Frobenius; ℓ-adic limits free of ranks 1, 2g, 1, the first the Tate module. |
