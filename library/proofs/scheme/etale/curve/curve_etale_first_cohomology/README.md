# curve_etale_first_cohomology — the first étale cohomology of a curve over the algebraic closure of a finite field: Hilbert 90 for the rational units, the units' as the classes of invertible pairs, the roots of unity's as the Kummer classes, and the ℓ-adic first cohomology as the Tate module of the classes of degree zero

The first half of the chapter stays in degree one, where cohomology is Čech cohomology and a short exact sequence gives six terms ([first_cech_sequence](../../../../category/site/cech/first_cech_sequence/README.md)). The rational units have no first cohomology, by Hilbert's Theorem 90 on the function field. So the first cohomology of the units is the divisors modulo the divisors of functions, the group of classes of invertible lattice pairs, and that of the n-th roots of unity is the group of Kummer classes of [kummer_pair](../../../kummer_pair/README.md). Passing to the limit over the powers of a prime ℓ other than the characteristic, the first cohomology with ℓ-adic coefficients is the Tate module of the classes of degree zero ([curve_tate_module](../../../curve_tate_module/README.md)), free of rank twice the genus, and the Frobenius acts on both sides alike.

Members marked card are stated without a proof yet. To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_first_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `RationalUnitsFirstVanishing` | theorem | The first cohomology of the units of the function field vanishes over every object, by Hilbert's Theorem 90. |
| `RationalUnitsCechExact` | theorem | Čech exactness of the units on the field site in a degree carries to the rational units on the curve site in that degree, through the generic fibre. |
| `FirstCohomologyOfUnits` | theorem | The sections of the units over the curve are the nonzero constants, and their first cohomology is the group of classes of invertible lattice pairs, compatibly with the Frobenius. |
| `KummerFirstCohomology` | theorem | For n prime to the characteristic the first cohomology of the n-th roots of unity is the group of Kummer classes of level n, compatibly with the Frobenius and the transition maps. |
| `CurveAdicFirstCohomology` | theorem | For a prime ℓ other than the characteristic the first ℓ-adic cohomology is the Tate module of the classes of degree zero, compatibly with the Frobenius, free of rank twice the genus. |
| `RootsOfUnityCechTower` | theorem | The l-th power maps make the first Čech cohomology modules of the l^j-th roots of unity a tower. |
| `RootsOfUnityCechTorsion` | theorem | For n prime to the characteristic, n kills the first Čech cohomology of the n-th roots of unity. |
| `RootsOfUnityTransportPower` | theorem | An automorphism of the separable closure that keeps the two geometric charts commutes, on the first cohomology of the roots of unity at the curve, with the map the l-th power induces from the l·n-th to the n-th roots of unity. |
| `PrimePowerPrimeToCharacteristic` | theorem | For a prime ℓ not dividing the number of constants, every power of ℓ is prime to the characteristic of the curve's field. |
| `DivisorConnectingOnto` | theorem | On the geometric curve the connecting map of the divisor sequence is a homomorphism from the divisors onto the first cohomology of the units, whose kernel is the divisors of functions. |
| `DivisorPairClassMap` | theorem | On the geometric curve, the class of the pair of a divisor is a homomorphism from the divisors of the curve as an object of its site onto the classes of invertible pairs, read as a module over the integers, and its kernel is the divisors of functions. |
| `FrobeniusDivisorPair` | theorem | The pair of the divisor carried along an extension of the geometric Frobenius is the image under the Frobenius of the pair of the divisor. |
| `ChartAutomorphismDivisorConnecting` | theorem | The action of an automorphism of the separable closure that keeps the two geometric charts on the first cohomology of the units carries the connecting image of a divisor of the curve to the connecting image of the divisor carried along it. |
| `GeometricBaseUnitRoots` | theorem | Every unit over the geometric curve has an n-th root among them, n positive. |
| `RootsOfUnityFirstInclusion` | theorem | For n prime to the characteristic, the map the inclusion of the n-th roots of unity in the units induces on first cohomology at the geometric curve is a one-to-one homomorphism onto the classes the n-th power kills. |
| `RootsOfUnityTransportInclusion` | theorem | An automorphism p of the separable closure that keeps the two geometric charts carries the first cohomology of the n-th roots of unity at the geometric curve to itself, and the inclusion of the roots of unity in the units commutes with it. |
| `KummerFirstFrobenius` | theorem | An isomorphism ψ of the first cohomology of the n-th roots of unity with the Kummer classes of level n whose first components are Φ of the induced class of units commutes with every extension p of the Frobenius, when Φ does. |
| `KummerIdentification` | theorem | For n prime to the characteristic and Φ an isomorphism of the first cohomology of the units at the geometric curve with the classes of invertible pairs, the first cohomology of the n-th roots of unity is isomorphic to the Kummer classes of level n by a map whose first components are Φ of the induced class of units. |
| `RootsOfUnityPowerIn` | theorem | The l-th power of an l·n-th root of unity among the functions regular on an object is an n-th root of unity. |
| `RootsOfUnityPowerSheafMap` | theorem | The l-th power is a map of presheaves from the l·n-th roots of unity to the n-th roots of unity. |
| `KummerFirstTransition` | theorem | Isomorphisms ψ(m) of the first cohomology of the m-th roots of unity with the Kummer classes of level m, for every m prime to the characteristic, whose first components are Φ of the induced class of units, turn the l-th power from level l·n to level n into the transition of the Kummer classes. |
| `UnitsFirstPower` | theorem | The map the n-th power of the units induces on their first cohomology at the geometric curve is multiplication by n. |
