# curve_etale_first_cohomology — the first étale cohomology of a curve over the algebraic closure of a finite field: Hilbert 90 for the rational units and the units' as the classes of invertible pairs

The first half of the chapter stays in degree one, where cohomology is Čech cohomology and a short exact sequence gives six terms ([first_cech_sequence](../../../../category/site/cech/first_cech_sequence/README.md)). The rational units have no first cohomology, by Hilbert's Theorem 90 on the function field. So the first cohomology of the units is the divisors modulo the divisors of functions, the group of classes of invertible lattice pairs, compatibly with the Frobenius (`FirstCohomologyOfUnits`). Three facts about the roots of unity over the curve serve the Kummer sequences of [curve_etale_cohomology](../curve_etale_cohomology/README.md): every power of a prime other than the characteristic is prime to it, every unit over the curve has n-th roots, and the l-th power carries the l·n-th roots of unity to the n-th.

To read the exact statements and dependencies, run `xugo query family scheme/etale/curve/curve_etale_first_cohomology`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `RationalUnitsFirstVanishing` | theorem | The first cohomology of the units of the function field vanishes over every object, by Hilbert's Theorem 90. |
| `RationalUnitsCechExact` | theorem | Čech exactness of the units on the field site in a degree carries to the rational units on the curve site in that degree, through the generic fibre. |
| `FirstCohomologyOfUnits` | theorem | The sections of the units over the curve are the nonzero constants, and their first cohomology is the group of classes of invertible lattice pairs, compatibly with the Frobenius. |
| `PrimePowerPrimeToCharacteristic` | theorem | For a prime ℓ not dividing the number of constants, every power of ℓ is prime to the characteristic of the curve's field. |
| `DivisorConnectingOnto` | theorem | On the geometric curve the connecting map of the divisor sequence is a homomorphism from the divisors onto the first cohomology of the units, whose kernel is the divisors of functions. |
| `DivisorPairClassMap` | theorem | On the geometric curve, the class of the pair of a divisor is a homomorphism from the divisors of the curve as an object of its site onto the classes of invertible pairs, read as a module over the integers, and its kernel is the divisors of functions. |
| `FrobeniusDivisorPair` | theorem | The pair of the divisor carried along an extension of the geometric Frobenius is the image under the Frobenius of the pair of the divisor. |
| `ChartAutomorphismDivisorConnecting` | theorem | The action of an automorphism of the separable closure that keeps the two geometric charts on the first cohomology of the units carries the connecting image of a divisor of the curve to the connecting image of the divisor carried along it. |
| `GeometricBaseUnitRoots` | theorem | Every unit over the geometric curve has an n-th root among them, n positive. |
| `RootsOfUnityPowerIn` | theorem | The l-th power of an l·n-th root of unity among the functions regular on an object is an n-th root of unity. |
