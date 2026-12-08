# curve_tate_module — the Tate module of the classes of degree zero of a curve over the algebraic closure of a finite field: its rank, the divisibility of the classes, the Kummer classes as its finite levels, and the Frobenius on it

The geometric curve of [geometric_curve](../geometric_curve/README.md) has a group of classes of degree zero, a torsion group on which the Frobenius acts by transport. For a prime ℓ other than the characteristic its Tate module is free of rank twice the genus over the ℓ-adic integers. Its rank is read off the class numbers of the curve over the finite extensions of the constants ([numerator_companion](../numerator_companion/README.md), [tate_module](../../algebra/module/tate_module/README.md)). The same group is divisible by ℓ, by an argument on the curve, so its ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r. That argument is one file, `pic_divisible.go`, read from top to bottom: the classes [P − Q] of almost all closed points lie in one coset of the ℓ-th powers, and with a pole of order prime to ℓ at each of the finitely many others the classes of degree zero are ℓ-th powers. The Kummer classes of [kummer_pair](../kummer_pair/README.md) at the levels ℓ^j are these torsion groups, and their inverse limit is the Tate module.

Weil's trace theorem, `FrobeniusTraceOnTateModule`, says that the trace of the m-th power of the Frobenius on the Tate module is q^m + 1 minus the number of points over the extension of degree m. It is stated here and not proved from the members above: every known proof uses an object of dimension greater than one, a Jacobian or the product of the curve with itself. From it the characteristic polynomial of the Frobenius is the numerator of the zeta function, by the recurrence that traces and coefficients satisfy; that its eigenvalues have the modulus the Riemann hypothesis gives is [weil_curve](../weil_curve/README.md)'s (`FrobeniusEigenvalueModulus`).

To read the exact statements and dependencies, run `xugo query family scheme/curve_tate_module`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GeometricPicZeroTateRank` | theorem | For a prime ℓ other than the characteristic, the classes of degree zero have finite ℓ-torsion and a Tate module free of rank twice the genus. |
| `PrimaryFixedClassTower` | theorem | Along the levels m·ℓ^j the classes of ℓ-power order the Frobenius power fixes number ℓ^(c + 2g·j), and every class of ℓ-power order is fixed at one of them. |
| `PrimaryFixedClassCount` | theorem | The classes of ℓ-power order the r-th power of the Frobenius fixes number ℓ to the valuation at ℓ of the class number of the level r. |
| `PointClassCofiniteCoset` | theorem | For a prime ℓ other than the characteristic and a closed point Q, the classes [P − Q] of all but finitely many closed points P lie in the coset of [R − Q] modulo ℓ-th powers, for a closed point R. |
| `PicZeroDivisibleFromCoset` | theorem | If the classes [P − Q] of the closed points outside a set E lie in the coset of [R − Q] modulo ℓ-th powers, and each point of E carries a function with a pole of order ℓn + 1 there and order zero at the rest of E, every class of degree zero is an ℓ-th power. |
| `GeometricPicZeroDivisible` | theorem | For a prime ℓ other than the characteristic, the classes of degree zero are divisible by ℓ, and their ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r. |
| `PicModuloPrimePowers` | theorem | For a prime ℓ other than the characteristic, a class is an ℓ^r-th power exactly when ℓ^r divides its degree, the classes modulo ℓ^r-th powers form the cyclic group of order ℓ^r, and the Frobenius fixes every coset. |
| `GeometricKummerTower` | theorem | The Kummer classes of the levels ℓ^j, read as modules over the integers, form a tower under the transitions. |
| `KummerTateModule` | theorem | The inverse limit of the Kummer classes of the levels ℓ^j is the Tate module of the classes of degree zero, compatibly with the Frobenius. |
| `FrobeniusTraceOnTateModule` | card | Weil's trace theorem: the trace of the m-th power of the Frobenius on the Tate module is q^m + 1 minus the number of points over the extension of degree m. — card |
| `FrobeniusCharacteristicPolynomialTate` | card | The reciprocal characteristic polynomial of the Frobenius on the Tate module is the numerator of the zeta function. — card |
