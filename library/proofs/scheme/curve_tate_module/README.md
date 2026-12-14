# curve_tate_module — the classes of degree zero of a curve over the algebraic closure of a finite field: the rank of their Tate module and their divisibility by ℓ

The geometric curve of [geometric_curve](../geometric_curve/README.md) has a group of classes of degree zero, a torsion group on which the Frobenius acts by transport. For a prime ℓ other than the characteristic, two theorems of [tate_module](../../algebra/module/tate_module/README.md), stated for any abelian group, apply to it. The classes the r-th power of the Frobenius fixes are those of the curve over the extension of degree r of the constants, det(I − Cʳ) in number for the companion matrix C of the numerator of the zeta function ([numerator_companion](../numerator_companion/README.md)), so the Tate module is free of rank twice the genus (`GeometricPicZeroTateRank`, by `FixedPointDeterminantTateRank`). The classes of degree zero are the classes of the combinations of closed points of degree zero, the coset fibres of the closed points modulo ℓ-th powers are constructible, hence finite or cofinite, and at each point of a finite set a function has a pole of order prime to ℓ there and order zero at the others ([regular_point](../regular_point/README.md)); so the classes are ℓ-th powers, and with the rank their ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r (`GeometricPicZeroDivisible`, by `CofiniteFibreDivisible` and `DivisibleTorsionLayers`). Both are proved on the curve, with no Jacobian.

To read the exact statements and dependencies, run `xugo query family scheme/curve_tate_module`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GeometricPicZeroTateRank` | theorem | For a prime ℓ other than the characteristic, the classes of degree zero have finite ℓ-torsion and a Tate module free of rank twice the genus: the companion-determinant theorem of tate_module at the classes of degree zero, their Frobenius and the companion matrix of the numerator of the zeta function. |
| `GeometricPicZeroDivisible` | theorem | For a prime ℓ other than the characteristic, the classes of degree zero are divisible by ℓ, and their ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r: the cofinite-fibre theorem of tate_module at the classes of degree zero and the closed points, the torsion layers following from the rank of the Tate module. |
