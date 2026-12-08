# curve_lefschetz — the Lefschetz trace formula of a curve over a finite field: the characteristic polynomial of the Frobenius on the first ℓ-adic cohomology is the numerator of the zeta function, and the number of points is the alternating sum of the traces

The two statements the étale cohomology of a curve was built for. The geometric curve has ℓ-adic cohomology in degrees zero, one and two, free of ranks 1, 2g and 1 ([curve_etale_cohomology](../curve/curve_etale_cohomology/README.md)), and the Frobenius acts on it. On the first cohomology its reciprocal characteristic polynomial is the numerator of the zeta function of the curve over its field of constants, the polynomial [curve_zeta](../../curve_zeta/README.md) proves rational with integer coefficients; and the number of points of the curve over the extension of degree m of the constants is the trace of the m-th power of the Frobenius in degree zero, minus that in degree one, plus that in degree two.

Both stand on Weil's trace theorem, stated in [curve_tate_module](../../curve_tate_module/README.md) and not proved there: the first cohomology is the Tate module of the classes of degree zero, compatibly with the Frobenius, and the trace of the Frobenius on the Tate module is what that theorem gives. The comparison itself, and the cohomology in degrees zero and two, do not depend on it.

The theorem members are cards. To read their exact statements and dependencies, run `xugo query family scheme/etale/curve_lefschetz`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `FrobeniusCharacteristicPolynomial` | card | The reciprocal characteristic polynomial of the Frobenius on the first ℓ-adic cohomology of the geometric curve is the numerator of the zeta function. — card |
| `LefschetzTraceFormulaCurve` | card | The number of points over the extension of degree m is the alternating sum of the traces of the m-th power of the Frobenius on the ℓ-adic cohomology in degrees zero, one and two. — card |
