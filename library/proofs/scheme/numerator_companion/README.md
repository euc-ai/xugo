# numerator_companion — the companion matrix of the numerator of the zeta function of a curve over a finite field: an integer matrix with the traces of Frobenius, whose powers give the class numbers over the extensions of the constants and their ℓ-adic growth

The numerator P of the zeta function of a smooth curve of genus g over a field of q elements is a polynomial of degree 2g with integer coefficients and constant term one ([curve_zeta](../curve_zeta/README.md)). `curve_integer_numerator` is P with its coefficients read as integers, and `curve_numerator_matrix` is its companion matrix C, a 2g by 2g integer matrix whose reciprocal characteristic polynomial, in the sense of [characteristic_polynomial](../../algebra/module/characteristic_polynomial/README.md), is P.

The matrix is built from the zeta function alone, and it has every numerical property a Frobenius acting on a first cohomology group would have. Its determinant is q^g, and the trace of its m-th power is q^m + 1 − N(m), where N(m) is the number of points over the extension of degree m (`NumeratorCompanionTraces`): Newton's identities turn the recurrence between P and the point counts into this. The class number of the curve over the extension of degree r of the constants is det(I − C^r) (`ExtensionClassNumberDeterminant`), since that class number is the value at 1 of the numerator of the extended curve, whose reciprocal roots are the r-th powers.

A prime ℓ not dividing q does not divide det C = q^g either, and the class numbers over the extensions are the positive integers det(I − C^r), so the growth of [characteristic_polynomial](../../algebra/module/characteristic_polynomial/README.md) applies to them (`IntegerDeterminantMultiplicityGrowth`): a power C^m is the identity modulo ℓ², and from there each further ℓ-th power multiplies det(I − C^r) by $\ell^{2g}$ times a factor congruent to one modulo ℓ, while a degree prime to ℓ multiplies it by a factor prime to ℓ. Hence the ℓ-adic valuation of the class number over the extension of degree b·m·ℓ^j is c + 2g·j for every b prime to ℓ (`ClassNumberGrowth`). This linear growth of slope 2g is what a count needs to show that the ℓ-adic Tate module of the class group over the algebraic closure has rank 2g, by [tate_module](../../algebra/module/tate_module/README.md).

The statements share the chapter's table of abbreviations. «curve», «genus», «numerator», «count», «picZero», «integerNumerator» and «companion» name the curve and its invariants, «integerQ» the number q of constants as an integer, and «companionPower»(r) the r-th power of C. For the curve with its constants extended to degree r, «extendedCurve»(r), «extendedGenus»(r), «extendedCount»(r), «extendedPicZero»(r), «extendedIntegerNumerator»(r) and «extendedCompanion»(r) name the same objects, built from «constants»(r), the field of q^r elements, and «composite»(r), the composite of the function field K with it.

To read the members’ exact statements and dependencies, run `xugo query family scheme/numerator_companion`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `CurveIntegerNumeratorDef` | definition | The numerator of the zeta function of a curve with its coefficients read as integers. |
| `CurveNumeratorMatrixDef` | definition | The companion matrix of the integer numerator, of size twice the genus. |
| `NumeratorIntegerCoefficients` | proved | The integer numerator maps back to the numerator, has constant term one and vanishes above degree 2g. |
| `NumeratorCompanionTraces` | proved | The reciprocal polynomial of the companion matrix is the integer numerator, its determinant is q^g, and the trace of its m-th power is q^m + 1 − N(m). |
| `ExtensionClassNumberDeterminant` | proved | For r > 0, the class number of the curve over the extension of degree r of the constants is det(I − C^r). |
| `ClassNumberGrowth` | proved | For a prime ℓ not dividing q there are m and c such that the class number over the extension of degree b·m·ℓ^j has ℓ-adic valuation c + 2g·j for every b prime to ℓ. |
