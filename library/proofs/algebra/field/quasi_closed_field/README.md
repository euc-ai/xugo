# quasi_closed_field — the quasi-algebraically closed fields, over which a form in more variables than its degree has a nontrivial zero: Tsen's theorem, finite extensions, and surjectivity of the norm

A field is quasi-algebraically closed, the property C₁ of Lang, when every form of positive degree d in more than d variables has a zero other than the origin: `quasi_closed_field`. A form is a `homogeneous_polynomial` of [homogeneous_polynomial](../../ring/polynomial/homogeneous_polynomial/README.md), a polynomial in the variables 0, …, n all of whose monomials have degree d, and its value at a point is `polynomial_value`.

The chapter rests on one fact of algebraic geometry over an algebraically closed field: r forms of positive degree in more than r variables have a common nontrivial zero. Tsen's theorem follows by the method of undetermined coefficients: a form of degree d over k[t] whose coefficients have degree at most c, evaluated at polynomials of degree at most s with unknown coefficients in k, vanishes when its coefficients in t up to degree c + d·s do, and already at s = c these c + d·c + 1 forms over k are fewer than the (n + 1)(c + 1) unknowns, d being at most n; a form over k(t) is a nonzero multiple of one over k[t], with the same zeros. A finite extension of a quasi-algebraically closed field is quasi-algebraically closed, by taking the norm of a form after writing the variables in a basis, and the norm of a finite extension of such a field is onto, by the form N(x) − a·yᵐ in one variable more than its degree. Both read the norm as a form: in a basis of an extension of degree m the norm is a form of degree m in the coordinates, the determinant of the matrix of multiplication, whose entries are linear forms, and substituting the coordinates of a form of degree d over L makes the norm of its value a form of degree d·m over K (`FieldNormForm`). The forms built from forms it reads — finite products, determinants, linear forms, substitution — are [homogeneous_polynomial](../../ring/polynomial/homogeneous_polynomial/README.md)'s.

The function field of a curve of [algebraic_curve](../../../scheme/algebraic_curve/README.md) over an algebraically closed field of constants is a finite extension of the rational functions in its coordinate, so it is quasi-algebraically closed too (`CurveFunctionFieldQuasiClosed`).

These are what Galois cohomology needs to know of the function field of a curve over an algebraically closed field: with them the multiplicative group has no cohomology above degree zero, in [galois_cohomology](../galois_cohomology/README.md).

To read the exact statements and dependencies, run `xugo query family algebra/field/quasi_closed_field`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `QuasiClosedFieldDef` | definition | A field over which every form of positive degree in more variables than its degree has a nontrivial zero. |
| `FormsCommonZero` | theorem | Over an algebraically closed field, r forms of positive degree in more than r variables have a common nontrivial zero: the generic point of a prime ideal holding them and missing a variable (projective_form_pair), carried down to the field. |
| `PolynomialRingFormZero` | theorem | Over an algebraically closed field k and t transcendental over k, a form of positive degree d over k[t] in more than d variables has a nontrivial zero in k[t]. |
| `TsenTheorem` | theorem | Tsen: the field of rational functions in one variable over an algebraically closed field is quasi-algebraically closed: a form over k(t) is a nonzero multiple of one over k[t] (`PolynomialRingFormZero`). |
| `QuasiClosedFiniteExtension` | theorem | A finite extension of a quasi-algebraically closed field is quasi-algebraically closed. |
| `CurveFunctionFieldQuasiClosed` | theorem | Tsen's theorem for a curve: the function field of a curve over an algebraically closed field of constants is quasi-algebraically closed. |
| `FieldNormForm` | theorem | For a finite extension L of K, the norm of the value of a form of degree d over L at a point of K is the value of a form of degree d·[L:K] over K. |
| `QuasiClosedNormSurjective` | theorem | The norm of a finite extension of a quasi-algebraically closed field takes every value of the base. |
