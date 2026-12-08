# homogeneous_polynomial — forms: the homogeneous polynomials of one degree over a commutative ring

A form of degree d in the variables up to n over a ring R is a polynomial each of whose monomials has degree d. This chapter holds the definition, with its two parts stated as laws that proofs cite in place of the unfolded definition; the forms of one degree and their closure under sums, negatives, products and powers, finite products, determinants and substitution, and the linear forms; the part of a polynomial of one degree and how multiplying by a form moves the parts, and the truncation at a degree; carrying a form's coefficients along a map that keeps zero, a ring homomorphism among them; the degree of a form over the polynomials evaluated at polynomials; how the value of a form scales with the point, and the ratios and numerators that follow; partial derivatives, Euler's identity and homogenization; evaluation at a point of a field as a ring homomorphism; and the gradient of a polynomial at a point. A polynomial of degree at most B lies in the ideal finitely many forms generate, the set of their combinations (submodule.SpanFamilyCombinations), with cofactors of degree at most B. Over an infinite integral domain that membership is read pointwise, and the ideal is prime exactly when degree-bounded pointwise conditions hold — the reading the elementarity step can carry between algebraically closed fields. The projective curves (projective_curve and the chapters built on it) read their equations as forms from here.

## Members

| Member | Statement |
|---|---|
| `HomogeneousPolynomialDef` | `homogeneous_polynomial`: ring_ops(A) → num → num → ((num → num) → A) → bool |
| `FormPolynomial` | a form is a polynomial in the variables up to n |
| `FormBound` | a form of degree d in the variables up to n has degree at most d in the n + 1 variables below n + 1 |
| `FormDegree` | every monomial at which a form is nonzero has the form's degree |

## Forms

| Member | Statement |
|---|---|
| `FormMonomial` | a coefficient at one monomial of the variables up to n is a form of the monomial's degree |
| `FormConstant` | a constant is a form of degree zero |
| `FormVariable` | the variable Xᵢ, i ≤ n, is a form of degree one |
| `FormSum` | the sum of two forms of degree d is a form of degree d |
| `FormNeg` | the negative of a form of degree d is a form of degree d |
| `FormsAdditive` | the forms of degree d hold zero and are closed under sums |
| `FormProduct` | the product of forms of degrees d and e is a form of degree d + e |
| `FormPower` | the j-th power of a form of degree d is a form of degree d·j |
| `FormFiniteProduct` | a finite product of forms of degrees d(i) is a form of degree Σ d(i) |
| `FormDeterminant` | the determinant of a square matrix of forms of degree d is a form of degree d times its size |
| `LinearForm` | a finite linear combination Σ x(j(e))·c(e) of the coordinates up to n is the value of a form of degree one |
| `FormComposition` | substituting forms of degree e for the variables of a form of degree d gives a form of degree e·d |
| `FormCoefficientMap` | carrying a form's coefficients along a map that keeps zero and takes them into T gives a form of the same degree |
| `CarriedForm` | carrying a form's coefficients along a ring homomorphism gives a form of the same degree |
| `FormCommonDenominator` | a form over a subfield B of L, B the fraction field of the subring S, times a nonzero c ∈ S is a form over S of the same degree |
| `MonomialValueDegree` | a monomial evaluated at polynomials of degree at most s has degree at most s times its own degree |
| `FormValueDegree` | a form of degree d over the polynomials, with coefficients of degree at most c, evaluated at polynomials of degree at most s, has degree at most c + d·s |
| `FormPart` | the part of degree s of a polynomial in the variables up to n is a form of degree s |
| `FormOwnPart` | a form of degree s is its own part of degree s |
| `FormTimesPart` | multiplying a polynomial by a form of degree e moves its part of degree s to degree s + e |
| `FormTimesLowPart` | the product of a polynomial with a form of degree e has no part below degree e |
| `FormTimesTruncation` | multiplying a polynomial Q by a form F of degree e, the part of F·Q of degree at most b is F times the terms of Q of degree at most b − e |
| `FormScaling` | a form of degree d, evaluated with every value scaled by c, scales by c^d |
| `FormZeroScaling` | a form vanishing at a point vanishes at the point scaled by any c |
| `FormRatioScaling` | for forms H of degree r and P of degree r·a, a value v with v·H(y)^a = P(y) has v·H(y·c)^a = P(y·c): the ratio P/H^a does not change with the point's scale |
| `FormNumerators` | P·H^d + Q·H^c and P·Q are forms of degree r·(c + d), the numerators of P/H^c + Q/H^d and (P/H^c)·(Q/H^d), with those values at a point |
| `MixedMonomialForm` | $X_i \cdot X_j^{r-1}$ is a form of degree r with value $y(i) \cdot y(j)^{r-1}$ at a point y |
| `VariableMonomialDegree` | the monomial of a variable i ≤ n has degree one over the variables up to n |
| `PartialOfForm` | the partial derivative of a form of degree d is a form of degree d − 1 |
| `EulerIdentity` | Σ xᵢ·∂P/∂Xᵢ(x) = d·P(x) for a form P of degree d over a subset k of a commutative ring R and a point x of R |
| `HomogenizedForm` | the homogenization $\sum f(i) \cdot F^i \cdot G^{m-i}$ of f at two forms of degree d is a form of degree d·m |
| `GradientCoordinateVector` | the gradient at a point of M of a polynomial over k, its partials' values up to n and zero past n, is a coordinate vector |
| `GradientScaling` | the gradient of a form of degree d at y·c is $c^{d-1}$ times its gradient at y |
| `EulerGradientKernel` | at a zero b of a form, the gradient lies in the kernel of v ↦ Σᵢ b(i)·v(i) |
| `VariableMinusOneGradient` | the gradient of X_j − 1 at a point of M is the coordinate vector of j |

## Evaluation at a point

| Member | Statement |
|---|---|
| `EvaluationRingHom` | evaluation at a point whose coordinates up to n lie in M is a ring homomorphism from the polynomials over k to M |

## Ideals generated by forms

| Member | Statement |
|---|---|
| `PolynomialBoundUpTo` | a polynomial has degree at most d in the n + 1 variables below n + 1 exactly when it is a polynomial in the variables up to n whose monomials where it is nonzero have degree at most d |
| `PolynomialBoundTopForm` | a polynomial of degree at most B > 0 is one of degree at most B − 1 plus a form of degree B |
| `BoundedIdealMembership` | a polynomial of degree at most B lies in the ideal forms of degrees d(j) generate exactly when it is a combination of them with each cofactor of degree at most B − d(j) |
| `PointwiseIdealMembership` | over an infinite integral domain, a polynomial of degree at most B lies in the ideal finitely many forms generate exactly when at every point it is Σ P(j)(x)·H(j)(x) for cofactors of degree at most B |
| `FormIdealPrimeCriterion` | over an infinite integral domain, the ideal finitely many forms generate is prime exactly when 1 is no pointwise combination with constant cofactors and, at every degree bound D, a product of polynomials of degree at most D that is a pointwise combination at degree 2D has a factor that is one at degree D |
