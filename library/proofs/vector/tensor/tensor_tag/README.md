# tensor_tag — the p-adic size of the coefficients of Dwork's exponential

A formal power series over ℂ in variables indexed by a set is a function of exponent vectors. For a series X without constant term, `tag_phase` computes the exponential of uX degree by degree, with the coefficients uʲ/j! of `tag_coeff`. `tag_place` fixes a number field in ℂ, a prime p, a place v above p and a root u of uᵖ⁻¹ = −p in the field. `tag_slope` bounds every nonzero coefficient of a series by its degree in one variable: the logarithmic absolute value at v of the coefficient at an exponent vector a is at most −a(s)(p−1)log(p)/p². `DworkEstimate` states this bound for the exponential of u(Z − Zᵖ).

## Definitions

| Member | Statement |
|---|---|
| `TagCoeffDef` | `tag_coeff`: complex → num → complex |
| `TagSlopeDef` | `tag_slope`: field_ops(complex) → set(complex) → num → num → ((num → num) → complex) → bool |
| `TagPlaceDef` | `tag_place`: field_ops(complex) → set(complex) → num → complex → bool |
| `TagPhaseDef` | `tag_phase`: set(num) → complex → ((num → num) → complex) → (num → num) → complex |

## Members

| Member | Statement |
|---|---|
| `DworkEstimate` | The degree j coefficient of exp(u(Z − Zᵖ)) has p-adic valuation at least j(p−1)/p² for uᵖ⁻¹ = −p. — card |
