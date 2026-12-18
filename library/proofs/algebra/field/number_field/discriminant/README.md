# discriminant — trace Gram determinants and integer-lattice indices

The number-field discriminant is the signed integer obtained from the trace Gram determinant of an integral basis. An integral basis change has determinant ±1, so its square leaves the discriminant unchanged. The lattice-index and different-norm formulas use its absolute value.

For a tuple obtained by rational linear combinations, bilinearity transforms the original trace Gram matrix `G` to `Uᵀ G U`. Multiplicativity of the determinant and invariance under transposition give the discriminant identity for all such tuples. [Basis change](basis.go)

For a rational basis the trace-dual basis provides coefficients for a right inverse to the Gram matrix. This gives a nonzero discriminant.

## Members

| Member | Statement |
|---|---|
| `DiscriminantDef` | `basis_discriminant`: field_ops(A) → num → (num → A) → A |
| `IntegerFieldDiscriminantDef` | `integer_field_discriminant`: field_ops(A) → int, an integer whose image in F is the discriminant of an integral basis of F |
| `DiscriminantBasisChange` | A rational matrix of linear combinations multiplies the original tuple’s discriminant by the square of its determinant. |
| `DiscriminantNonzero` | The trace-dual basis gives the Gram matrix of a rational basis a right inverse, so its discriminant is nonzero. |
| `IntegralBasisDiscriminantIndependent` | Every integral basis has the same nonzero integer discriminant. Its trace Gram determinant is integral and is preserved by a unimodular basis change. |
| `DiscriminantIndexSquare` | Compare the sublattice basis with an integral basis of the integer ring — card |
| `GaussMonicFactor` | Clear integer denominators and separate contents of the two factors — card |
| `IntegralMinimalPolynomialCoefficients` | An integral monic relation is divisible by the rational minimal polynomial with a monic rational quotient; apply GaussMonicFactor — card |
