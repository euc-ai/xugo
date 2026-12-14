# complex_matrix — pointwise complex matrix determinants and Hermitian positive inverses

`complex_matrix` gathers pointwise linear-algebraic facts on complex matrices that depend on neither manifolds nor contour integration. It defines the conjugate transpose `complex_matrix_adjoint(M)`.

The cards establish the realified determinant identity `det_ℝ(M_ℝ) = |det_ℂ(M)|²` (`RealifiedDeterminant`) and invertibility and self-adjointness of the cofactor inverse of any strictly positive definite Hermitian matrix (`HermitianPositiveInverse`). Contour-integral Riesz spectral projections live in `complex/cauchy_integral`.

To read the exact statements and dependencies, run `xugo query family complex/complex_matrix`.

## Definitions

| Entry | What it defines |
|---|---|
| `ComplexMatrixAdjointDef` | Definition of `complex_matrix_adjoint(M)`: entry `(i, j)` is `complex_conj(M(j, i))` |

## Cards

| Entry | What it says |
|---|---|
| `RealifiedDeterminant` | The real determinant of the interleaved realification of a `k × k` complex matrix equals `\|det(M)\|²` — card |
| `HermitianPositiveInverse` | A strictly positive definite Hermitian `r × r` complex matrix has nonzero determinant and its cofactor inverse is a Hermitian two-sided inverse — card |
