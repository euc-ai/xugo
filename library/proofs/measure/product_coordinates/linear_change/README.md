# linear_change — the linear change of variables on ℝⁿ, translation and the tiling by unit cubes

The chapter changes variables in real and complex integrals on ℝⁿ along an
invertible affine map, translation among them, and tiles ℝⁿ by the integer
translates of the unit cube for integrals. It reads product Lebesgue
measure, its uniqueness on boxes and the fibre weights of a product measure
from `product_coordinates`, and the determinant from `vector/determinant`.

An invertible affine map x ↦ Mx + a of ℝⁿ is Borel measurable and carries
∣det M∣ times product Lebesgue measure to product Lebesgue measure
(`AffinePreimageMeasure`). The proof is an induction on the dimension: a
column swap brings a nonzero entry to the last pivot, and a Schur
factorization splits the matrix into a block on ℝⁿ and a last row. Their
fibre weights, ∣det∣ of the block on the sections in ℝⁿ and the pivot's
absolute value on the line (`LebesgueAffinePreimage`), multiply through the
product measure (`product_coordinates.ProductFibreWeight`,
`product_coordinates.ReverseFibreWeight`); on boxes this gives the weighted
volume, uniqueness of a measure with given box volumes extends it to the
Borel sets, and translation keeps the weight. Integrals
transfer along such a map, the constant weight passing out of the
integral: this is the linear change of variables for real integrands
(`LinearChange`), and through the real and imaginary parts for complex
ones (`ComplexLinearChange`).

## The linear change of variables

| Member | Statement |
|---|---|
| `LinearChange` | [Proof](linear_change.go) Pulling an integrable function back along an invertible affine map preserves integrability. Multiplying the pullback integral by the absolute determinant recovers the original integral. |
| `AffinePreimageMeasure` | An invertible affine map x ↦ Mx + a of ℝⁿ is Borel measurable, and ∣det M∣ times the measure of the preimage of a Borel set is the measure of the set. |
| `LebesgueAffinePreimage` | [Proof](scalar_affine.go) An affine map x ↦ qx + p of the line with q ≠ 0 scales Lebesgue outer measure by ∣q∣: ∣q∣ times the outer measure of the preimage of a set is the outer measure of the set. |
| `TranslateVolume` | [Proof](affine_volume.go) Translates of a Borel set are Borel sets of the same measure. |
| `AffinePreimageVolume` | An invertible affine map pulls a Borel set back to a Borel set, and ∣det M∣ times its measure is the measure of the set. |
| `ComplexLinearChange` | [Proof](complex_change.go) The linear change of variables for complex integrands: ∣det M∣·∫ f(Mx + a) = ∫ f. |
| `ComplexTranslate` | Translation preserves integrability and integrals of complex functions on ℝⁿ. |

## Cube tiling

| Member | Statement |
|---|---|
| `LatticePointVector` | [Proof](cube_tiling.go) An integer vector of dimension n, read as a real sequence, is a vector of ℝⁿ. |
| `LatticeCountable` | The integer vectors of dimension n form a countable set. |
| `LatticeFloor` | Every point of ℝⁿ lies in the unit cell of an integer vector. |
| `LatticeCellsDisjoint` | The unit cells of two distinct integer vectors are disjoint. |
| `ClosedCubeBorel` | The closed unit cube [0, 1]ⁿ is a Borel set. |
| `CubeFaceNull` | The face of [0, 1]ⁿ where a coordinate j < n reaches 1 is a Borel null set. |
| `CubeBoundaryNegligible` | An integrable function has the same integral over [0, 1]ⁿ and over [0, 1)ⁿ. |
| `HalfOpenCubeTranslatesTile` | The integer translates of [0, 1)ⁿ tile ℝⁿ for integrals: the integrals of h(· + k) over [0, 1)ⁿ sum over the integer vectors k of dimension n to the integral of h. |
| `CubeTranslatesTile` | The same for the closed unit cube [0, 1]ⁿ. |
| `ClosedUnitCubeMeasure` | The closed unit cube [0, 1]ⁿ has measure 1. |
