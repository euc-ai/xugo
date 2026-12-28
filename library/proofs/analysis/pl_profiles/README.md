# pl_profiles — piecewise linear profiles and their convolutions

A profile is a function on the plane that is, at each point, the least of the maxima of a finite nonempty family of finite nonempty tables of taps, a tap being an affine function u·x + u(2) written as one vector. `ProfileTables` and `ProfileFromTables` read a profile as such a family and build one from it, with the minimum taken over the image of the family, and `TapMaximumImage` reads a table's maximum as the supremum of its taps' values. The chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

`LatticeProfile` proves each closure property as a statement of its own read through the tables, and reads the Lipschitz bound from `ProfileLipschitz`. For negation, take every choice of one tap from each table: the table of the negated choices has as maximum minus the chosen value it makes smallest, and a choice of maximizing taps reaches minus the least maximum, so the negated choice tables give the negated profile. For addition, the sums of a table of each give the sum, the maximum of a sum table being the sum of the maxima. The change of argument x ↦ a + r x moves each tap to the tap with slope r times its own and its old value at a as intercept, so the moved tables give the profile at a + r x. For `ProfileLipschitz`, each tap moves by at most its slope norm times the distance (`TapLipschitz`), so the largest slope norm of any table bounds the difference of two values by the distance of their points.

`ProfileConvolution` reads each input as the least of the maxima of finitely many tables. The lower bound at one point gives a lower bound at every point, through the Lipschitz bound of the second profile, and carries over to each pair of tables, one from each input, so `MatchingTaps` gives each pair a table whose maximum is the pair's convolution, attained. The convolution of the two profiles is the least of these maxima over the finitely many pairs: the finite minimum is the one exchange with the infimum over splits the proof needs. A uniform perturbation is compared with the original at the same split, in each direction, so the two error bounds add.

## Definitions

| Member | Statement |
|---|---|
| `TapMaximumDef` | `tap_maximum`: set(num → real) → (num → real) → real |
| `PlProfileDef` | `pl_profile`: ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `ProfileLipschitz` | A piecewise-linear profile is Lipschitz on the plane. |
| `LatticeProfile` | Finite piecewise-linear profiles are globally Lipschitz and closed under addition, negation, translation, reflection and scalar changes of argument. |
| `TapMaximumImage` | The maximum of a table at a point is the supremum of the values its taps take there. |
| `TapLipschitz` | A tap is Lipschitz on the plane with the norm of its slope as constant. |
| `ProfileTables` | A profile is, on the plane, the least of the maxima of a finite nonempty family of finite nonempty tables, the minimum taken over the image of the family. |
| `ProfileFromTables` | A function that is, on the plane, the least of the maxima of a finite nonempty family of finite nonempty tables is a profile. |
| `MatchingTaps` | The infimal convolution of two finite affine maxima, bounded below at one point, is attained at every point and is a finite affine maximum. Each output slope has matching barycentric representations on the two input tables, with the two weighted intercepts added. |
| `ProfileConvolution` | A convolution of piecewise-linear profiles bounded below at one point is everywhere finite, attained and piecewise linear. Uniform perturbations add their error bounds. |
