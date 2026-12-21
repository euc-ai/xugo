# polar_coordinates — integration over the plane in polar coordinates and the volumes of discs

The chapter integrates over the plane in polar coordinates and reads off
the area of a disc and the volume of the convex body built from intervals
and discs. It reads product Lebesgue measure and Lebesgue measure on the
Borel line from `product_coordinates`, and how an affine map of the line
scales Lebesgue measure from `linear_change`
(`linear_change.LebesgueAffinePreimage`).

The polar-coordinate formula (`PlanePolar`) reads the plane as pairs of
reals, the product of two copies of Lebesgue measure on the Borel line
being planar Lebesgue measure (`PlanarLineProduct`). The shear y = xu
carries weight ∣x∣, and the slope u = tan a has density $\frac{1}{1 + u^2}$,
so on the open half-circle chart −π/2 < a < π/2 the signed radius
$r = \frac{x}{\cos a}$ carries weight ∣r∣, the square of the cosine from the
shear and the slope density cancelling. Negative radii fold onto positive
ones by a half turn, and the two half-circles join into one turn by the
2π-periodicity of cos and sin. The area of a disc is read off in polar
coordinates (`DiscMeasure`).

## Definitions

| Member | Statement |
|---|---|
| `PolarDirectionDef` | `polar_direction`: real → (num → real) |

## Polar coordinates

| Member | Statement |
|---|---|
| `PlanePolar` | [Proof](plane_polar.go) The integral of a planar integrable function is the integral over the positive radius r of r times its integral over a full turn. |
| `PlanarLineProduct` | [Proof](plane_line_product.go) The coordinate pairing map from two real lines is measurable, and the pushforward of their Borel Lebesgue product measure is planar coordinate Lebesgue measure. |

## Volumes of bodies

| Member | Statement |
|---|---|
| `DiscMeasure` | [Proof](body_volumes.go) The closed disc of radius b in ℝ² has area πb². |
| `IntervalDiscBody` | The product of the intervals [−α(i), α(i)], i < s, and the discs of radius β(l), l < t, in ℝ^{s+2t} is a convex Borel set, symmetric about 0, of volume Π 2α(i) · Π πβ(l)². |
