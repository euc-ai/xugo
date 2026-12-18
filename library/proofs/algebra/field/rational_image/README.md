# rational_image — the rationals inside a field of characteristic zero

In a field F of characteristic zero the integers map in injectively
(`algebra/ring/characteristic_zero`), and every rational m/n reaches F as
the image of m over the image of n. This chapter is that map: the rational
map `rational_map(F, r)`, its image `rational_image(F)`, a subfield of F,
and `rational_value(F, a)`, which inverts the map on that image. It stands
on the rationals of `real/rational`, a set of reals, which is why it is a
chapter of its own rather than part of characteristic zero: the integer
map needs nothing of ℝ.

## The definitions

| Member | Statement |
|---|---|
| `RationalImageDef` | `rational_image`: field_ops(A) → set(A) |
| `RationalValueDef` | Inverse to the rational embedding only on its image; no assertion about arbitrary host elements |

## The rational map and the rational image

| Member | Statement |
|---|---|
| `RationalMapFraction` | The rational map sends an integer fraction with positive natural denominator to the corresponding fraction in the field. |
| `RationalEmbedding` | The rational map embeds the rationals as a subfield, agrees with the integer map, and has an inverse on its image. |
| `RationalValueRational` | In characteristic zero, `rational_value` takes a point of the rational image to a rational number. |
| `RationalValueAddMul` | In characteristic zero, `rational_value` keeps sums and products of points of the rational image. |
| `RationalValueZeroOneNegOne` | In characteristic zero, `rational_value` takes the field's zero, one and minus one to 0, 1 and -1. |
| `FiniteRationalDenominator` | In a field of characteristic zero, one positive integer scales every element of a finite set of rational elements into the integer image. |
| `IntegerWeightedSumBound` | An integer weighted sum is bounded by the uniform coefficient bound times the sum of absolute weights |
| `RealRationalImage` | The rational image of ℝ is the set of rational reals. |
| `RationalMapIn` | The image of a rational lies in the field. |
| `RationalSumTransport` | A finite sum of rationals is rational and maps to the sum of the images. |
| `RationalPowerTransport` | Convolution powers of c(i)·xⁱ are the images of the real convolution powers of c times xᵐ, and those are rational. |
| `RationalImageRestrict` | A subfield of a field of characteristic zero, read with the field's operations, has the field's rationals. |
| `RationalMapZeroOne` | In characteristic zero the rational map takes 0 and 1 to the field's zero and one. |
| `RationalMapRingHomomorphism` | In characteristic zero the rational map is a ring homomorphism from the rationals into the field. |
| `RationalValueRingHomomorphism` | In characteristic zero `rational_value` is a ring homomorphism from the rationals of the field into ℝ. |
