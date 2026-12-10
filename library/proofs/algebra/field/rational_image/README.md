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
| `RationalIntegerFraction` | Every rational is a native integer divided by a positive natural. |
| `RationalMapFraction` | The rational map sends an integer fraction with positive natural denominator to the corresponding fraction in the field. |
| `RationalEmbedding` | The rational map embeds the rationals as a subfield, agrees with the integer map, and has an inverse on its image. |
| `RationalValueRational` | In characteristic zero, `rational_value` takes a point of the rational image to a rational number. |
| `RationalValueAddMul` | In characteristic zero, `rational_value` keeps sums and products of points of the rational image. |
| `RationalValueZeroOneNegOne` | In characteristic zero, `rational_value` takes the field's zero, one and minus one to 0, 1 and -1. |
| `RationalCommonDenominator` | A finite set of rationals has a common positive integer denominator. |
| `FiniteRationalDenominator` | In a field of characteristic zero, one positive integer scales every element of a finite set of rational elements into the integer image. |
| `IntegerWeightedSumBound` | An integer weighted sum is bounded by the uniform coefficient bound times the sum of absolute weights |
