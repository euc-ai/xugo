# rational_double_window — the double-window instance of the rational field with the Gaussian field as coefficient field: filler partitions cut by the prime factors of n² + 1, short rows whose denominator is the product of the resonant primes, and the uniform bound of the error at the width 1/10

The chapter holds the arithmetic that the double-window comparison asks of its smallest instance: the base field is the rational field `modular_base`, with one label, and the coefficient field is the Gaussian field `gaussian_field` of `rational_window`, with the two labels identity and conjugation. What it holds is the second and the third of the comparison's three arithmetic hypotheses, the supply of filler partitions `filler_partition_supply` of `phase_schedule` and the supply of short rows `short_row_supply` of `short_row`, and the uniform bound of the double-window error of the rational field that the three hypotheses give.

A filler partition cuts, at every pair of a leaf and a label, a prescribed length t close to the calibration span into fillers, each at least as long as the logarithm of a prime that splits completely in the coefficient field, with multipliers whose product on a leaf is a natural number. Both labels of the Gaussian field restrict to the identity of the rationals, so they carry the same marks and t depends only on the group and on whether the leaf is the leaf 0 or one of the far leaves. One integer per group and class of leaves then serves both labels at once.

`SquarePlusOneBelowTarget` is the arithmetic step, a statement about natural numbers alone. Given an even A and a target t, the largest multiple n of A below exp(t/2) − 1 has log(n² + 1) at most t and within 4·(A + 1)·exp(−t/2) of it, and every prime factor of n² + 1 is congruent to 1 modulo 4 and prime to A. With A twice the product of the forbidden primes of a level, those prime factors are primes outside the forbidden set that split completely in the Gaussian field.

`RationalFillerPartitionSupply` builds the table from it. A prime factor p of n² + 1, counted with its multiplicity, is one step: it gives each of the two labels a filler of length log p on every leaf of its class, and its multiplier there is p itself, the generator of the product of the two primes above p. The last filler of a pair is lengthened by t − log(n² + 1), which the bound of the step keeps below the slack of the calibration, so the lengths add up exactly while the multipliers of the group multiply to n² + 1. The supply holds at every positive width, every truncation and every height; the double-window comparison of the rational field reads it at the width 1/10.

The short rows are explicit. On the band of index n at the ratio exp δ, with lower end z = exp(n·δ), a rational prime p resonates with the near band when the band divided by p lies in it, that is when p lies between z·exp(δ − b) and z, and with the far band when p lies between z·exp(δ − x − b) and z·exp(−x). Both labels restrict to the identity of the rationals, so every prime of the Gaussian field above a resonant odd p is allowed a pole, of order 1 for the near band and of order the number M of far leaves for the far band, whatever its Frobenius element. `rational_row_denominator(b, x, δ, n)` is the product D of the resonant odd primes, each to the order of its band.

`RationalShortRowAdmissible` checks the row 1/D place by place: its order at each prime of the Gaussian field is exactly minus the allowed pole, at either label, which makes it integral away from the resonant primes and at the ramified prime above 2, and its logarithm at both embeddings is −log D. `RationalRowDenominatorSize` is the estimate of log D by the prime number theorem with the proper prime powers removed: at a fixed δ it is z·Δ·(1 − (exp δ − 1)/(exp b − 1)) + o(z), Δ the depth drop, so that it lies between z·(Δ − η) and z·Δ on every large band once δ is small against η. `RationalShortRowSupply` concludes the supply at every positive width and every height. It uses nothing of the arithmetic of a general number field.

`dedekind_critical_line.RationalWindowErrorBound` reads the arithmetic of `rational_window` and the two supplies above at these two fields and the width 1/10.

## Definitions

| Member | Statement |
|---|---|
| `RationalRowDenominatorDef` | `rational_row_denominator`: real → real → real → num → num |

## Members

| Member | Statement |
|---|---|
| `SquarePlusOneBelowTarget` | For an even number A > 0 and a target t with exp(t/2) ≥ 2·(A + 1) there is a multiple n of A such that log(n² + 1) is at most t and falls short of it by at most 4·(A + 1)·exp(−t/2). Every prime factor of n² + 1 is congruent to 1 modulo 4 and does not divide A. — card |
| `RationalFillerPartitionSupply` | For the rational field with the Gaussian field as coefficient field, every positive width b, every truncation k and every height x have a supply of filler partitions. The truncation is not compared with anything: the forbidden primes are avoided by divisibility. — card |
| `RationalShortRowAdmissible` | The inverse of the row denominator is a nonzero element of the Gaussian field. Its order at every prime of that field is exactly minus the pole the band allows there, at either label, so it uses every allowed pole and is integral elsewhere. At both embeddings its logarithm is minus the logarithm of the denominator. — card |
| `RationalRowDenominatorSize` | For every positive width, every tolerance η and every sufficiently small band ratio, on every band from some index on the logarithm of the row denominator is at most the lower end z of the band times the depth drop Δ of the rational field with the Gaussian field as coefficient field, and at least z·(Δ − η). — card |
| `RationalShortRowSupply` | For the rational field with the Gaussian field as coefficient field, every positive width b and every height x have a supply of short rows: on every large band the inverse of the row denominator is a short row at both labels. — card |
