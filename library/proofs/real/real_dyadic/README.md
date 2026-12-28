# real_dyadic — dyadic numbers, equality modulo a power of two up to an error, and the clipped product of dyadic expansions

A real number x is dyadic at precision h when 2^h·x is an integer and x is at most 2^h in size (`RealDyadicDef`), and x is near y modulo 2^h within an error e when x − y differs from an integer multiple of 2^h by at most e (`RealNearDef`). The chapter proves the arithmetic of the two notions and one estimate stated in them, the clipped product. The disk compression, the families under `graph/port_map/disk_compression`, measures its errors in these terms.

A product of dyadic numbers is dyadic at the sum of the precisions (`DyadicMul`, `DyadicProduct`), and a sum of at most 2^m dyadic numbers of precision h is an integer once scaled by 2^h, at most $2^{h + m}$ in size (`DyadicSum`). Nearness survives a sum whose weights are dyadic (`NearWeightedSum`) and composes, the errors adding (`NearCompose`). An integer that is near a sum of terms 2^e·t, with bounded integers t, is exactly the part of that sum whose exponents lie in a window [−a, b), plus one bounded integer times 2^b and another times $2^{-a}$ (`DyadicWindowSplit`).

The clipped product (`ClipProduct`) takes at most N numbers, each at most $2^{C w}$ in size and expanded in at most $2^{C w}$ terms 2^e·v with integers v at most $2^{C w}$ in size, and scales their product by 2^d with d ≤ 0. Multiplied out, the product is a sum over the choices of one term from each expansion. Call an exponent e deep when 2e ≤ −L·w. Once 8B(C + 2) ≤ L, the scaled product is within $2^{-C w N}$ modulo 2 of the sum of the clipped products alone: those with d ≥ −L·w·N, at most N/B factors at a deep exponent and a total exponent d + Σ e at most 0. The two kinds of choice left out are met apart. The choices with more than N/B deep factors sum to little, because the deep part of each factor is small (`ClipFactorBounds`, `IndexedProductsTail`); a term with a positive total exponent is an even integer and vanishes modulo 2 (`DyadicPositiveVanish`).

The last section adds nearness up: term by term over a finite set (`NearSum`), and between a sum and a second sum whose terms lie in fibres over the terms of the first (`NearFibres`).

## Definitions

| Member | Statement |
|---|---|
| `RealDyadicDef` | `real_dyadic`: num → real → bool |
| `RealNearDef` | `real_near`: num → real → real → real → bool |

## Members

### Dyadic numbers and nearness ([dyadic.go](dyadic.go))

| Member | Statement |
|---|---|
| `DyadicMul` | A product of two dyadic numbers is dyadic, at the sum of the two precisions. |
| `DyadicProduct` | A finite product of dyadic numbers of one precision is dyadic, at that precision times the number of factors. |
| `DyadicSum` | A sum of at most 2^m dyadic numbers of precision h is an integer once scaled by 2^h, and at most 2^(h + m) in size. |
| `DyadicWiden` | A number that 2^m makes an integer, at most 2^n in size with m ≤ n, is dyadic at precision n. |
| `NearWeightedSum` | Closeness modulo 2^H with error 2^-H survives a weighted sum with dyadic weights, at precision h, once H covers h + E and h + F + G. |
| `NearCompose` | Closeness modulo powers of two composes: x near y modulo 2^H₁ and y near z modulo 2^H₂ make x near z modulo any smaller 2^h, the errors adding. |
| `DyadicWindowSplit` | An integer near, modulo 2^B and within 2^-A, a sum of dyadic multiples of bounded integers is the part of that sum whose exponents lie in the window [−a, b), plus 2^b times one bounded integer, plus 2^-a times another. |

### Clipping a product of dyadic expansions ([clip_factor_bounds.go](clip_factor_bounds.go), [positive_vanish.go](positive_vanish.go), [clip_product.go](clip_product.go), [clip_product_tail.go](clip_product_tail.go))

| Member | Statement |
|---|---|
| `ClipFactorBounds` | A number at most 2^(C·w) in size, expanded in at most 2^(C·w) terms 2^e(j)·v(j) with integers v(j) at most 2^(C·w) in size, splits into its deep part, the terms with 2·e(j) ≤ −L·w, at most 2^-(2B(C + 2)·w) in size once 8B(C + 2) ≤ L, and the rest, at most 2^(C·w + 1) in size. |
| `IndexedProductsTail` | In a product over a finite set I of finite sums, each split into a low part at most 2^l in size and a rest at most 2^h, the choices of one term from each factor whose set S of low terms a test Ω marks, the choices a sum over the others omits, sum to at most 2^b in size, once card(I)·(h + 1) − card(S)·(h − l) ≤ b for every S ⊆ I that Ω marks. |
| `DyadicPositiveVanish` | A finite sum of integers scaled by powers of two agrees exactly modulo 2 with the part of it whose exponents are at most 0. |
| `ClipProduct` | A product of at most N numbers, each at most 2^(C·w) in size and expanded in at most 2^(C·w) terms 2^e·v with integers v at most 2^(C·w) in size, scaled by 2^d with d ≤ 0, is within 2^-(C·w·N) modulo 2 of the sum, over the choices of one term from each expansion, of the clipped products: those with d ≥ −L·w·N, at most N/B factors at a deep exponent (2e ≤ −L·w) and a total exponent at most 0, once 8B(C + 2) ≤ L. |

### Sums of near terms ([near_sum.go](near_sum.go), [near_fibres.go](near_fibres.go))

| Member | Statement |
|---|---|
| `NearSum` | Closeness modulo 2^h adds up over a finite set: when each p(y) is within 2^-H of q(y) modulo 2^h, over at most 2^G indices, the two sums are within 2^-n of each other modulo 2^h once G + n ≤ H. |
| `NearFibres` | When π carries the indices of Q into O, f vanishes on O off a set G, g vanishes at the indices that π carries off G, and each f(T) with T in G is within 2^-H modulo 2^h of the sum of g over the fibre of T, then, G having at most 2^k indices, the sum of f over O and the sum of g over Q are within 2^-n modulo 2^h once k + n ≤ H. |
