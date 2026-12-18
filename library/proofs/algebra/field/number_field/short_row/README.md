# short_row — short scalar rows of the double-window model: the poles a frequency band allows, the supply of rows on every large band, and the bands that cover a logarithmic circle

The chapter states the third arithmetic hypothesis of the double-window comparison: on every sufficiently large frequency band there is an admissible short scalar row. Its data are a double window 𝒲 = `double_window_of(K, E, b, c, x)` of `double_window`: a base field K, a Galois coefficient field E containing it, a width b, an element c of the group of K and a height x. They fix the near band, the far band, the tree with its M far leaves and the depth drop Δ = `window_depth_drop(𝒲)`.

A band is given by a ratio exp δ and an index n: it holds the frequencies from z = exp(n·δ) to exp((n + 1)·δ). A row on the band belongs to a label σ of the group of E and is a nonzero element χ of E. It may have poles, and what allows a pole is a mark of the tree. At a prime P of E above a rational prime p unramified in E, with Frobenius element φ, a denominator p at a frequency u is paid for by the marks at the frequency u/p and the label φ⁻¹σ, the label that φ carries to σ. So `window_interval_order(𝒲, g, v, w)` counts the marks that cover the whole interval [v, w] at a label g, one if the near band holds the interval and M if the far band does, and `short_row_pole(𝒲, σ, δ, n, P)` is that count for the band divided by p at the label φ⁻¹σ. At a prime above a ramified p the pole is zero.

`short_row(𝒲, σ, η, δ, n, χ)` says that χ is a short row within the tolerance η: its pole at each prime of E is at most the allowed one, so that it is integral wherever no mark resonates with the band, and at every embedding log∣χ∣ is at most z·(η − Δ). The two conditions pull against each other. By the product formula the logarithms of χ at the embeddings add up to at least minus the logarithm of the norm of its denominator, and the allowed denominator has norm exp(e·z·Δ·(1 − (exp δ − 1)/(exp b − 1)) + o(z)), e the degree of E; a row exists only once δ is small against η and the band is large. `short_row_supply(𝒲)` is the hypothesis in that order: for every η, every sufficiently small δ and every band from some index on, every label has a short row.

`ShortRowPoleValue` evaluates the allowed pole at a prime with a given Frobenius element: the two conditions on the restriction of φ⁻¹σ to K and on the size of p. `ShortRowPoleBounds` is what a consumer of a row reads when the width is at most the height, so that the two bands are disjoint: no pole exceeds M, and a pole sits above an unramified prime between z·exp(−(x + b)) and z. `ShortRowBandsCoverCircle` runs the supply along consecutive bands: for a large number P, in the comparison a prime that splits completely in E, the bands from the first one at or above P on all have their rows at every label, and any run of at least log P/δ of them covers the circle of logarithmic frequency modulo log P.

## Definitions

| Member | Statement |
|---|---|
| `WindowIntervalOrderDef` | `window_interval_order`: double_window → permutation(complex) → real → real → num |
| `ShortRowPoleDef` | `short_row_pole`: double_window → permutation(complex) → real → num → set(complex) → num |
| `ShortRowDef` | `short_row`: double_window → permutation(complex) → real → real → num → complex → bool |
| `ShortRowSupplyDef` | `short_row_supply`: double_window → bool |

## Members

| Member | Statement |
|---|---|
| `ShortRowPoleValue` | At a prime P above a prime p unramified in a Galois field E, with Frobenius element φ, the pole a band with lower end z allows a row of the label σ is read off the restriction of φ⁻¹σ to K. It is 1 if that restriction is the identity and p is at most z and above exp(δ − b)·z, plus the number of far leaves if it is c and p·exp(x) lies in that same range. — card |
| `ShortRowPoleBounds` | When the width is at most the height, the pole a band allows at a prime of a Galois field E is at most the number of far leaves. Where it is not zero, the rational prime below is unramified in E, at most the lower end of the band and above that end over exp(x + b). — card |
| `ShortRowBandsCoverCircle` | Under the supply of short rows, for every tolerance and every sufficiently small band ratio exp δ, every sufficiently large number P has a run of consecutive bands, the first being the first band that starts at or above P, each with a short row at every label, and as soon as the run has at least log P/δ bands they cover the circle of logarithmic frequency modulo log P. — card |
