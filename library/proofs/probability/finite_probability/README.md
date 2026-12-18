# finite_probability — weighted sums, product distributions and simultaneous finite choices

Two members on product distributions over a finite set of coordinates. `FiniteProductL2`, proved in `product_l2.go`, is the calculus of a finite product of probability distributions: its total mass is one, it factors the expectation of two observables at distinct coordinates, and over a finite sample with nonnegative weights a complex table satisfies the weighted L² triangle inequality and a second-moment tail bound. The sum of products over all assignments is the product of the coordinate sums (`real_product.IndexedProductsSum`); the expectation, the triangle inequality and the tail bound are its sections. `FiniteHoeffding`, a card in `cards.go`, is the simultaneous choice: one assignment of the coordinates keeps the total loss of every test in a finite family below the Hoeffding bound.

Follow the proof routes for and for prerequisites and sources.

## Members

| Member | Statement |
|---|---|
| `FiniteProductL2` | Finite product probabilities have total mass one and factor expectations for distinct coordinates. Complex tables satisfy the weighted L² triangle inequality and a second-moment tail bound. |
| `FiniteHoeffding` | For finitely many tests with nonpositive mean losses bounded in absolute value by Mᵢ, a single selection keeps every total loss below log(number of tests)/λ + λΣMᵢ² whenever λ > 0 and λMᵢ ≤ 1. — card |
