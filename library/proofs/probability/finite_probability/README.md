# finite_probability — weighted sums, product distributions and simultaneous finite choices

Apply the exponential moment bound and the union bound to the nonempty test set. Equivalently, choose each coordinate below its conditional mean potential, using exp(x) ≤ 1+x+x² for ∣x∣ ≤ 1.

Follow the [proof route for P09](../../../erh_card_graph.md#p09) for prerequisites and sources.

## Members

| Member | Statement |
|---|---|
| `FiniteProductL2` | [P32](../../../erh_card_graph.md#p32) Finite product probabilities have total mass one and factor expectations for distinct coordinates. Complex tables satisfy the weighted L² triangle inequality and a second-moment tail bound. — card |
| `FiniteHoeffding` | [P09](../../../erh_card_graph.md#p09) For finitely many tests with nonpositive mean losses bounded in absolute value by Mᵢ, a single selection keeps every total loss below log(number of tests)/λ + λΣMᵢ² whenever λ > 0 and λMᵢ ≤ 1. — card |
