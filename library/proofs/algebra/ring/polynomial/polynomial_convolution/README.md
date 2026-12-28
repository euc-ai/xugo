# polynomial_convolution — the convolution coefficients of two blocks of indeterminates over the integers, and the bidegree spans they generate

Over the integers take two blocks $X_0, \dots, X_{k-1}$ and $Y_0, \dots, Y_{k-1}$ of indeterminates, the variables below $k$ and from $k$ to $2k - 1$ of one polynomial ring `convRing`. The convolution coefficient of index $m < 2k - 1$ is the sum $\sum_i X_i Y_{m-i}$ over the diagonal `convDiag(m)`, the product of the two blocks read as polynomials in one further variable. The chapter asks which polynomials in the $X_i$ and $Y_j$ the convolution coefficients generate over the integers, with the monomials of a bounded residual bidegree as the remaining factors: every monomial whose two block degrees are at least a common threshold is such a combination, and the coefficients of the combination form one integer table that specializes to every commutative ring.

The members are stated over the integer polynomial ring alone (`ConvolutionPolynomialCoefficients`, `ConvolutionIntegerModule`, `WeakCompositionMonomial`, `ConvolutionMonomialBlocks` put its elements, its scalars and the exponents of its monomials in place), so that one threshold serves every specialization of the variables; the evaluation of the table over another commutative ring is the last member. The family `marked_system` reads the table at the powers of the inputs of a query to recover a scaled column of the query from the outputs of a convolution gate.

**Two blocks of degrees.** Over the integers let $X_i,Y_j$ be the two blocks of indeterminates. Above a common threshold in both total degrees, `ConvolutionUniversalStep` writes the monomial as a sum of convolution coefficients times polynomials. Projection retains or discards each coefficient throughout a finite sum (`ConvolutionBidegreeSum`). Apply it first to the sum over output indices, then to the sum of the terms $X_iY_j$ on each diagonal after distributing the multiplier. Hence the part of the sum in bidegree $(a+1,b+1)$ reads only the part of each multiplier in bidegree $(a,b)$, by `ConvolutionBidegreeShift`. This gives `ConvolutionHomogeneousStep`. Multiplication by a fixed polynomial is linear over the integers, so the preimage of a submodule is a submodule. Expanding a polynomial in the monomial basis then reduces membership to a test on the monomials of that bidegree (`ConvolutionHomogeneousSpan`).

In `ConvolutionIteratedSpan` each step extracts one more convolution factor and lowers both input degrees by one. Stop at bidegree $(a,b)$ after $d$ steps. The case $d=0$ requires no lower bound on $a,b$. The residual monomials form a finite set by `ConvolutionBidegreeFinite`. Applying the formula for the span of a finite family gives the integer table of `ConvolutionMonomialExpansion`, indexed by the degree $d$ output monomials and the residual input monomials. Evaluate the same table over any commutative ring by mapping the indeterminates to the input values (`ConvolutionEvaluationTable`).

## Members

| Member | Statement |
|---|---|
| `ConvolutionMonomialBlocks` | Evaluate a monomial on $2k$ variables as the product of its evaluations on the two blocks of $k$ variables. |
| `ConvolutionPolynomialCoefficients` | Both blocks of variables and the finite sums of products along their diagonals belong to the integer polynomial ring. |
| `ConvolutionIntegerModule` | Integer scalars act on the polynomial ring by multiplication by constant polynomials. |
| `WeakCompositionMonomial` | A weak composition of length $n$ is a monomial exponent supported on the first $n$ positions. |
| `ConvolutionUniversalStep` | A single degree threshold gives a polynomial expansion in the convolution coefficients over the integers, valid for every specialization of the variables. |
| `ConvolutionBidegreeSum` | Taking the part of a fixed bidegree preserves integer polynomials and commutes with finite sums. |
| `ConvolutionBidegreeShift` | Multiplying by one variable from each input raises both degrees by one. Projecting the product to bidegree $(a+1,b+1)$ therefore uses only the part of bidegree $(a,b)$ of the other factor. |
| `ConvolutionHomogeneousStep` | Above a common threshold, a monomial of bidegree $(a+1,b+1)$ expands in the convolution coefficients with multipliers of bidegree $(a,b)$. |
| `ConvolutionHomogeneousSpan` | To put every product $LP$ with $P$ of bidegree $(a,b)$ in an integer submodule, it suffices to test $L$ on each monomial of that bidegree. |
| `ConvolutionIteratedSpan` | For $d=0$ or $a,b$ at least a common threshold, products of $d$ convolution coefficients with monomials of bidegree $(a,b)$ span every monomial of bidegree $(a+d,b+d)$ over the integers. |
| `ConvolutionBidegreeFinite` | The exponents of a prescribed bidegree form a finite set, since the two block sums add to the total degree. |
| `ConvolutionMonomialExpansion` | A single threshold for the two residual degrees gives an integer coefficient table indexed by the output exponent and the residual input monomial. |
| `ConvolutionEvaluationTable` | The same integer coefficient table specializes to products of convolution and input monomials over every commutative ring. |
