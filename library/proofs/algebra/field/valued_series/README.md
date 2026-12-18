# valued_series — series in a field with an integer valuation

Series in a field with an integer valuation, and the exponential and
logarithm series term by term. A series sums to y when its partial sums
come within every ball of y. Partial sums and tails of terms in a ball stay
in the ball, and the partial sums of a convergent series are Cauchy; a
convergent series may be scaled, have its first term moved into its sum,
and be multiplied by another of integral terms, its Cauchy product summing
to the product of the sums, and so raised to a power; a triangular double
series whose entries tend to zero uniformly has the same sum by rows as by
columns. A formal series c with c(0) = 0 has convolution powers whose
coefficients are finite sums of products of its terms; when the order of
each term grows with its degree, the order of every coefficient of the
k-th power is bounded below in the same way, losing a fixed amount for
each degree the power lies above k. This is the estimate that makes a
substituted series converge. In characteristic zero the exponential terms
xⁱ/i! convolve to the terms at a sum, and each exponential and logarithm
term is a rational multiple of a power.

## Definitions

| Member | Statement |
|---|---|
| `AdicSeriesDef` | `adic_series`: field_ops(complex) → (complex → int) → (num → complex) → complex → bool |
| `AdicExponentialDef` | `adic_exponential`: field_ops(complex) → complex → num → complex |
| `AdicLogarithmDef` | `adic_logarithm`: field_ops(complex) → complex → num → complex |

## Members

| Member | Statement |
|---|---|
| `TailSumInBall` | When every term past N lies in a ball of a valued field, so does each partial sum less the one up to N. |
| `PartialSumInBall` | Partial sums of terms in a ball stay in the ball. |
| `SeriesRemainderInBall` | The sum of a series less a partial sum lies in every ball that holds the later terms. |
| `AdicBallProduct` | Under a valuation the product of points of the m-th and n-th balls lies in the (m + n)-th ball. |
| `PartialSumsCauchy` | The partial sums of a convergent series in a valued field are Cauchy. |
| `SingleTermSeries` | The series whose only nonzero term is x, at index j, sums to x. |
| `SeriesScale` | Scaling a convergent series termwise by c scales its sum by c. |
| `SeriesFirstTerm` | t sums to y exactly when t with its first term replaced by 0 sums to y − t(0). |
| `CauchyProductSeries` | Two series of terms of order at least 0 summing to y and z have Cauchy product summing to yz. |
| `CauchyPower` | The k-th convolution power of a series of integral terms with first term 0 sums to the k-th power of its sum. |
| `TriangularSeriesByRows` | A triangular double series with uniformly null entries has the same sum by rows as by columns. |
| `ConvolutionPowerOrder` | Under a valuation, if c(0) = 0 and each term c(i) is zero or has q·v(c(i)) ≥ q·i·n − e·(i − 1), then the coefficient of degree m of the k-th convolution power of c is zero or has q·v ≥ q·m·n − e·(m − k). |
| `ExponentialConvolution` | In characteristic zero the n-th Cauchy coefficient of exp at x and at y is the n-th term of exp at x + y. |
| `ExponentialTermRational` | In characteristic zero xⁱ/i! (0 at i = 0) is the image of 1/i! times xⁱ. |
| `LogarithmTermRational` | In characteristic zero the logarithm's term at 1 + w is the image of (−1)ⁱ⁺¹/i times wⁱ. |
