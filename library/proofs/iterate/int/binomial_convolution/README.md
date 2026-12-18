# binomial_convolution — binomial sums of integer sequences

An alternating binomial sum Σ_{a<M+1} (−1)^a·C(M, a)·X(a) is the M-th forward
difference of an integer sequence X: row M + 1 of Pascal's triangle taken
against X is row M taken against the first differences X(a) − X(a + 1)
(`AlternatingBinomialDifference`), and a row read from its far end is the same
sum up to the sign (−1)^N (`AlternatingBinomialReflect`). The chapter sums
these differences against a column of the triangle. For a sequence vanishing
from some n on, summing its M-th differences against the column C(r + j, j + k)
undoes j + k + 1 of them: what is left is the (M − j − k − 1)-th difference at k
(`ForwardDifferenceColumnSum`), or, with the sequence read backwards, at 1 + k
with the sign (−1)^(j + k + 1) (`BackwardDifferenceColumnSum`). It is the
identity of generating functions (1 − x)^M·(1 − x)^(−m−1) = (1 − x)^(M−m−1),
stated for sequences of finite support so that no series is needed.

Expanding C(r + j, j)·C(r, k) along the columns gives the binomial
convolutions: the M-th differences summed against that product are
C(j + k, j) times the (M − j − k − 1)-th differences at k
(`BinomialConvolutionForward`), and the backward form carries the sign
(`BinomialConvolutionBackward`). At the edge M = j + k nothing is left of the
differences and the convolution reads the sequence itself
(`BinomialConvolutionForwardEdge`, `BinomialConvolutionBackwardEdge`).

The sums are `int_sum`'s, over the numbers below a bound, and the coefficients
are the binomial coefficients of `nat_num/binomial` read in the integers.

| Member | Statement |
|---|---|
| `AlternatingBinomialDifference` | The alternating binomial sum of row M + 1 is that of row M taken of the differences X(a) − X(a + 1) |
| `AlternatingBinomialReflect` | An alternating binomial sum read from the far end of its row is the same sum times (−1)^N |
| `ForwardDifferenceColumnSum` | The M-th forward differences of a sequence vanishing from n on, summed against the column C(r + j, j + k), are its (M − j − k − 1)-th differences at k |
| `BackwardDifferenceColumnSum` | The same with the sequence read backwards: (−1)^(j + k + 1) times the (M − j − k − 1)-th differences at 1 + k |
| `BinomialConvolutionForward` | The M-th differences summed against C(r + j, j)·C(r, k) are C(j + k, j) times the (M − j − k − 1)-th differences at k |
| `BinomialConvolutionBackward` | The backward form: (−1)^(j + k + 1)·C(j + k, j) times the (M − j − k − 1)-th differences at 1 + k |
| `BinomialConvolutionForwardEdge` | At M = j + k, the forward convolution of the differences T(t) − T(t + 1) of a T vanishing from n on is C(j + k, j)·T(k) |
| `BinomialConvolutionBackwardEdge` | At the same edge, the backward convolution is (−1)^(j + k + 1)·C(j + k, j)·H(1 + k) |
