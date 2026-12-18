// Alternating binomial sums Σ_a (−1)^a·C(M, a)·X(a) are the M-th forward
// differences of X, and summing a sequence's differences against a column of
// Pascal's triangle undoes them one column at a time: the identities behind
// the generating function (1 − x)^M·(1 − x)^(−m−1) = (1 − x)^(M−m−1), stated
// for sequences that vanish from some point on.

package binomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// AlternatingBinomialDifference — the alternating binomial sum of row M + 1
// is the alternating binomial sum of row M taken of the differences
// X(a) − X(a + 1): the (M + 1)-th difference is the M-th difference of the
// first. Row M summed by parts against the differences of X leaves its first
// term and, by Pascal's rule, the signed entries of row M + 1 one place
// along; the entry C(M, M + 1) at the far end is 0.
var AlternatingBinomialDifference = alternatingBinomialDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AlternatingBinomialDifference",
	Key:  "prop_728c4803f4a8872f",
	Build: family.Theorem(
		"∀M:num. ∀X:(num → int). "+
			"    Σ_{a<M + 2} (-1) ^ a * binomial(M + 1, a) * X(a) = "+
			"    Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (X(a) - X(a + 1))",
		func(a *Argument, M *Expr[Nat], X *Arrow[Nat, Int]) {
			next := a.TermAs[Nat]("M + 1")
			row := a.TermAs[Set[Nat]]("{a:num | a < M + 1}")
			split := a.Have(
				"the sum against the differences is a difference of two sums",
				"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (X(a) - X(a + 1)) = "+
					"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * X(a) - Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * X(a + 1)",
				ByArith(
					int_sum.Sub.At(
						row,
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(M, a) * X(a)"),
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(M, a) * X(a + 1)")),
					num_segment.FiniteBelowStrict.At(next)))
			pascal := a.Have(
				"by Pascal's rule, neighbouring signed entries of row M differ by the signed entry of row M + 1",
				"∀a:num. "+
					"    ((-1) ^ (a + 1) * binomial(M, a + 1) - (-1) ^ a * binomial(M, a)) * X(a + 1) = "+
					"    (-1) ^ (a + 1) * binomial(M + 1, a + 1) * X(a + 1)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("a")
					rule := b.Have(
						"Pascal's rule at column a + 1",
						"binomial(M + 1, a + 1) = binomial(M, a) + binomial(M, a + 1)",
						By(binomial.Clauses, nat_arith.Add1))
					sign := b.Have(
						"one more factor −1 turns the sign",
						"(-int_of_num(1)) ^ (a + 1) = -(-1) ^ a",
						ByArith(int_pow.PowClauses.At(b.TermAs[Int]("-1")), nat_arith.Add1))
					b.Do(rule.Rw())
					b.Show(
						"both sides are −(−1)^a·(C(M, a) + C(M, a + 1))·X(a + 1)",
						ByArith(sign))
				}))
			ends := a.Have(
				"rows M and M + 1 start at 1, and row M stops before column M + 1",
				"binomial(M, 0) = 1 ∧ binomial(M + 1, 0) = 1 ∧ binomial(M, M + 1) = 0",
				ByArith(binomial.Clauses, binomial.EqZero.At(M, next)))
			a.Show(
				"summed by parts, row M gives the first term of row M + 1 and the rest of it one place along",
				ByArith(
					pascal,
					split,
					int_sum.SummationByParts.At(next, a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(M, a)"), X),
					int_sum.SumBelowPeelFirst.At(
						next,
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(M + 1, a) * X(a)")),
					int_sum.Congruence.At(
						row,
						a.TermAs[Fun[Nat, Int]](
							"λa:num. ((-1) ^ (a + 1) * binomial(M, a + 1) - (-1) ^ a * binomial(M, a)) * X(a + 1)"),
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ (a + 1) * binomial(M + 1, a + 1) * X(a + 1)")),
					ends,
					int_pow.PowClauses.At(a.TermAs[Int]("-1"))))
		}),
})}

// AlternatingBinomialReflect — an alternating binomial sum read from the
// far end of its row is the same sum up to the sign (−1)^N: the entry
// C(N, N − a) is C(N, a), and (−1)^(N − a) is (−1)^N·(−1)^a because
// (−1)^a squared is 1.
var AlternatingBinomialReflect = alternatingBinomialReflectThm{family.Add(registry.ProofEntry{
	Name: "AlternatingBinomialReflect",
	Key:  "prop_61d7191381767a1a",
	Build: family.Theorem(
		"∀N:num. ∀X:(num → int). "+
			"    Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * X(a) = "+
			"    (-1) ^ N * Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * X(N - a)",
		func(a *Argument, N *Expr[Nat], X *Arrow[Nat, Int]) {
			row := a.TermAs[Set[Nat]]("{a:num | a < N + 1}")
			minusOne := a.TermAs[Int]("-1")
			mirrored := a.Have(
				"the term at N − a is (−1)^N times the term at a, X read at N − a",
				Statement{
					Binders:    "∀a:num.",
					Hypotheses: []string{"a < N + 1"},
					Conclusion: "(-1) ^ (N - a) * binomial(N, N - a) * X(N - a) = " +
						"(-1) ^ N * ((-1) ^ a * binomial(N, a) * X(N - a))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("a")
					inRow := b.Assume()
					rest := b.TermAs[Nat]("N - a")
					exponents := b.Have(
						"N − a and a make up N",
						"N - a + a = N",
						ByArith(inRow))
					whole := b.Have(
						"so (−1)^N splits as (−1)^(N − a)·(−1)^a",
						"(-int_of_num(1)) ^ N = (-1) ^ (N - a) * (-1) ^ a",
						By(exponents, int_pow.PowAdd.At(minusOne, rest, i)))
					square := b.Have(
						"(−1)^a squared is 1",
						"(-int_of_num(1)) ^ a * (-1) ^ a = int_of_num(1)",
						ByArith(int_pow.NegOnePowValues.At(i)))
					sign := b.Have(
						"hence (−1)^(N − a) is (−1)^N·(−1)^a",
						"(-int_of_num(1)) ^ (N - a) = (-1) ^ N * (-1) ^ a",
						ByArith(
							Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ (N - a)"), square),
							Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ a"), whole)))
					symmetric := b.Have(
						"the row is symmetric",
						"binomial(N, a) = binomial(N, N - a)",
						ByArith(inRow, binomial.Symmetry.At(N, i)))
					b.Do(symmetric.RwRev())
					b.Show(
						"the signs agree",
						ByArith(Scaled(b.TermAs[Int]("binomial(N, a) * X(N - a)"), sign)))
				}))
			a.Show(
				"read the sum from the top down and take (−1)^N out of it",
				By(
					mirrored,
					int_sum.SumBelowReflect.At(N, a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(N, a) * X(a)")),
					int_sum.Congruence.At(
						row,
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ (N - a) * binomial(N, N - a) * X(N - a)"),
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ N * ((-1) ^ a * binomial(N, a) * X(N - a))")),
					int_sum.ScalarLeft.At(
						a.TermAs[Int]("(-int_of_num(1)) ^ N"),
						row,
						a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(N, a) * X(N - a)")),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("N + 1"))))
		}),
})}

// ForwardDifferenceColumnSum — for a sequence F vanishing from n on and
// j + k < M, the M-th differences of F summed against the column
// C(r + j, j + k) of Pascal's triangle are the (M − j − k − 1)-th differences
// of F at k; the sum over a inside is the M-th difference of F at r.
//
// By induction on M, for every column and every F at once. The
// (M + 1)-th difference is the M-th difference of the first
// (AlternatingBinomialDifference), and the first difference summed against
// the column by parts is a sum against a lower column: when k > 0 the column
// C(r + j, j + k − 1), with F moved one place; when k = 0 < j the column
// C(r + j − 1, j − 1), one term longer; and the column of ones sums the
// differences of F back to F itself.
var ForwardDifferenceColumnSum = forwardDifferenceColumnSumThm{family.Add(registry.ProofEntry{
	Name: "ForwardDifferenceColumnSum",
	Key:  "prop_b3c0a4762f08b70f",
	Build: family.Sections(Statement{
		Binders: "∀M j k n:num. ∀F:(num → int).",
		Hypotheses: []string{
			"j + k < M",
			"∀t:num. n ≤ t ⇒ F(t) = 0",
		},
		Conclusion: "Σ_{a<M + 1} (-1) ^ a * " +
			"binomial(M, a) * " +
			"(Σ_{r<n} binomial(r + j, j + k) * F(a + r)) = " +
			"Σ_{a<M - j - k} (-1) ^ a * binomial(M - j - k - 1, a) * F(a + k)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The first difference against the column C(r + j, j + k + 1) is the
		// sum against C(r + j, j + k) of F moved one place.
		lowerColumn := ctx.Lemma(Statement{
			Binders:    "∀j k n i:num. ∀F:(num → int).",
			Hypotheses: []string{"F(i + n) = 0"},
			Conclusion: "Σ_{r<n} binomial(r + j, j + k + 1) * F(i + r) - " +
				"(Σ_{r<n} binomial(r + j, j + k + 1) * F(i + 1 + r)) = " +
				"Σ_{r<n} binomial(r + j, j + k) * F(i + r + 1)",
		}, func(a *Argument, j, k, n, i *Expr[Nat], F *Arrow[Nat, Int], vanishes Fact) {
			rises := a.Have(
				"by Pascal's rule the column rises by the column to its left",
				"∀r:num. "+
					"    (&binomial(r + 1 + j, j + k + 1) - &binomial(r + j, j + k + 1)) * F(i + (r + 1)) = "+
					"    binomial(r + j, j + k) * F(i + r + 1)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					rule := b.Have(
						"Pascal's rule",
						"binomial(r + 1 + j, j + k + 1) = binomial(r + j, j + k) + binomial(r + j, j + k + 1)",
						ByArith(binomial.Clauses, nat_arith.Add1))
					b.Do(rule.Rw())
					b.Show(
						"what is left is arithmetic",
						ByArith())
				}))
			empty := a.Have(
				"the column starts at C(j, j + k + 1) = 0",
				"binomial(j, j + k + 1) = 0",
				ByArith(binomial.EqZero.At(j, a.TermAs[Nat]("j + k + 1"))))
			risen := a.Have(
				"so the rises of the column sum against F to the lower column sum",
				"Σ_{r<n} (&binomial(r + 1 + j, j + k + 1) - &binomial(r + j, j + k + 1)) * F(i + (r + 1)) = "+
					"Σ_{r<n} binomial(r + j, j + k) * F(i + r + 1)",
				By(rises, int_sum.Congruence))
			a.Show(
				"summed by parts: the boundary term at 0 is 0, and F has vanished at i + n",
				ByArith(
					vanishes,
					risen,
					empty,
					int_sum.SummationByParts.At(
						n,
						a.TermAs[Fun[Nat, Int]]("λr:num. binomial(r + j, j + k + 1)"),
						a.TermAs[Fun[Nat, Int]]("λr:num. F(i + r)"))))
		})
		// The first difference against the column C(r + j + 1, j + 1) is the
		// sum against C(r + j, j), one term longer.
		shorterColumn := ctx.Lemma(Statement{
			Binders:    "∀j n i:num. ∀F:(num → int).",
			Hypotheses: []string{"F(i + n) = 0"},
			Conclusion: "Σ_{r<n} binomial(r + j + 1, j + 1) * F(i + r) - " +
				"(Σ_{r<n} binomial(r + j + 1, j + 1) * F(i + 1 + r)) = " +
				"Σ_{r<n + 1} binomial(r + j, j) * F(i + r)",
		}, func(a *Argument, j, n, i *Expr[Nat], F *Arrow[Nat, Int], vanishes Fact) {
			rises := a.Have(
				"by Pascal's rule the column rises by the column to its left, one place up",
				"∀r:num. "+
					"    (&binomial(r + 1 + j + 1, j + 1) - &binomial(r + j + 1, j + 1)) * F(i + (r + 1)) = "+
					"    binomial(r + 1 + j, j) * F(i + (r + 1))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					rule := b.Have(
						"Pascal's rule",
						"binomial(r + 1 + j + 1, j + 1) = binomial(r + 1 + j, j) + binomial(r + j + 1, j + 1)",
						ByArith(binomial.Clauses, nat_arith.Add1))
					b.Do(rule.Rw())
					b.Show(
						"what is left is arithmetic",
						ByArith())
				}))
			risen := a.Have(
				"so the rises of the column sum against F to the lower column sum",
				"Σ_{r<n} (&binomial(r + 1 + j + 1, j + 1) - &binomial(r + j + 1, j + 1)) * F(i + (r + 1)) = "+
					"Σ_{r<n} binomial(r + 1 + j, j) * F(i + (r + 1))",
				By(rises, int_sum.Congruence))
			a.Show(
				"summed by parts: the boundary term C(j + 1, j + 1)·F(i) = C(j, j)·F(i) "+
					"is the first term of the longer sum, and F has vanished at i + n",
				ByArith(
					vanishes,
					risen,
					int_sum.SummationByParts.At(
						n,
						a.TermAs[Fun[Nat, Int]]("λr:num. binomial(r + j + 1, j + 1)"),
						a.TermAs[Fun[Nat, Int]]("λr:num. F(i + r)")),
					int_sum.SumBelowPeelFirst.At(n, a.TermAs[Fun[Nat, Int]]("λr:num. binomial(r + j, j) * F(i + r)")),
					binomial.Diagonal.At(j),
					binomial.Diagonal.At(a.TermAs[Nat]("j + 1"))))
		})
		// Against the column of ones the first differences of F telescope to
		// F(i).
		onesColumn := ctx.Lemma(Statement{
			Binders:    "∀n i:num. ∀F:(num → int).",
			Hypotheses: []string{"F(i + n) = 0"},
			Conclusion: "Σ_{r<n} binomial(r, 0) * F(i + r) - (Σ_{r<n} binomial(r, 0) * F(i + 1 + r)) = F(i)",
		}, func(a *Argument, n, i *Expr[Nat], F *Arrow[Nat, Int], vanishes Fact) {
			ones := a.Have(
				"column 0 holds 1 in every row",
				"∀r:num. binomial(r, 0) = 1",
				By(binomial.Clauses))
			flat := a.Have(
				"each difference of the column of ones is 0",
				"∀r:num. (&binomial(r + 1, 0) - &binomial(r, 0)) * F(i + (r + 1)) = 0",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					b.Show(
						"1 − 1 = 0",
						ByArith(ones.At(r), ones.At(b.TermAs[Nat]("r + 1"))))
				}))
			level := a.Have(
				"so their sum is 0",
				"Σ_{r<n} (&binomial(r + 1, 0) - &binomial(r, 0)) * F(i + (r + 1)) = 0",
				By(flat, int_sum.Vanish))
			a.Show(
				"summed by parts, only the boundary term C(0, 0)·F(i) is left",
				ByArith(
					vanishes,
					level,
					int_sum.SummationByParts.At(
						n,
						a.TermAs[Fun[Nat, Int]]("λr:num. binomial(r, 0)"),
						a.TermAs[Fun[Nat, Int]]("λr:num. F(i + r)")),
					ones.At(a.TermAs[Nat]("0")),
					ones.At(n)))
		})
		return ctx.Theorem(headline, func(a *Argument, M *Expr[Nat]) {
			a.Induct(M)
			a.Base(
				"M = 0: no column has j + k < 0",
				ByArith())
			a.Step(
				"M → M + 1: the (M + 1)-th differences are the M-th differences of the first ones",
				func(b *Argument, ih Fact) {
					j := b.FixAs[Nat]()
					b.FixAs[Nat]()
					n := b.FixAs[Nat]()
					F := b.FixAs[Fun[Nat, Int]]()
					parts := b.Conjuncts(
						b.Assume(),
						"the column fits below row M + 1",
						"F vanishes from n on")
					fits, vanishes := parts[0], parts[1]
					first := b.Have(
						"the (M + 1)-th difference is the M-th difference of the first",
						"Σ_{a<M + 2} (-1) ^ a * binomial(M + 1, a) * (Σ_{r<n} binomial(r + j, j + k) * F(a + r)) = "+
							"Σ_{a<M + 1} (-1) ^ a * "+
							"binomial(M, a) * "+
							"(Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r))",
						By(AlternatingBinomialDifference.At(M,
							b.TermAs[Fun[Nat, Int]]("λa:num. Σ_{r<n} binomial(r + j, j + k) * F(a + r)"))))
					b.Cases(b.Term("k = 0"))
					b.Otherwise(
						"k > 0: the column drops to C(r + j, j + k − 1) and F moves one place",
						func(c *Argument, positive Fact) {
							q, below := c.Obtain(
								"k is one more than some q",
								"∃q:num. k = q + 1",
								Witness(c.TermAs[Nat]("k - 1")),
								ByArith(positive))
							drop := c.Have(
								"at every a, the first difference against the column is "+
									"the sum against the lower column of F moved one place",
								"∀a:num. "+
									"    Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r) = "+
									"    Σ_{r<n} binomial(r + j, j + q) * F(a + r + 1)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("a")
									d.Show(
										"the lower column, F having vanished at a + n",
										ByArith(vanishes.At(d.TermAs[Nat]("a + n")), below, At(lowerColumn, j, q, n, i, F)))
								}))
							outer := c.Have(
								"so the M-th differences agree term by term",
								"Σ_{a<M + 1} (-1) ^ a * "+
									"binomial(M, a) * "+
									"(Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r)) = "+
									"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + j, j + q) * F(a + r + 1))",
								By(drop, int_sum.Congruence))
							moved := c.Have(
								"F moved one place still vanishes from n on",
								"∀t:num. n ≤ t ⇒ F(t + 1) = 0",
								ByArith(vanishes))
							c.Show(
								"the induction hypothesis at the column C(r + j, j + q) and F moved one place",
								ByArith(
									ih.At(j, q, n, c.TermAs[Fun[Nat, Int]]("λt:num. F(t + 1)")),
									moved,
									fits,
									outer,
									first,
									below))
						})
					b.When(
						"k = 0",
						func(c *Argument, flat Fact) {
							c.Cases(c.Term("j = 0"))
							c.When(
								"j = 0: the column of ones gives back F itself",
								func(d *Argument, ones Fact) {
									telescope := d.Have(
										"at every a, the first difference against the column of ones is F(a)",
										"∀a:num. "+
											"    Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r) = "+
											"    F(a)",
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("a")
											e.Show(
												"the column of ones, F having vanished at a + n",
												ByArith(vanishes.At(e.TermAs[Nat]("a + n")), ones, flat, At(onesColumn, n, i, F)))
										}))
									outer := d.Have(
										"so the M-th differences are those of F",
										"Σ_{a<M + 1} (-1) ^ a * "+
											"binomial(M, a) * "+
											"(Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r)) = "+
											"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * F(a)",
										By(telescope, int_sum.Congruence))
									d.Show(
										"which is the right side at j = k = 0",
										ByArith(outer, first, ones, flat))
								})
							c.Otherwise(
								"j > 0: the column drops to C(r + j − 1, j − 1), one term longer",
								func(d *Argument, positive Fact) {
									p, below := d.Obtain(
										"j is one more than some p",
										"∃p:num. j = p + 1",
										Witness(d.TermAs[Nat]("j - 1")),
										ByArith(positive))
									drop := d.Have(
										"at every a, the first difference against the column "+
											"is the sum against the lower column, one term longer",
										"∀a:num. "+
											"    Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r) = "+
											"    Σ_{r<n + 1} binomial(r + p, p + 0) * F(a + r)",
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("a")
											e.Show(
												"the shorter column, F having vanished at a + n",
												ByArith(vanishes.At(e.TermAs[Nat]("a + n")), below, flat, At(shorterColumn, p, n, i, F)))
										}))
									outer := d.Have(
										"so the M-th differences agree term by term",
										"Σ_{a<M + 1} (-1) ^ a * "+
											"binomial(M, a) * "+
											"(Σ_{r<n} binomial(r + j, j + k) * F(a + r) - Σ_{r<n} binomial(r + j, j + k) * F(a + 1 + r)) = "+
											"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (Σ_{r<n + 1} binomial(r + p, p + 0) * F(a + r))",
										By(drop, int_sum.Congruence))
									longer := d.Have(
										"F vanishes from n + 1 on",
										"∀t:num. n + 1 ≤ t ⇒ F(t) = 0",
										ByArith(vanishes))
									d.Show(
										"the induction hypothesis at the column C(r + p, p), one term longer",
										ByArith(
											ih.At(p, d.TermAs[Nat]("0"), d.TermAs[Nat]("n + 1"), F),
											longer,
											fits,
											outer,
											first,
											below,
											flat))
								})
						})
				})
		})
	}),
})}

// BackwardDifferenceColumnSum — the same sum with G read backwards: for G
// vanishing at t wherever t + n ≤ M, and j + k < M, the M-th differences of
// G at a − r summed against the column C(r + k, j + k) are (−1)^(j + k + 1)
// times the (M − j − k − 1)-th differences of G at 1 + k.
//
// Reflection reduces it to ForwardDifferenceColumnSum. Read row M from its
// far end (AlternatingBinomialReflect): the term at a becomes the term at
// M − a, where G(M − a − r) is the sequence t ↦ G(M − t) at a + r, which
// vanishes from n on. The forward sum of that sequence against the column
// C(r + k, k + j) is a row of N = M − j − k − 1 read at a + j; read that row
// from its far end too, and G(M − (N − a + j)) is G(a + 1 + k). The two
// reflections cost (−1)^M·(−1)^N, which is (−1)^(j + k + 1) because
// M = N + (j + k + 1).
var BackwardDifferenceColumnSum = backwardDifferenceColumnSumThm{family.Add(registry.ProofEntry{
	Name: "BackwardDifferenceColumnSum",
	Key:  "prop_6a868b60adf83dd5",
	Build: family.Theorem(Statement{
		Binders: "∀M j k n:num. ∀G:(int → int).",
		Hypotheses: []string{
			"j + k < M",
			"∀t:int. t + n ≤ M ⇒ G(t) = 0",
		},
		Conclusion: "Σ_{a<M + 1} (-1) ^ a * " +
			"binomial(M, a) * " +
			"(Σ_{r<n} binomial(r + k, j + k) * G(&a - r)) = " +
			"(-1) ^ (j + k + 1) * Σ_{a<M - j - k} (-1) ^ a * binomial(M - j - k - 1, a) * G(&a + 1 + k)",
	}, func(a *Argument, M, j, k, n *Expr[Nat], G *Arrow[Int, Int], fits, vanishes Fact) {
		N, rowN := a.LetAs[Nat]("N", "M - j - k - 1")
		minusOne := a.TermAs[Int]("-1")
		backwards := a.Have(
			"G read backwards from M vanishes from n on",
			"∀t:num. n ≤ t ⇒ G(&M - &t) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("t")
				far := b.Assume()
				b.Show(
					"M − t + n ≤ M",
					ByArith(far, vanishes.At(b.TermAs[Int]("&M - &t"))))
			}))
		mirrored := a.Have(
			"at a, the column sum of G at M − a − r is the column sum of G read backwards, at a + r",
			Statement{
				Binders:    "∀a:num.",
				Hypotheses: []string{"a < M + 1"},
				Conclusion: "(-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, j + k) * G(&(M - a) - &r)) = " +
					"(-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, k + j) * G(&M - &(a + r)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("a")
				inRow := b.Assume()
				termwise := b.Have(
					"term by term, as a ≤ M",
					"∀r:num. binomial(r + k, j + k) * G(&(M - a) - &r) = binomial(r + k, k + j) * G(&M - &(a + r))",
					Derive(func(c *Argument) {
						r := c.FixAs[Nat]("r")
						c.Show(
							"&(M − a) − &r = &M − &(a + r)",
							ByArith(inRow, int_embed.OfNumSub.At(i, M), int_embed.OfNumAdd.At(i, r)))
					}))
				b.Show(
					"so the column sums agree, and with them the terms",
					By(termwise, int_sum.Congruence))
			}))
		forward := a.Have(
			"the forward column sum of G read backwards",
			"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, k + j) * G(&M - &(a + r))) = "+
				"Σ_{a<M - k - j} (-1) ^ a * binomial(M - k - j - 1, a) * G(&M - &(a + j))",
			ByArith(
				fits,
				backwards,
				ForwardDifferenceColumnSum.At(M, k, j, n, a.TermAs[Fun[Nat, Int]]("λt:num. G(&M - &t)"))))
		top := a.Have(
			"that row is row N",
			"M - k - j - 1 = N",
			ByArith(fits, rowN))
		length := a.Have(
			"with N + 1 terms",
			"M - k - j = N + 1",
			ByArith(fits, rowN))
		forwardN := a.Simplified(a.Simplified(forward, Fwd(top)), Fwd(length))
		mirroredN := a.Have(
			"at a, G read backwards at N − a + j is G at a + 1 + k",
			Statement{
				Binders:    "∀a:num.",
				Hypotheses: []string{"a < N + 1"},
				Conclusion: "(-1) ^ a * binomial(N, a) * G(&M - &(N - a + j)) = " +
					"(-1) ^ a * binomial(N, a) * G(&a + &1 + &k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				inRow := b.Assume()
				split := b.Have(
					"M splits at N − a + j",
					"N - a + j + (a + 1 + k) = M",
					ByArith(inRow, fits, rowN))
				b.Show(
					"&M − &(N − a + j) = &(a + 1 + k)",
					ByArith(split, int_embed.OfNumAdd.At(b.TermAs[Nat]("N - a + j"), b.TermAs[Nat]("a + 1 + k"))))
			}))
		exponents := a.Have(
			"M is N + (j + k + 1)",
			"N + (j + k + 1) = M",
			ByArith(fits, rowN))
		whole := a.Have(
			"so (−1)^M splits as (−1)^N·(−1)^(j + k + 1)",
			"(-int_of_num(1)) ^ M = (-1) ^ N * (-1) ^ (j + k + 1)",
			By(exponents, int_pow.PowAdd.At(minusOne, N, a.TermAs[Nat]("j + k + 1"))))
		square := a.Have(
			"(−1)^N squared is 1",
			"(-int_of_num(1)) ^ N * (-1) ^ N = int_of_num(1)",
			ByArith(int_pow.NegOnePowValues.At(N)))
		sign := a.Have(
			"the two reflections cost (−1)^(j + k + 1)",
			"(-int_of_num(1)) ^ M * (-1) ^ N = (-1) ^ (j + k + 1)",
			ByArith(
				Scaled(a.TermAs[Int]("(-int_of_num(1)) ^ (j + k + 1)"), square),
				Scaled(a.TermAs[Int]("(-int_of_num(1)) ^ N"), whole)))
		backwardsRow := a.Have(
			"so row M of the column sums at M − a is row M of the column sums of G read backwards",
			"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, j + k) * G(&(M - a) - &r)) = "+
				"Σ_{a<M + 1} (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, k + j) * G(&M - &(a + r)))",
			By(mirrored, int_sum.Congruence))
		forwardRow := a.Have(
			"and row N of G read backwards at N − a + j is row N of G at a + 1 + k",
			"Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&M - &(N - a + j)) = "+
				"Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&a + &1 + &k)",
			By(mirroredN, int_sum.Congruence))
		long := a.Have(
			"the sum on the right runs over N + 1 terms",
			"M - j - k = N + 1",
			ByArith(fits, rowN))
		a.Do(Simp(Fwd(long)))
		a.Do(CalcEq(
			Leg(
				a.TermAs[Int]("(-1) ^ M * "+
					"Σ_{a<M + 1} (-1) ^ a * "+
					"binomial(M, a) * "+
					"(Σ_{r<n} binomial(r + k, j + k) * G(&(M - a) - &r))"),
				"read row M from its far end",
				By(At(AlternatingBinomialReflect,
					M,
					a.TermAs[Fun[Nat, Int]]("λa:num. Σ_{r<n} binomial(r + k, j + k) * G(&a - &r)")))),
			Leg(
				a.TermAs[Int]("(-1) ^ M * "+
					"Σ_{a<M + 1} (-1) ^ a * "+
					"binomial(M, a) * "+
					"(Σ_{r<n} binomial(r + k, k + j) * G(&M - &(a + r)))"),
				"term by term, the column sums of G read backwards",
				By(backwardsRow)),
			Leg(
				a.TermAs[Int]("(-1) ^ M * Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&M - &(a + j))"),
				"the forward column sum, a row of N",
				By(forwardN)),
			Leg(
				a.TermAs[Int](
					"(-1) ^ M * ((-1) ^ N * Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&M - &(N - a + j)))"),
				"read row N from its far end",
				By(AlternatingBinomialReflect.At(N, a.TermAs[Fun[Nat, Int]]("λa:num. G(&M - &(a + j))")))),
			Leg(
				a.TermAs[Int]("(-1) ^ M * ((-1) ^ N * Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&a + &1 + &k))"),
				"term by term, G at a + 1 + k",
				By(forwardRow)),
			FinalLeg(
				"and the signs combine",
				ByArith(Scaled(a.TermAs[Int]("Σ_{a<N + 1} (-1) ^ a * binomial(N, a) * G(&a + &1 + &k)"), sign))),
		))
	}),
})}

// BinomialConvolutionForward — for F vanishing from n on and j + k < M,
// the M-th differences of F summed against C(r + j, j)·C(r, k) are
// C(j + k, j) times the (M − j − k − 1)-th differences of F at k: the
// coefficient identity (1 − x)^M·Σ_r C(r + j, j)·C(r, k)·x^r =
// C(j + k, j)·x^k·(1 − x)^(M − j − k − 1). The product of the two columns
// is C(j + k, j) times the single column C(r + j, j + k) (the trinomial
// revision), so this is ForwardDifferenceColumnSum scaled by C(j + k, j).
var BinomialConvolutionForward = binomialConvolutionForwardThm{family.Add(registry.ProofEntry{
	Name: "BinomialConvolutionForward",
	Key:  "prop_37f2970c29a8d73a",
	Build: family.Theorem(Statement{
		Binders: "∀M j k n:num. ∀F:(num → int).",
		Hypotheses: []string{
			"j + k < M",
			"∀t:num. n ≤ t ⇒ F(t) = 0",
		},
		Conclusion: "Σ_{a<M + 1} (Σ_{r<n} (-1) ^ a * binomial(M, a) * binomial(r + j, j) * binomial(r, k) * F(a + r)) = " +
			"binomial(j + k, j) * Σ_{a<M - j - k} (-1) ^ a * binomial(M - j - k - 1, a) * F(a + k)",
	}, func(a *Argument, M, j, k, n *Expr[Nat], F *Arrow[Nat, Int], fits, vanishes Fact) {
		factored := a.Have(
			"each term carries C(j + k, j) times the column C(r + j, j + k)",
			"∀a r:num. "+
				"    (-1) ^ a * binomial(M, a) * binomial(r + j, j) * binomial(r, k) * F(a + r) = "+
				"    binomial(j + k, j) * (-1) ^ a * binomial(M, a) * (binomial(r + j, j + k) * F(a + r))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				r := b.FixAs[Nat]("r")
				revised := b.Have(
					"the trinomial revision",
					"int_of_num(binomial(r + j, j)) * int_of_num(binomial(r, k)) = "+
						"int_of_num(binomial(j + k, j)) * int_of_num(binomial(r + j, j + k))",
					ByArith(binomial.TrinomialRevision.At(r, j, k)))
				b.Show(
					"times the other factors",
					ByArith(Scaled(b.TermAs[Int]("(-1) ^ a * binomial(M, a) * F(a + r)"), revised)))
			}))
		inner := a.Have(
			"so each inner sum is C(j + k, j)·(−1)^a·C(M, a) times the column sum",
			"∀a:num. "+
				"    Σ_{r<n} (-1) ^ a * binomial(M, a) * binomial(r + j, j) * binomial(r, k) * F(a + r) = "+
				"    binomial(j + k, j) * "+
				"    ((-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + j, j + k) * F(a + r)))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("a")
				column := b.TermAs[Set[Nat]]("{r:num | r < n}")
				b.Show(
					"the constant comes out of the sum over r",
					ByArith(
						factored.At(i),
						int_sum.Congruence.At(
							column,
							b.TermAs[Fun[Nat, Int]](
								"λr:num. (-1) ^ a * binomial(M, a) * binomial(r + j, j) * binomial(r, k) * F(a + r)"),
							b.TermAs[Fun[Nat, Int]](
								"λr:num. binomial(j + k, j) * (-1) ^ a * binomial(M, a) * (binomial(r + j, j + k) * F(a + r))")),
						int_sum.ScalarLeft.At(
							b.TermAs[Int]("binomial(j + k, j) * (-1) ^ a * binomial(M, a)"),
							column,
							b.TermAs[Fun[Nat, Int]]("λr:num. binomial(r + j, j + k) * F(a + r)")),
						num_segment.FiniteBelowStrict.At(n)))
			}))
		a.Do(CalcEq(
			Leg(
				a.TermAs[Int]("Σ_{a<M + 1} binomial(j + k, j) * "+
					"((-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + j, j + k) * F(a + r)))"),
				"term by term",
				By(inner, int_sum.Congruence)),
			Leg(
				a.TermAs[Int]("binomial(j + k, j) * "+
					"Σ_{a<M + 1} (-1) ^ a * "+
					"binomial(M, a) * "+
					"(Σ_{r<n} binomial(r + j, j + k) * F(a + r))"),
				"the constant comes out of the sum over a",
				By(
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("M + 1")),
					int_sum.ScalarLeft.At(
						a.TermAs[Int]("int_of_num(binomial(j + k, j))"),
						a.TermAs[Set[Nat]]("{a:num | a < M + 1}"),
						a.TermAs[Fun[Nat, Int]]("λa:num. "+
							"    (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + j, j + k) * F(a + r))")))),
			FinalLeg(
				"and the column sum is ForwardDifferenceColumnSum",
				By(fits, vanishes, ForwardDifferenceColumnSum.At(M, j, k, n, F))),
		))
	}),
})}

// BinomialConvolutionBackward — the same with G read backwards: for G
// vanishing at t wherever t + n ≤ M, and j + k < M, the M-th differences of
// G at a − r summed against C(r, j)·C(r + k, k) are (−1)^(j + k + 1)·C(j + k, j)
// times the (M − j − k − 1)-th differences of G at 1 + k. The product of the
// two columns is C(j + k, j) times the column C(r + k, j + k), so this is
// BackwardDifferenceColumnSum scaled by C(j + k, j).
var BinomialConvolutionBackward = binomialConvolutionBackwardThm{family.Add(registry.ProofEntry{
	Name: "BinomialConvolutionBackward",
	Key:  "prop_e2c4fb9113edead7",
	Build: family.Theorem(Statement{
		Binders: "∀M j k n:num. ∀G:(int → int).",
		Hypotheses: []string{
			"j + k < M",
			"∀t:int. t + n ≤ M ⇒ G(t) = 0",
		},
		Conclusion: "Σ_{a<M + 1} (Σ_{r<n} (-1) ^ a * binomial(M, a) * binomial(r, j) * binomial(r + k, k) * G(&a - r)) = " +
			"(-1) ^ (j + k + 1) * " +
			"binomial(j + k, j) * " +
			"Σ_{a<M - j - k} (-1) ^ a * " +
			"binomial(M - j - k - 1, a) * " +
			"G(&a + 1 + k)",
	}, func(a *Argument, M, j, k, n *Expr[Nat], G *Arrow[Int, Int], fits, vanishes Fact) {
		symmetric := a.Have(
			"row j + k is symmetric",
			"binomial(j + k, j) = binomial(j + k, k)",
			ByArith(binomial.Symmetry.At(a.TermAs[Nat]("j + k"), j)))
		factored := a.Have(
			"each term carries C(j + k, j) times the column C(r + k, j + k)",
			"∀a r:num. "+
				"    (-1) ^ a * binomial(M, a) * binomial(r, j) * binomial(r + k, k) * G(&a - &r) = "+
				"    binomial(j + k, j) * (-1) ^ a * binomial(M, a) * (binomial(r + k, j + k) * G(&a - &r))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				r := b.FixAs[Nat]("r")
				revised := b.Have(
					"the trinomial revision, with C(k + j, k) = C(j + k, j)",
					"int_of_num(binomial(r, j)) * int_of_num(binomial(r + k, k)) = "+
						"int_of_num(binomial(j + k, j)) * int_of_num(binomial(r + k, j + k))",
					ByArith(
						binomial.TrinomialRevision.At(r, k, j),
						Scaled(b.TermAs[Nat]("binomial(r + k, j + k)"), symmetric)))
				b.Show(
					"times the other factors",
					ByArith(Scaled(b.TermAs[Int]("(-1) ^ a * binomial(M, a) * G(&a - &r)"), revised)))
			}))
		inner := a.Have(
			"so each inner sum is C(j + k, j)·(−1)^a·C(M, a) times the column sum",
			"∀a:num. "+
				"    Σ_{r<n} (-1) ^ a * binomial(M, a) * binomial(r, j) * binomial(r + k, k) * G(&a - &r) = "+
				"    binomial(j + k, j) * "+
				"    ((-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, j + k) * G(&a - &r)))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("a")
				column := b.TermAs[Set[Nat]]("{r:num | r < n}")
				b.Show(
					"the constant comes out of the sum over r",
					ByArith(
						factored.At(i),
						int_sum.Congruence.At(
							column,
							b.TermAs[Fun[Nat, Int]](
								"λr:num. (-1) ^ a * binomial(M, a) * binomial(r, j) * binomial(r + k, k) * G(&a - &r)"),
							b.TermAs[Fun[Nat, Int]](
								"λr:num. binomial(j + k, j) * (-1) ^ a * binomial(M, a) * (binomial(r + k, j + k) * G(&a - &r))")),
						int_sum.ScalarLeft.At(
							b.TermAs[Int]("binomial(j + k, j) * (-1) ^ a * binomial(M, a)"),
							column,
							b.TermAs[Fun[Nat, Int]]("λr:num. binomial(r + k, j + k) * G(&a - &r)")),
						num_segment.FiniteBelowStrict.At(n)))
			}))
		a.Do(CalcEq(
			Leg(
				a.TermAs[Int]("Σ_{a<M + 1} binomial(j + k, j) * "+
					"((-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, j + k) * G(&a - &r)))"),
				"term by term",
				By(inner, int_sum.Congruence)),
			Leg(
				a.TermAs[Int]("binomial(j + k, j) * "+
					"Σ_{a<M + 1} (-1) ^ a * "+
					"binomial(M, a) * "+
					"(Σ_{r<n} binomial(r + k, j + k) * G(&a - &r))"),
				"the constant comes out of the sum over a",
				By(
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("M + 1")),
					int_sum.ScalarLeft.At(
						a.TermAs[Int]("int_of_num(binomial(j + k, j))"),
						a.TermAs[Set[Nat]]("{a:num | a < M + 1}"),
						a.TermAs[Fun[Nat, Int]]("λa:num. "+
							"    (-1) ^ a * binomial(M, a) * (Σ_{r<n} binomial(r + k, j + k) * G(&a - &r))")))),
			Leg(
				a.TermAs[Int]("binomial(j + k, j) * "+
					"((-1) ^ (j + k + 1) * Σ_{a<M - j - k} (-1) ^ a * binomial(M - j - k - 1, a) * G(&a + &1 + &k))"),
				"the column sum is BackwardDifferenceColumnSum",
				By(fits, vanishes, BackwardDifferenceColumnSum.At(M, j, k, n, G))),
			FinalLeg(
				"and the factors commute",
				ByArith()),
		))
	}),
})}

// BinomialConvolutionForwardEdge — BinomialConvolutionForward at the edge
// M = j + k, for a sequence given as the differences T(t) − T(t + 1) of a T
// vanishing from n on: the sum is C(j + k, j)·T(k). Row j + k against the
// differences is row j + k + 1 against T (AlternatingBinomialDifference),
// at each column r; and at order j + k + 1 the convolution leaves the single
// term at k.
var BinomialConvolutionForwardEdge = binomialConvolutionForwardEdgeThm{family.Add(registry.ProofEntry{
	Name: "BinomialConvolutionForwardEdge",
	Key:  "prop_d7f6318885bdbdf9",
	Build: family.Theorem(Statement{
		Binders:    "∀j k n:num. ∀T:(num → int).",
		Hypotheses: []string{"∀t:num. n ≤ t ⇒ T(t) = 0"},
		Conclusion: "Σ_{a<j + k + 1} (Σ_{r<n} (-1) ^ a * binomial(j + k, a) * binomial(r + j, j) * binomial(r, k) * (T(a + r) - T(a + r + 1))) = " +
			"binomial(j + k, j) * T(k)",
	}, func(a *Argument, j, k, n *Expr[Nat], T *Arrow[Nat, Int], vanishes Fact) {
		row := a.TermAs[Set[Nat]]("{a:num | a < j + k + 1}")
		longer := a.TermAs[Set[Nat]]("{a:num | a < j + k + 2}")
		column := a.TermAs[Set[Nat]]("{r:num | r < n}")
		finRow := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("j + k + 1"))
		finLonger := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("j + k + 2"))
		finColumn := num_segment.FiniteBelowStrict.At(n)
		perColumn := a.Have(
			"at each column r, row j + k against the differences of T is row j + k + 1 against T",
			"∀r:num. "+
				"    Σ_{a<j + k + 1} (-1) ^ a * "+
				"    binomial(j + k, a) * "+
				"    binomial(r + j, j) * "+
				"    binomial(r, k) * "+
				"    (T(a + r) - T(a + r + 1)) = "+
				"    Σ_{a<j + k + 2} (-1) ^ a * "+
				"    binomial(j + k + 1, a) * "+
				"    binomial(r + j, j) * "+
				"    binomial(r, k) * "+
				"    T(a + r)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.Show(
					"the column's factor comes out of both rows",
					ByArith(
						finRow,
						finLonger,
						At(AlternatingBinomialDifference,
							b.TermAs[Nat]("j + k"), b.TermAs[Fun[Nat, Int]]("λa:num. T(a + r)")),
						int_sum.ScalarLeft.At(b.TermAs[Int]("binomial(r + j, j) * binomial(r, k)"), row,
							b.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(j + k, a) * (T(a + r) - T(a + r + 1))")),
						int_sum.ScalarLeft.At(b.TermAs[Int]("binomial(r + j, j) * binomial(r, k)"), longer,
							b.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(j + k + 1, a) * T(a + r)"))))
			}))
		edge := a.Have(
			"at order j + k + 1 the convolution keeps the term at k alone",
			"Σ_{a<j + k + 2} (Σ_{r<n} (-1) ^ a * binomial(j + k + 1, a) * binomial(r + j, j) * binomial(r, k) * T(a + r)) = "+
				"binomial(j + k, j) * T(k)",
			CalcEq(
				Leg(
					a.TermAs[Int]("binomial(j + k, j) * Σ_{a<1} (-1) ^ a * binomial(0, a) * T(a + k)"),
					"BinomialConvolutionForward at order j + k + 1",
					ByArith(
						GroupPremises(a.Have(
							"j + k is below the order",
							"j + k < j + k + 1",
							ByArith()), vanishes,
							BinomialConvolutionForward.At(a.TermAs[Nat]("j + k + 1"), j, k, n, T)))),
				FinalLeg(
					"the one remaining term",
					ByArith(
						int_sum.SumBelowPeelFirst.At(
							a.TermAs[Nat]("0"), a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(0, a) * T(a + k)")),
						int_sum.BelowClauses.At(
							a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ (a + 1) * binomial(0, a + 1) * T(a + 1 + k)")),
						a.Have(
							"row 0 starts at 1",
							"binomial(0, 0) = 1",
							By(binomial.Clauses))))))
		a.Show(
			"exchange the sums, trade the rows, and exchange back",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{r<n} Σ_{a<j + k + 1} (-1) ^ a * "+
						"binomial(j + k, a) * "+
						"binomial(r + j, j) * "+
						"binomial(r, k) * "+
						"(T(a + r) - T(a + r + 1))"),
					"exchange the sums",
					By(
						finRow,
						finColumn,
						At(int_sum.Swap, row, column, a.TermAs[Fun2[Nat, Nat, Int]]("λa:num. λr:num. "+
							"    (-1) ^ a * "+
							"    binomial(j + k, a) * "+
							"    binomial(r + j, j) * "+
							"    binomial(r, k) * "+
							"    (T(a + r) - T(a + r + 1))")))),
				Leg(
					a.TermAs[Int](
						"Σ_{r<n} Σ_{a<j + k + 2} (-1) ^ a * "+
							"binomial(j + k + 1, a) * "+
							"binomial(r + j, j) * "+
							"binomial(r, k) * "+
							"T(a + r)"),
					"column by column",
					By(perColumn, int_sum.Congruence)),
				Leg(
					a.TermAs[Int](
						"Σ_{a<j + k + 2} (Σ_{r<n} (-1) ^ a * binomial(j + k + 1, a) * binomial(r + j, j) * binomial(r, k) * T(a + r))"),
					"exchange back",
					By(
						finLonger,
						finColumn,
						At(int_sum.Swap, column, longer, a.TermAs[Fun2[Nat, Nat, Int]]("λr:num. λa:num. "+
							"    (-1) ^ a * binomial(j + k + 1, a) * binomial(r + j, j) * binomial(r, k) * T(a + r)")))),
				FinalLeg(
					"and the convolution at the order past the edge",
					By(edge))))
	}),
})}

// BinomialConvolutionBackwardEdge — BinomialConvolutionBackward at the edge
// M = j + k, for a sequence given as the differences H(t) − H(t + 1) of an H
// vanishing up to j + k + 1 − n: the sum is (−1)^(j + k + 1)·C(j + k, j)·H(1 + k).
// Row j + k against the differences is row j + k + 1 against H
// (AlternatingBinomialDifference), at each column r; and at order j + k + 1
// the convolution leaves the single term at 1 + k.
var BinomialConvolutionBackwardEdge = binomialConvolutionBackwardEdgeThm{family.Add(registry.ProofEntry{
	Name: "BinomialConvolutionBackwardEdge",
	Key:  "prop_3484b6126aa011d3",
	Build: family.Theorem(Statement{
		Binders:    "∀j k n:num. ∀H:(int → int).",
		Hypotheses: []string{"∀t:int. t + &n ≤ &(j + k + 1) ⇒ H(t) = 0"},
		Conclusion: "Σ_{a<j + k + 1} (Σ_{r<n} (-1) ^ a * binomial(j + k, a) * binomial(r, j) * binomial(r + k, k) * (H(&a - &r) - H(&a - &r + &1))) = " +
			"(-1) ^ (j + k + 1) * binomial(j + k, j) * H(&1 + &k)",
	}, func(a *Argument, j, k, n *Expr[Nat], H *Arrow[Int, Int], vanishes Fact) {
		row := a.TermAs[Set[Nat]]("{a:num | a < j + k + 1}")
		longer := a.TermAs[Set[Nat]]("{a:num | a < j + k + 2}")
		column := a.TermAs[Set[Nat]]("{r:num | r < n}")
		finRow := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("j + k + 1"))
		finLonger := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("j + k + 2"))
		finColumn := num_segment.FiniteBelowStrict.At(n)
		perColumn := a.Have(
			"at each column r, row j + k against the differences of H is row j + k + 1 against H",
			"∀r:num. "+
				"    Σ_{a<j + k + 1} (-1) ^ a * "+
				"    binomial(j + k, a) * "+
				"    binomial(r, j) * "+
				"    binomial(r + k, k) * "+
				"    (H(&a - &r) - H(&a - &r + &1)) = "+
				"    Σ_{a<j + k + 2} (-1) ^ a * "+
				"    binomial(j + k + 1, a) * "+
				"    binomial(r, j) * "+
				"    binomial(r + k, k) * "+
				"    H(&a - &r)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.Show(
					"the column's factor comes out of both rows",
					ByArith(
						finRow,
						finLonger,
						At(AlternatingBinomialDifference,
							b.TermAs[Nat]("j + k"), b.TermAs[Fun[Nat, Int]]("λa:num. H(&a - &r)")),
						int_sum.ScalarLeft.At(b.TermAs[Int]("binomial(r, j) * binomial(r + k, k)"), row,
							b.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(j + k, a) * (H(&a - &r) - H(&a - &r + &1))")),
						int_sum.ScalarLeft.At(b.TermAs[Int]("binomial(r, j) * binomial(r + k, k)"), longer,
							b.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(j + k + 1, a) * H(&a - &r)"))))
			}))
		edge := a.Have(
			"at order j + k + 1 the convolution keeps the term at 1 + k alone",
			"Σ_{a<j + k + 2} (Σ_{r<n} (-1) ^ a * binomial(j + k + 1, a) * binomial(r, j) * binomial(r + k, k) * H(&a - &r)) = "+
				"(-1) ^ (j + k + 1) * binomial(j + k, j) * H(&1 + &k)",
			CalcEq(
				Leg(
					a.TermAs[Int](
						"(-1) ^ (j + k + 1) * binomial(j + k, j) * Σ_{a<1} (-1) ^ a * binomial(0, a) * H(&a + &1 + &k)"),
					"BinomialConvolutionBackward at order j + k + 1",
					ByArith(
						GroupPremises(a.Have(
							"j + k is below the order",
							"j + k < j + k + 1",
							ByArith()), vanishes,
							BinomialConvolutionBackward.At(a.TermAs[Nat]("j + k + 1"), j, k, n, H)))),
				FinalLeg(
					"the one remaining term",
					ByArith(
						int_sum.SumBelowPeelFirst.At(
							a.TermAs[Nat]("0"), a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ a * binomial(0, a) * H(&a + &1 + &k)")),
						int_sum.BelowClauses.At(
							a.TermAs[Fun[Nat, Int]]("λa:num. (-1) ^ (a + 1) * binomial(0, a + 1) * H(&(a + 1) + &1 + &k)")),
						a.Have(
							"row 0 starts at 1",
							"binomial(0, 0) = 1",
							By(binomial.Clauses))))))
		a.Show(
			"exchange the sums, trade the rows, and exchange back",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{r<n} Σ_{a<j + k + 1} (-1) ^ a * "+
						"binomial(j + k, a) * "+
						"binomial(r, j) * "+
						"binomial(r + k, k) * "+
						"(H(&a - &r) - H(&a - &r + &1))"),
					"exchange the sums",
					By(
						finRow,
						finColumn,
						At(int_sum.Swap, row, column, a.TermAs[Fun2[Nat, Nat, Int]]("λa:num. λr:num. "+
							"    (-1) ^ a * "+
							"    binomial(j + k, a) * "+
							"    binomial(r, j) * "+
							"    binomial(r + k, k) * "+
							"    (H(&a - &r) - H(&a - &r + &1))")))),
				Leg(
					a.TermAs[Int](
						"Σ_{r<n} Σ_{a<j + k + 2} (-1) ^ a * "+
							"binomial(j + k + 1, a) * "+
							"binomial(r, j) * "+
							"binomial(r + k, k) * "+
							"H(&a - &r)"),
					"column by column",
					By(perColumn, int_sum.Congruence)),
				Leg(
					a.TermAs[Int](
						"Σ_{a<j + k + 2} (Σ_{r<n} (-1) ^ a * binomial(j + k + 1, a) * binomial(r, j) * binomial(r + k, k) * H(&a - &r))"),
					"exchange back",
					By(
						finLonger,
						finColumn,
						At(int_sum.Swap, column, longer, a.TermAs[Fun2[Nat, Nat, Int]]("λr:num. λa:num. "+
							"    (-1) ^ a * binomial(j + k + 1, a) * binomial(r, j) * binomial(r + k, k) * H(&a - &r)")))),
				FinalLeg(
					"and the convolution at the order past the edge",
					By(edge))))
	}),
})}
