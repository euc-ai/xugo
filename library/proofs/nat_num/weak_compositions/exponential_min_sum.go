package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ExponentialMinSumRecurrence gives the first-arrival recursion for the
// binomial expression for the mean of the shorter of two waiting times.
// Pascal's rule splits each weighted term past column zero into the two
// possible contributions from the preceding row.
var ExponentialMinSumRecurrence = exponentialMinSumRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "ExponentialMinSumRecurrence",
	Key:  "prop_f4aa1b7fe1264b9",
	Build: family.Theorem(Statement{
		Binders:    "∀r s:num.",
		Conclusion: "&2 * «waitMin»(r + 1, s + 1) = &1 + «waitMin»(r, s + 1) + «waitMin»(r + 1, s)",
	},
		func(a *Argument, r, s *Expr[Nat]) {
			first := a.Have(
				"The coefficient in column zero stays one while the denominator doubles",
				"&2 * «weightedGap»(r + 1, s + 1, 0) = «weightedGap»(r, s + 1, 0)",
				Simp(Fwd(binomial.Clauses)),
				ByArith())
			split := a.Have(
				"Past column zero both contributions carry the same gap",
				"∀j:num. "+
					"    &2 * «weightedGap»(r + 1, s + 1, j + 1) = "+
					"    «weightedGap»(r, s + 1, j + 1) + «weightedGap»(r + 1, s, j)",
				Derive(func(a *Argument) {
					a.FixAs[Nat]("j")
					pascal := a.Have(
						"Split column j + 1 between columns j and j + 1 of the preceding row",
						"binomial(r + j + 1, j + 1) = binomial(r + j, j) + binomial(r + j, j + 1)",
						Simp(Rev(nat_arith.Add1), Fwd(binomial.Clauses)),
						Refl())
					a.Show(
						"Multiplication by two restores the preceding denominator",
						ByArith(pascal))
				}))
			indices := a.TermAs[Set[Nat]]("{j:num | j < s}")
			tail := a.Have(
				"Sum the two contributions over the remaining s columns",
				"&2 * (Σ_{j<s} «weightedGap»(r + 1, s + 1, j + 1)) = "+
					"(Σ_{j<s} «weightedGap»(r, s + 1, j + 1)) + (Σ_{j<s} «weightedGap»(r + 1, s, j))",
				By(
					split,
					num_segment.FiniteBelowStrict.At(s),
					real_sum.ScalarLeft.At(
						a.TermAs[Real]("&2"),
						a.TermAs[Fun[Nat, Real]]("λj:num. «weightedGap»(r + 1, s + 1, j + 1)"),
						indices),
					real_sum.Add.At(
						a.TermAs[Fun[Nat, Real]]("λj:num. «weightedGap»(r, s + 1, j + 1)"),
						a.TermAs[Fun[Nat, Real]]("«weightedGap»(r + 1, s)"),
						indices)))
			a.Show(
				"Restore column zero in both sums of length s + 1 and subtract the gaps",
				ByArith(
					first,
					tail,
					real_sum.SumBelowPeelFirst.At(s, a.TermAs[Fun[Nat, Real]]("«weightedGap»(r + 1, s + 1)")),
					real_sum.SumBelowPeelFirst.At(s, a.TermAs[Fun[Nat, Real]]("«weightedGap»(r, s + 1)"))))
		}),
})}

// ExponentialMinSumBinomial evaluates the weighted sum of the gaps k − j.
// Counting a chosen element in a subset gives a recurrence that turns each
// summand into a difference and identifies the last term by symmetry.
var ExponentialMinSumBinomial = exponentialMinSumBinomialThm{family.Add(registry.ProofEntry{
	Name: "ExponentialMinSumBinomial",
	Key:  "prop_6a6c3e8a105ed7b9",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Hypotheses: []string{
			"0 < k",
		},
		Conclusion: "Σ_{j<k} (&k - &j) * &binomial(k + j - 1, j) / &2 ^ (k + j) = " +
			"&k * &binomial(2 * k, k) / &4 ^ k",
	},
		func(a *Argument, k *Expr[Nat], positive Fact) {
			A, value := a.LetAs[Fun[Nat, Real]]("A", "λj:num. &2 * &j * &binomial(k + j - 1, j) / &2 ^ (k + j)")
			pointed := a.Have(
				"Choose a distinguished element before or after choosing the subset",
				"∀n j:num. &(j + 1) * &binomial(n + 1, j + 1) = &(n + 1) * &binomial(n, j)",
				Derive(func(a *Argument) {
					n := a.FixAs[Nat]("n")
					j := a.FixAs[Nat]("j")
					a.Show(
						"Use the trinomial identity with a singleton",
						ByArith(
							binomial.TrinomialRevision.At(n, a.TermAs[Nat]("1"), j),
							binomial.ColumnOne.At(a.TermAs[Nat]("n + 1")),
							binomial.ColumnOne.At(a.TermAs[Nat]("1 + j"))))
				}))
			difference := a.Have(
				"Each weighted gap is the forward difference of A",
				"∀j:num. (&k - &j) * &binomial(k + j - 1, j) / &2 ^ (k + j) = A(j + 1) - A(j)",
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					rows := a.Have(
						"The next row has index k + j",
						"k + j - 1 + 1 = k + j ∧ k + (j + 1) - 1 = k + j",
						ByArith(positive))
					next := a.Have(
						"Express the next numerator in terms of the current coefficient",
						"&(j + 1) * &binomial(k + j, j + 1) = &(k + j) * &binomial(k + j - 1, j)",
						By(rows, pointed.At(a.TermAs[Nat]("k + j - 1"), j)))
					a.Show(
						"The denominator doubles, leaving the factor k − j after subtraction",
						ByArith(value, next, rows))
				}))
			sum := a.Have(
				"Telescope the differences up to k",
				"Σ_{j<k} (&k - &j) * &binomial(k + j - 1, j) / &2 ^ (k + j) = A(k) - A(0)",
				By(difference, real_sum.TelescopeBelow.At(A, k)))
			oddRow := a.TermAs[Nat]("k + k - 1")
			middle := a.Have(
				"The two middle entries of the odd row agree",
				"binomial(k + k - 1, k) = binomial(k + k - 1, k - 1)",
				ByArith(positive, binomial.Symmetry.At(oddRow, k)))
			indices := a.Have(
				"The next row and column meet at the centre",
				"k + k - 1 + 1 = 2 * k ∧ k - 1 + 1 = k",
				ByArith(positive))
			numerator := a.Have(
				"The recurrence now gives the central coefficient in the last numerator",
				"&2 * &k * &binomial(k + k - 1, k) = &k * &binomial(2 * k, k)",
				ByArith(middle, indices, pointed.At(oddRow, a.TermAs[Nat]("k - 1"))))
			denominator := a.Have(
				"Pair the factors of two in the last denominator",
				"&2 ^ (k + k) = &4 ^ k",
				Derive(func(a *Argument) {
					square := a.Have(
						"Group the exponent into k pairs",
						"k + k = 2 * k ∧ &2 ^ 2 = &4",
						ByArith())
					a.Show(
						"Take the kth power of the square",
						By(square, real_pow.PowPow.At(a.TermAs[Real]("&2"), a.TermAs[Nat]("2"), k)))
				}))
			a.Show(
				"The initial term vanishes and the last gives the stated value",
				ByArith(value, numerator, denominator, sum))
		}),
})}

// ExponentialMinSumBounds bounds the waiting time expression by its
// second argument. It vanishes on both axes and increases by at most one
// per step in either coordinate. The two incoming increments at each
// lattice point are controlled together by the first-arrival recursion.
var ExponentialMinSumBounds = exponentialMinSumBoundsThm{family.Add(registry.ProofEntry{
	Name: "ExponentialMinSumBounds",
	Key:  "prop_10712a6c6e25450c",
	Build: family.Sections(Statement{
		Binders: "∀r s:num.",
		Conclusion: "«waitMin»(0, s) = &0 ∧ " +
			"«waitMin»(r, 0) = &0 ∧ " +
			"&0 ≤ «waitMin»(r, s) ∧ " +
			"«waitMin»(r, s) ≤ &s ∧ " +
			"«waitMin»(r, s) ≤ «waitMin»(r + 1, s) ∧ " +
			"«waitMin»(r + 1, s) ≤ «waitMin»(r, s) + &1 ∧ " +
			"«waitMin»(r, s) ≤ «waitMin»(r, s + 1) ∧ " +
			"«waitMin»(r, s + 1) ≤ «waitMin»(r, s) + &1",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			zeroColumn := ctx.Lemma("∀r:num. «waitMin»(r, 0) = &0",
				func(a *Argument, r *Expr[Nat]) {
					a.Show(
						"The sum is empty",
						ByArith(real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("«weightedGap»(r, 0)"))))
				})
			zeroRow := ctx.Lemma("∀s:num. «waitMin»(0, s) = &0",
				func(a *Argument) {
					a.Induct("s")
					a.Base(
						"The origin lies in the empty column",
						By(At(zeroColumn, a.TermAs[Nat]("0"))))
					a.Step(
						"Only column zero contributes to a nonempty sum",
						func(a *Argument, _ Fact) {
							a.Do(Simp(Fwd(nat_arith.Add1)))
							s := a.TermAs[Nat]("s")
							past := a.Have(
								"Each later binomial coefficient has column index greater than its row",
								"∀j:num. «weightedGap»(0, s + 1, j + 1) = &0",
								Derive(func(a *Argument) {
									a.FixAs[Nat]("j")
									a.Show(
										"The coefficient vanishes",
										ByArith(binomial.EqZero.At(a.TermAs[Nat]("0 + (j + 1) - 1"), a.TermAs[Nat]("j + 1"))))
								}))
							first := a.Have(
								"The coefficient is one, so the first term equals the full gap s + 1",
								"«weightedGap»(0, s + 1, 0) = &(s + 1)",
								Simp(Fwd(binomial.Clauses)),
								ByArith())
							tail := a.Have(
								"The remaining gaps sum to zero",
								"Σ_{j<s} «weightedGap»(0, s + 1, j + 1) = &0",
								By(
									past,
									real_sum.EqZero.At(
										a.TermAs[Set[Nat]]("{j:num | j < s}"),
										a.TermAs[Fun[Nat, Real]]("λj:num. «weightedGap»(0, s + 1, j + 1)"))))
							a.Show(
								"The first gap cancels the second mean",
								ByArith(
									first,
									tail,
									real_sum.SumBelowPeelFirst.At(s, a.TermAs[Fun[Nat, Real]]("«weightedGap»(0, s + 1)"))))
						})
				})
			fromRecursion := ctx.Lemma(Statement{
				Binders: "∀F:(num → num → real). ∀r s:num.",
				Hypotheses: []string{
					"∀i:num. F(i, 0) = &0",
					"∀j:num. F(0, j) = &0",
					"∀i j:num. &2 * F(i + 1, j + 1) = &1 + F(i, j + 1) + F(i + 1, j)",
				},
				Conclusion: "F(0, s) = &0 ∧ " +
					"F(r, 0) = &0 ∧ " +
					"&0 ≤ F(r, s) ∧ " +
					"F(r, s) ≤ &s ∧ " +
					"F(r, s) ≤ F(r + 1, s) ∧ " +
					"F(r + 1, s) ≤ F(r, s) + &1 ∧ " +
					"F(r, s) ≤ F(r, s + 1) ∧ " +
					"F(r, s + 1) ≤ F(r, s) + &1",
			},

				func(a *Argument, F *Arrow2[Nat, Nat, Real], column, row, recursion Fact) {
					incoming := a.Have(
						"Bound each value and the increments from its two predecessors",
						"∀r s:num. "+
							"    &0 ≤ F(r, s) ∧ "+
							"    F(r, s) ≤ &s ∧ "+
							"    F(r - 1, s) ≤ F(r, s) ∧ "+
							"    F(r, s) ≤ F(r - 1, s) + &1 ∧ "+
							"    F(r, s - 1) ≤ F(r, s) ∧ "+
							"    F(r, s) ≤ F(r, s - 1) + &1",
						Derive(func(a *Argument) {
							a.Induct("r")
							a.Base(
								"The first row is constant at zero",
								func(a *Argument) {
									s := a.FixAs[Nat]("s")
									a.Show(
										"Consecutive entries coincide",
										ByArith(row.At(s), row.At(a.TermAs[Nat]("s - 1"))))
								})
							a.Step(
								"Extend the bounds from one row to the next",
								func(a *Argument, previousRow Fact) {
									r := a.TermAs[Nat]("r")
									a.Induct("s")
									a.Base(
										"Both rows start at zero",
										ByArith(column.At(a.TermAs[Nat]("suc(r)")), column.At(r)))
									a.Step(
										"Compare the two neighbours of the new corner",
										func(a *Argument, previousColumn Fact) {
											s := a.TermAs[Nat]("s")
											near := a.Have(
												"The two neighbours differ by at most one",
												"F(r, s + 1) ≤ F(r + 1, s) + &1 ∧ F(r + 1, s) ≤ F(r, s + 1) + &1",
												ByArith(previousRow.At(a.TermAs[Nat]("s + 1")), previousColumn))
											a.Show(
												"The recursion puts each incoming increment between zero and one",
												ByArith(near, previousColumn, recursion.At(r, s)))
										})
								})
						}))
					r := a.FixAs[Nat]("r")
					s := a.FixAs[Nat]("s")
					a.Show(
						"Read the forward increments at the next row and the next column",
						ByArith(
							column.At(r),
							row.At(s),
							incoming.At(r, s),
							incoming.At(a.TermAs[Nat]("r + 1"), s),
							incoming.At(r, a.TermAs[Nat]("s + 1"))))
				})
			return ctx.Theorem(headline, func(a *Argument) {
				a.Show(
					"Apply the recursion bounds to the weighted sum",
					By(
						At(fromRecursion, a.TermAs[Fun2[Nat, Nat, Real]]("«waitMin»")),
						zeroRow,
						zeroColumn,
						ExponentialMinSumRecurrence))
			})
		}),
})}
