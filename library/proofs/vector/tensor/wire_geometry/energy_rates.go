package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// The partition-function bounds: Z(n, b), the sum of exp(−b·E(S)) over the states below
// n, factors over the levels; Rankin's bound and the exponential tilt compare it with the
// state count, and the integral test pins its logarithm to the integral of the level
// weight log(1 + exp(−x)). The limit these bounds feed is in energy_rates_limit.go.

// OccupationPartitionFunction — the partition function of the states below a cutoff
// factors over the levels: summing exp(−b·E(S)) over the states S below n gives the
// product of 1 + exp(−b(i + 1/2)) over the levels i < n. A state below n is a subset
// of the levels below n, its weight exp(−b·E(S)) is the product of the weights of its
// levels, and summing the products over the subsets of a finite set multiplies out the
// product of the 1 + weight.
var OccupationPartitionFunction = occupationPartitionFunctionThm{family.Add(registry.ProofEntry{
	Name: "OccupationPartitionFunction",
	Key:  "prop_fc3fba70a1f2a634",
	Build: family.Theorem(
		"∀b:real. ∀n:num. "+
			"    Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2)) = Π_{i<n} (&1 + exp(-b * (&i + &1 / &2)))",
		func(a *Argument, b *Expr[Real], n *Expr[Nat]) {
			levels := a.TermAs[Set[Nat]]("{i:num | i < n}")
			subsets := At(fock_space.FockCutSubsets, n)
			weights := a.Have(
				"the weight of a state is the product of the weights of its levels",
				Statement{
					Binders:    "∀S:set(num).",
					Hypotheses: []string{"S ⊆ {i:num | i < n}"},
					Conclusion: "exp(-b * Σ_{i∈S} (&i + &1 / &2)) = Π_{i∈S} exp(-b * (&i + &1 / &2))",
				},
				Derive(func(d *Argument) {
					S := d.FixAs[Set[Nat]]("S")
					below := d.Assume()
					d.Show(
						"the exponential turns the energy sum into a product",
						By(
							below,
							At(num_segment.FiniteBelowStrict, n),
							At(finite_set.FiniteSubset, S, levels),
							At(real_exp_log.ProductExp, S, d.TermAs[Fun[Nat, Real]]("λi:num. -b * (&i + &1 / &2)")),
							At(real_sum.ScalarLeft, d.TermAs[Real]("-b"), d.TermAs[Fun[Nat, Real]]("λi:num. &i + &1 / &2"), S)))
				}))
			a.Show(
				"the sum over the subsets of the products is the product of the 1 + weight",
				By(
					subsets,
					weights,
					At(num_segment.FiniteBelowStrict, n),
					At(real_sum.Congruence,
						a.TermAs[Set[Set[Nat]]]("{S:set(num) | S ⊆ {i:num | i < n}}"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(-b * Σ_{i∈S} (&i + &1 / &2))"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). Π_{i∈S} exp(-b * (&i + &1 / &2))")),
					At(
						real_product.SubsetProductsSum,
						levels,
						a.TermAs[Fun[Nat, Real]]("λi:num. exp(-b * (&i + &1 / &2))"))))
		}),
})}

// LevelFactorPositive — every factor 1 + exp(−b(i + 1/2)) of the partition function is
// positive, an exponential being positive.
var LevelFactorPositive = levelFactorPositiveThm{family.Add(registry.ProofEntry{
	Name: "LevelFactorPositive",
	Key:  "prop_57a375e888594cc7",
	Build: family.Theorem("∀b:real. ∀i:num. &0 < &1 + exp(-b * (&i + &1 / &2))",
		func(a *Argument, b *Expr[Real], i *Expr[Nat]) {
			a.Show(
				"an exponential is positive",
				ByArith(At(real_exp_log.ExpPositive, a.TermAs[Real]("-b * (&i + &1 / &2)"))))
		}),
})}

// OccupationPartitionPositive — the partition function Z(n, b) of the states below n is
// positive at every b: it is the product over the levels i < n of the factors
// 1 + exp(−b(i + 1/2)), each of them positive.
var OccupationPartitionPositive = occupationPartitionPositiveThm{family.Add(registry.ProofEntry{
	Name: "OccupationPartitionPositive",
	Key:  "prop_59f1b4d78e08b65d",
	Build: family.Theorem(Statement{
		Binders:    "∀b:real. ∀n:num.",
		Conclusion: "&0 < «Z»(n, b)",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(a *Argument, b *Expr[Real], n *Expr[Nat]) {
		a.Show(
			"Z(n, b) is the product of the factors 1 + exp(−b(i + 1/2)), each positive",
			By(
				At(LevelFactorPositive, b),
				OccupationPartitionFunction.At(b, n),
				num_segment.FiniteBelowStrict.At(n),
				real_exp_log.LogProduct.At(
					a.TermAs[Set[Nat]]("{i:num | i < n}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &1 + exp(-b * (&i + &1 / &2))"))))
	}),
})}

// OccupationRankin — Rankin's bound: for b ≥ 0 and a cutoff n ≥ h, the number of states
// of energy at most h is at most exp(b·h) times the partition function Z(n, b) of the
// states below n. A state S of energy at most h carries the weight
// exp(b·h)·exp(−b·E(S)) = exp(b(h − E(S))) ≥ 1, and those states are among the states
// below n, every one of positive weight.
var OccupationRankin = occupationRankinThm{family.Add(registry.ProofEntry{
	Name: "OccupationRankin",
	Key:  "prop_a3e391a33eae384a",
	Build: family.Theorem(Statement{
		Binders:    "∀h b:real. ∀n:num.",
		Hypotheses: []string{"&0 ≤ b", "h ≤ &n"},
		Conclusion: "&occupation_count(h) ≤ exp(b * h) * «Z»(n, b)",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(a *Argument, h, b *Expr[Real], n *Expr[Nat], nonneg, cut Fact) {
		occupied := a.TermAs[Set[Set[Nat]]]("occupation_states(h)")
		atLeastOne := a.Have(
			"a state of energy at most h has weight exp(b·h)·exp(−b·E(S)) at least 1",
			"∀S:set(num). Σ_{i∈S} (&i + &1 / &2) ≤ h ⇒ &1 ≤ exp(b * h) * exp(-b * Σ_{i∈S} (&i + &1 / &2))",
			Derive(func(d *Argument) {
				d.FixAs[Set[Nat]]("S")
				low := d.Assume()
				d.Show(
					"exp(b(h − E(S))) is at least 1 + b(h − E(S)), and b(h − E(S)) ≥ 0",
					ByArith(
						low,
						nonneg,
						At(real_order_ring.LessEqMulLeft, b, d.TermAs[Real]("Σ_{i∈S} (&i + &1 / &2)"), h),
						At(real_exp_log.ExpAdd, d.TermAs[Real]("b * h"), d.TermAs[Real]("-b * Σ_{i∈S} (&i + &1 / &2)")),
						At(real_exp_log.ExpLowerBound, d.TermAs[Real]("b * h + -b * Σ_{i∈S} (&i + &1 / &2)"))))
			}))
		weightOf := a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(-b * Σ_{i∈S} (&i + &1 / &2))")
		counted := a.Have(
			"so the number of these states is at most exp(b·h) times their total weight",
			"Σ_{S∈occupation_states(h)} &1 ≤ "+
				"exp(b * h) * Σ_{S∈occupation_states(h)} exp(-b * Σ_{i∈S} (&i + &1 / &2))",
			By(
				atLeastOne,
				At(fock_space.OccupationFinite, h),
				At(real_sum.Monotone,
					occupied,
					a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). &1"),
					a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(b * h) * exp(-b * Σ_{i∈S} (&i + &1 / &2))")),
				At(real_sum.ScalarLeft, a.TermAs[Real]("exp(b * h)"), weightOf, occupied)))
		positive := a.Have(
			"every weight is positive",
			"∀S:set(num). &0 ≤ exp(-b * Σ_{i∈S} (&i + &1 / &2))",
			Derive(func(d *Argument) {
				d.FixAs[Set[Nat]]("S")
				d.Show(
					"an exponential is positive",
					ByArith(At(real_exp_log.ExpPositive, d.TermAs[Real]("-b * Σ_{i∈S} (&i + &1 / &2)"))))
			}))
		inside := a.Have(
			"the states of energy at most h are among the states below n",
			"Σ_{S∈occupation_states(h)} exp(-b * Σ_{i∈S} (&i + &1 / &2)) ≤ «Z»(n, b)",
			By(
				positive,
				cut,
				At(fock_space.OccupationCut, h, n),
				At(fock_space.FockCutFinite, n),
				At(real_sum.Subset, occupied, a.TermAs[Set[Set[Nat]]]("fock_cut(n)"), weightOf)))
		a.Show(
			"the number of states is the sum of 1 over them, and exp(b·h) is positive",
			ByArith(
				counted,
				inside,
				At(OccupationCountDef, h),
				At(fock_space.OccupationFinite, h),
				At(real_sum.CardAsSum, occupied),
				At(real_exp_log.ExpPositive, a.TermAs[Real]("b * h"))))
	}),
})}

// OccupationTilt — the two tails of an energy window under an exponential tilt: for
// b ≥ 0, b₁ ≤ b ≤ b₂ and any window from l to h, the partition function Z(n, b) is at
// most exp(−b·l) times the number of states of energy at most h, plus exp((b₂ − b)·l)
// Z(n, b₂) for the states below the window and exp((b₁ − b)·h) Z(n, b₁) for those above
// it. Each state's weight exp(−b·E) is bounded by the one of the three terms that its
// energy selects, and summing over the states below n gives the three totals.
var OccupationTilt = occupationTiltThm{family.Add(registry.ProofEntry{
	Name: "OccupationTilt",
	Key:  "prop_6b701ec43935d5e9",
	Build: family.Sections(Statement{
		Binders:    "∀l h b b₁ b₂:real. ∀n:num.",
		Hypotheses: []string{"&0 ≤ b", "b₁ ≤ b", "b ≤ b₂"},
		Conclusion: "«Z»(n, b) ≤ " +
			"exp(-b * l) * &occupation_count(h) + " +
			"exp((b₂ - b) * l) * «Z»(n, b₂) + " +
			"exp((b₁ - b) * h) * «Z»(n, b₁)",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		termwise := ctx.Lemma(Statement{
			Binders:    "∀l h b b₁ b₂ E:real.",
			Hypotheses: []string{"&0 ≤ b", "b₁ ≤ b", "b ≤ b₂"},
			Conclusion: "exp(-b * E) ≤ " +
				"exp(-b * l) * COND(E ≤ h, &1, &0) + " +
				"exp((b₂ - b) * l) * exp(-b₂ * E) + " +
				"exp((b₁ - b) * h) * exp(-b₁ * E)",
		}, func(arg *Argument, l, h, b, b1, b2, E *Expr[Real], nonneg, lower, upper Fact) {
			arg.Cases(arg.Term("E ≤ l"))
			arg.When(
				"below the window the tilt to b₂ dominates: (b₂ − b)(l − E) ≥ 0",
				func(c *Argument, low Fact) {
					c.Show(
						"exp(−b·E) ≤ exp((b₂ − b)·l − b₂·E), and the other two terms are not negative",
						ByArith(
							low,
							upper,
							At(real_construction.LessEqMul, c.TermAs[Real]("b₂ - b"), c.TermAs[Real]("l - E")),
							At(real_exp_log.ExpAdd, c.TermAs[Real]("(b₂ - b) * l"), c.TermAs[Real]("-b₂ * E")),
							At(real_exp_log.ExpLessIff, c.TermAs[Real]("(b₂ - b) * l + -b₂ * E"), c.TermAs[Real]("-b * E")),
							At(real_order_ring.MulPos, c.TermAs[Real]("exp((b₁ - b) * h)"), c.TermAs[Real]("exp(-b₁ * E)")),
							At(real_exp_log.ExpPositive, c.TermAs[Real]("(b₁ - b) * h")),
							At(real_exp_log.ExpPositive, c.TermAs[Real]("-b₁ * E")),
							At(real_exp_log.ExpPositive, c.TermAs[Real]("-b * l")),
							At(
								real_construction.LessEqMul, c.TermAs[Real]("exp(-b * l)"), c.TermAs[Real]("COND(E ≤ h, &1, &0)"))))
				})
			arg.Otherwise(
				"above the bottom of the window",
				func(c *Argument, aboveLow Fact) {
					c.Cases(c.Term("E ≤ h"))
					c.When(
						"inside the window the weight is at most exp(−b·l)",
						func(d *Argument, inside Fact) {
							d.Show(
								"b·l ≤ b·E, and the other two terms are positive",
								ByArith(
									aboveLow,
									inside,
									nonneg,
									At(real_order_ring.LessEqMulLeft, b, l, E),
									At(real_exp_log.ExpLessIff, d.TermAs[Real]("-b * l"), d.TermAs[Real]("-b * E")),
									At(real_order_ring.MulPos, d.TermAs[Real]("exp((b₁ - b) * h)"), d.TermAs[Real]("exp(-b₁ * E)")),
									At(real_order_ring.MulPos, d.TermAs[Real]("exp((b₂ - b) * l)"), d.TermAs[Real]("exp(-b₂ * E)")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("(b₁ - b) * h")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("-b₁ * E")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("(b₂ - b) * l")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("-b₂ * E"))))
						})
					c.Otherwise(
						"above the window the tilt to b₁ dominates: (b − b₁)(E − h) ≥ 0",
						func(d *Argument, aboveHigh Fact) {
							d.Show(
								"exp(−b·E) ≤ exp((b₁ − b)·h − b₁·E), and the other two terms are not negative",
								ByArith(
									aboveLow,
									aboveHigh,
									lower,
									At(real_construction.LessEqMul, d.TermAs[Real]("b - b₁"), d.TermAs[Real]("E - h")),
									At(real_exp_log.ExpAdd, d.TermAs[Real]("(b₁ - b) * h"), d.TermAs[Real]("-b₁ * E")),
									At(real_exp_log.ExpLessIff, d.TermAs[Real]("(b₁ - b) * h + -b₁ * E"), d.TermAs[Real]("-b * E")),
									At(real_order_ring.MulPos, d.TermAs[Real]("exp((b₂ - b) * l)"), d.TermAs[Real]("exp(-b₂ * E)")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("(b₂ - b) * l")),
									At(real_exp_log.ExpPositive, d.TermAs[Real]("-b₂ * E"))))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			l, h, b, b1, b2 *Expr[Real],
			n *Expr[Nat],
			nonneg, lower, upper Fact,
		) {
			states := a.TermAs[Set[Set[Nat]]]("fock_cut(n)")
			weights := a.Have(
				"each weight is bounded by the term its energy selects",
				"∀S:set(num). "+
					"    exp(-b * Σ_{i∈S} (&i + &1 / &2)) ≤ "+
					"    exp(-b * l) * COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0) + "+
					"    exp((b₂ - b) * l) * exp(-b₂ * Σ_{i∈S} (&i + &1 / &2)) + "+
					"    exp((b₁ - b) * h) * exp(-b₁ * Σ_{i∈S} (&i + &1 / &2))",
				Derive(func(d *Argument) {
					d.FixAs[Set[Nat]]("S")
					d.Show(
						"the termwise bound at the energy of S",
						By(nonneg, lower, upper, At(termwise, l, h, b, b1, b2, d.TermAs[Real]("Σ_{i∈S} (&i + &1 / &2)"))))
				}))
			split := a.Have(
				"the sum of the bounds is the three totals",
				"Σ_{S∈fock_cut(n)} (exp(-b * l) * COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0) + exp((b₂ - b) * l) * exp(-b₂ * Σ_{i∈S} (&i + &1 / &2)) + exp((b₁ - b) * h) * exp(-b₁ * Σ_{i∈S} (&i + &1 / &2))) = "+
					"exp(-b * l) * (Σ_{S∈fock_cut(n)} COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0)) + "+
					"exp((b₂ - b) * l) * «Z»(n, b₂) + "+
					"exp((b₁ - b) * h) * «Z»(n, b₁)",
				ByArith(
					At(fock_space.FockCutFinite, n),
					At(real_sum.Add,
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). "+
							"    exp(-b * l) * COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0) + "+
							"    exp((b₂ - b) * l) * exp(-b₂ * Σ_{i∈S} (&i + &1 / &2))"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp((b₁ - b) * h) * exp(-b₁ * Σ_{i∈S} (&i + &1 / &2))"),
						states),
					At(real_sum.Add,
						a.TermAs[Fun[Set[Nat], Real]](
							"λS:set(num). exp(-b * l) * COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0)"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp((b₂ - b) * l) * exp(-b₂ * Σ_{i∈S} (&i + &1 / &2))"),
						states),
					At(real_sum.ScalarLeft,
						a.TermAs[Real]("exp(-b * l)"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0)"),
						states),
					At(real_sum.ScalarLeft,
						a.TermAs[Real]("exp((b₂ - b) * l)"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(-b₂ * Σ_{i∈S} (&i + &1 / &2))"),
						states),
					At(real_sum.ScalarLeft,
						a.TermAs[Real]("exp((b₁ - b) * h)"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(-b₁ * Σ_{i∈S} (&i + &1 / &2))"),
						states)))
			windowed := a.TermAs[Set[Set[Nat]]]("{S:set(num) | S ∈ fock_cut(n) ∧ Σ_{i∈S} (&i + &1 / &2) ≤ h}")
			counted := a.Have(
				"the states below n of energy at most h are at most occupation_count(h) in number",
				"Σ_{S∈fock_cut(n)} COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0) ≤ &occupation_count(h)",
				ByArith(
					a.Have(
						"they are states of energy at most h",
						"{S:set(num) | S ∈ fock_cut(n) ∧ Σ_{i∈S} (&i + &1 / &2) ≤ h} ⊆ occupation_states(h)",
						BySets(At(fock_space.FockCutDef, n))),
					At(fock_space.FockCutFinite, n),
					At(
						real_sum.IndicatorSum,
						states,
						a.TermAs[Fun[Set[Nat], Bool]]("λS:set(num). Σ_{i∈S} (&i + &1 / &2) ≤ h")),
					At(OccupationCountDef, h),
					At(fock_space.OccupationFinite, h),
					At(cardinality.CardSubset,
						windowed,
						a.TermAs[Set[Set[Nat]]]("occupation_states(h)"))))
			a.Show(
				"sum the termwise bounds over the states below n",
				ByArith(
					weights,
					split,
					counted,
					At(fock_space.FockCutFinite, n),
					At(real_sum.Monotone,
						states,
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). exp(-b * Σ_{i∈S} (&i + &1 / &2))"),
						a.TermAs[Fun[Set[Nat], Real]]("λS:set(num). "+
							"    exp(-b * l) * COND(Σ_{i∈S} (&i + &1 / &2) ≤ h, &1, &0) + "+
							"    exp((b₂ - b) * l) * exp(-b₂ * Σ_{i∈S} (&i + &1 / &2)) + "+
							"    exp((b₁ - b) * h) * exp(-b₁ * Σ_{i∈S} (&i + &1 / &2))")),
					At(real_exp_log.ExpPositive, a.TermAs[Real]("-b * l"))))
		})
	}),
})}

// DecreasingIntegralTest — the integral test for a continuous function f decreasing on
// [0, ∞), on the grid 0, w, …, n·w of step w > 0: w times the sum of f at the right ends
// of the pieces is at most the integral of f from 0 to n·w, which is at most that sum
// plus w(f(0) − f(n·w)), the left-end sum. On each piece f lies between its values
// at the two ends, so the piece's integral lies between w times those values; the pieces
// are added by induction on n.
var DecreasingIntegralTest = decreasingIntegralTestThm{family.Add(registry.ProofEntry{
	Name: "DecreasingIntegralTest",
	Key:  "prop_86471ca38f3833c6",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀w:real. ∀n:num.",
		Hypotheses: []string{
			"&0 < w",
			"real_continuous_on(𝕌, f)",
			"∀x y:real. &0 ≤ x ∧ x ≤ y ⇒ f(y) ≤ f(x)",
		},
		Conclusion: "w * Σ_{i<n} f(w * &(i + 1)) ≤ real_integral(f, &0, w * &n) ∧ " +
			"real_integral(f, &0, w * &n) ≤ w * Σ_{i<n} f(w * &(i + 1)) + w * (f(&0) - f(w * &n))",
	}, func(arg *Argument, f *Arrow[Real, Real], w *Expr[Real], wide, continuous, decreasing Fact) {
		zero := arg.TermAs[Real]("&0")
		rightEnds := arg.TermAs[Fun[Nat, Real]]("λi:num. f(w * &(i + 1))")
		arg.Induct("n")
		arg.Base(
			"with no pieces the sums and the integral vanish",
			ByArith(At(real_sum.BelowClauses, rightEnds), At(real_integral.IntegralOverPoint, f, zero)))
		arg.Step(
			"one more piece, from n·w to (n + 1)·w",
			func(b *Argument, ih Fact) {
				u, v := b.TermAs[Real]("w * &n"), b.TermAs[Real]("w * &suc(n)")
				gridNonneg := b.Have(
					"the grid point n·w is not negative",
					"&0 ≤ w * &n",
					ByArith(
						wide,
						At(real_order_ring.NumNonneg, b.TermAs[Nat]("n")),
						At(real_construction.LessEqMul, w, b.TermAs[Real]("&n"))))
				order := b.Have(
					"the new piece starts at or past 0 and has width w",
					"&0 ≤ w * &n ∧ w * &n ≤ w * &suc(n) ∧ w * &suc(n) - (w * &n) = w",
					ByArith(wide, gridNonneg))
				between := b.Have(
					"on the new piece f lies between its values at the two ends",
					"∀x:real. w * &n ≤ x ∧ x ≤ w * &suc(n) ⇒ f(w * &suc(n)) ≤ f(x) ∧ f(x) ≤ f(w * &n)",
					Derive(func(d *Argument) {
						x := d.FixAs[Real]("x")
						inside := d.Assume()
						d.Show(
							"f decreases past 0",
							ByArith(wide, inside, decreasing.At(u, x), decreasing.At(x, v), gridNonneg))
					}))
				onInterval := b.Have(
					"f is continuous on the interval from 0 to the new end",
					"real_continuous_on(⟦&0, w * &suc(n)⟧, f)",
					BySets(
						continuous,
						At(
							real_continuous.ContinuousOnSubset,
							f,
							b.TermAs[Set[Real]]("𝕌"),
							b.TermAs[Set[Real]]("⟦&0, w * &suc(n)⟧"))))
				integrable := b.Have(
					"so f has an integral over the new piece",
					"real_has_integral(f, w * &n, w * &suc(n), real_integral(f, w * &n, w * &suc(n)))",
					By(
						onInterval,
						order,
						At(real_order_ring.LessEqRefl, v),
						At(real_integral.SubintervalHasIntegral, f, zero, v, u, v)))
				piece := b.Have(
					"the integral over the new piece lies between w·f((n + 1)·w) and w·f(n·w)",
					"w * f(w * &suc(n)) ≤ real_integral(f, w * &n, w * &suc(n)) ∧ "+
						"real_integral(f, w * &n, w * &suc(n)) ≤ w * f(w * &n)",
					ByArith(
						between,
						order,
						integrable,
						At(real_integral.HasIntegralConst, u, v, f.Apply(v)),
						At(real_integral.HasIntegralConst, u, v, f.Apply(u)),
						At(
							real_integral.HasIntegralLessEq, b.TermAs[Fun[Real, Real]]("λx:real. f(w * &suc(n))"), f, u, v),
						At(real_integral.HasIntegralLessEq, f, b.TermAs[Fun[Real, Real]]("λx:real. f(w * &n)"), u, v)))
				additive := b.Have(
					"the integral to the new end is the old integral plus the new piece",
					"real_integral(f, &0, w * &n) + real_integral(f, w * &n, w * &suc(n)) = "+
						"real_integral(f, &0, w * &suc(n))",
					ByArith(
						onInterval,
						order,
						At(real_order_ring.LessEqRefl, zero),
						At(real_order_ring.LessEqRefl, v),
						At(real_integral.IntegralAdditive, f, zero, v, zero, u, v)))
				peeled := b.Have(
					"the sum gains the value at the new right end",
					"Σ_{i<suc(n)} f(w * &(i + 1)) = Σ_{i<n} f(w * &(i + 1)) + f(w * &suc(n))",
					ByArith(At(real_sum.BelowClauses, rightEnds)))
				b.Show(
					"add the bounds of the new piece to the induction hypothesis",
					ByArith(additive, Scaled(w, peeled), piece, ih))
			})
	}),
})}

// LevelWeight — the free energy log(1 + exp(−x)) of a single level at energy x is
// continuous, decreasing, and lies strictly above 0 and at most exp(−x). The map
// x ↦ 1 + exp(−x) is continuous, positive and decreasing, the logarithm is continuous
// and increasing on the positive reals, and 1 + y ≤ exp(y) at y = exp(−x) gives
// log(1 + exp(−x)) ≤ exp(−x).
var LevelWeight = levelWeightThm{family.Add(registry.ProofEntry{
	Name: "LevelWeight",
	Key:  "prop_c00cbbb0324dcf07",
	Build: family.Theorem(
		"real_continuous_on(𝕌, λx:real. log(&1 + exp(-x))) ∧ "+
			"(∀x y:real. x ≤ y ⇒ log(&1 + exp(-y)) ≤ log(&1 + exp(-x))) ∧ "+
			"(∀x:real. &0 < log(&1 + exp(-x)) ∧ log(&1 + exp(-x)) ≤ exp(-x))",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			negation := a.TermAs[Fun[Real, Real]]("λx:real. -x")
			exp := a.TermAs[Fun[Real, Real]]("real_exp")
			shifted := a.TermAs[Fun[Real, Real]]("λx:real. &1 + exp(-x)")
			log := a.TermAs[Fun[Real, Real]]("real_log")
			decay := a.Have(
				"x ↦ exp(−x) is continuous, as the exponential after the negation",
				"real_continuous_on(𝕌, λx:real. exp(-x))",
				By(
					// Normalized: ComposeApply turns exp ∘ (λx. −x) into λx. exp(−x), no refutation.
					Normalized,
					a.Have(
						"the negation is continuous",
						"real_continuous_on(𝕌, λx:real. -x)",
						By(real_continuous.ContinuousOnId, real_continuous.ContinuousOnNeg)),
					real_exp_log.ExpContinuous,
					set_basic.InUniv,
					At(real_continuous.ContinuousOnCompose, exp, negation, line, line),
					At(functions.ComposeApply, exp, negation)))
			positives := a.TermAs[Set[Real]]("{y:real | &0 < y}")
			continuous := a.Have(
				"the logarithm, continuous on the positive reals, after the positive map 1 + exp(−x)",
				"real_continuous_on(𝕌, λx:real. log(&1 + exp(-x)))",
				By(
					a.Have(
						"1 + exp(−x) takes positive values",
						"∀x:real. &1 + exp(-x) ∈ {y:real | &0 < y}",
						Derive(func(d *Argument) {
							d.FixAs[Real]("x")
							d.Show(
								"an exponential is positive",
								ByArith(At(real_exp_log.ExpPositive, d.TermAs[Real]("-x"))))
						})),
					a.Have(
						"x ↦ 1 + exp(−x) is continuous",
						"real_continuous_on(𝕌, λx:real. &1 + exp(-x))",
						By(decay, real_continuous.ContinuousOnConst, real_continuous.ContinuousOnAdd)),
					a.Have(
						"the logarithm is continuous at every positive real",
						"real_continuous_on({y:real | &0 < y}, real_log)",
						BySets(real_exp_log.LogContinuous, At(real_continuous.ContinuousAtOn, log, positives))),
					set_basic.InUniv,
					At(real_continuous.ContinuousOnCompose, log, shifted, line, positives),
					At(functions.ComposeApply, log, shifted)))
			decreasing := a.Have(
				"exp(−x) decreases, and the logarithm increases",
				"∀x y:real. x ≤ y ⇒ log(&1 + exp(-y)) ≤ log(&1 + exp(-x))",
				Derive(func(d *Argument) {
					d.FixAs[Real]("x")
					d.FixAs[Real]("y")
					ordered := d.Assume()
					d.Show(
						"1 + exp(−y) ≤ 1 + exp(−x), both positive",
						ByArith(
							ordered,
							At(real_exp_log.ExpLessIff, d.TermAs[Real]("-x"), d.TermAs[Real]("-y")),
							At(real_exp_log.ExpPositive, d.TermAs[Real]("-x")),
							At(real_exp_log.ExpPositive, d.TermAs[Real]("-y")),
							At(real_exp_log.LogLessIff, d.TermAs[Real]("&1 + exp(-x)"), d.TermAs[Real]("&1 + exp(-y)"))))
				}))
			bounded := a.Have(
				"1 < 1 + exp(−x) ≤ exp(exp(−x))",
				"∀x:real. &0 < log(&1 + exp(-x)) ∧ log(&1 + exp(-x)) ≤ exp(-x)",
				Derive(func(d *Argument) {
					d.FixAs[Real]("x")
					d.Show(
						"take logarithms",
						ByArith(
							At(real_exp_log.ExpPositive, d.TermAs[Real]("-x")),
							At(real_exp_log.LogPos, d.TermAs[Real]("&1 + exp(-x)")),
							At(real_exp_log.ExpLowerBound, d.TermAs[Real]("exp(-x)")),
							At(real_exp_log.LogExp, d.TermAs[Real]("exp(-x)")),
							At(real_exp_log.LogLessIff, d.TermAs[Real]("exp(exp(-x))"), d.TermAs[Real]("&1 + exp(-x)"))))
				}))
			a.Show(
				"the three properties together",
				By(continuous, decreasing, bounded))
		}),
})}

// LogPartitionBounds — at inverse temperature b > 0 the free energy log Z(n, b) of the
// states below n is a midpoint Riemann sum of the level weight φ(x) = log(1 + exp(−x))
// on the grid of step b, so b·log Z(n, b) lies within b·log 2 of the integral of φ from
// 0 to n·b. The partition function is the product over the levels i < n of
// 1 + exp(−b(i + 1/2)), so its logarithm is the sum of φ(b(i + 1/2)); φ decreases, so
// that sum lies between the sums at the right ends b(i + 1) and the left ends b·i, which
// enclose the integral and differ by φ(0) − φ(n·b) ≤ φ(0) = log 2.
var LogPartitionBounds = logPartitionBoundsThm{family.Add(registry.ProofEntry{
	Name: "LogPartitionBounds",
	Key:  "prop_acfa7a282db45c19",
	Build: family.Theorem(Statement{
		Binders:    "∀b:real. ∀n:num.",
		Hypotheses: []string{"&0 < b"},
		Conclusion: "real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) - b * log(&2) ≤ " +
			"b * log(«Z»(n, b)) ∧ " +
			"b * log(«Z»(n, b)) ≤ real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) + b * log(&2)",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(a *Argument, b *Expr[Real], n *Expr[Nat], positive Fact) {
		weight := a.TermAs[Fun[Real, Real]]("λx:real. log(&1 + exp(-x))")
		levels := a.Conjuncts(
			LevelWeight,
			"the level weight is continuous",
			"the level weight decreases",
			"the level weight lies between 0 and exp(−x)")
		continuous, decreasing, bounded := levels[0], levels[1], levels[2]
		below := a.TermAs[Set[Nat]]("{i:num | i < n}")
		logPartition := a.Have(
			"log Z(n, b) is the sum of the level weights at the midpoints b(i + 1/2)",
			"log(«Z»(n, b)) = Σ_{i<n} log(&1 + exp(-b * (&i + &1 / &2)))",
			By(
				At(LevelFactorPositive, b),
				At(OccupationPartitionFunction, b, n),
				At(num_segment.FiniteBelowStrict, n),
				At(
					real_exp_log.LogProduct, below, a.TermAs[Fun[Nat, Real]]("λi:num. &1 + exp(-b * (&i + &1 / &2))"))))
		integralTest := a.Have(
			"the integral test on the grid of step b",
			"b * Σ_{i<n} log(&1 + exp(-(b * &(i + 1)))) ≤ "+
				"real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) ∧ "+
				"real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) ≤ "+
				"b * Σ_{i<n} log(&1 + exp(-(b * &(i + 1)))) + b * (log(&1 + exp(-&0)) - log(&1 + exp(-(b * &n))))",
			By(decreasing, continuous, positive, At(DecreasingIntegralTest, weight, b, n)))
		midpoints := a.Have(
			"a midpoint lies between the two ends of its piece, where φ is larger on the left",
			"∀i:num. "+
				"    log(&1 + exp(-(b * &(i + 1)))) ≤ log(&1 + exp(-b * (&i + &1 / &2))) ∧ "+
				"    log(&1 + exp(-b * (&i + &1 / &2))) ≤ log(&1 + exp(-(b * &i)))",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				midpoint := d.TermAs[Real]("b * (&i + &1 / &2)")
				d.Show(
					"b·i ≤ b(i + 1/2) ≤ b(i + 1)",
					ByArith(
						positive,
						decreasing.At(midpoint, d.TermAs[Real]("b * &(i + 1)")),
						decreasing.At(d.TermAs[Real]("b * &i"), midpoint)))
			}))
		enclosed := a.Have(
			"so the midpoint sum lies between the right-end and the left-end sums",
			"Σ_{i<n} log(&1 + exp(-(b * &(i + 1)))) ≤ Σ_{i<n} log(&1 + exp(-b * (&i + &1 / &2))) ∧ "+
				"Σ_{i<n} log(&1 + exp(-b * (&i + &1 / &2))) ≤ Σ_{i<n} log(&1 + exp(-(b * &i)))",
			By(
				midpoints,
				At(num_segment.FiniteBelowStrict, n),
				At(real_sum.Monotone,
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-(b * &(i + 1))))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-b * (&i + &1 / &2)))")),
				At(real_sum.Monotone,
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-b * (&i + &1 / &2)))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-(b * &i)))"))))
		leftEnds := a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-(b * &i)))")
		shifted := a.Have(
			"the left-end sum exceeds the right-end sum by at most φ(0) = log 2",
			"Σ_{i<n} log(&1 + exp(-(b * &i))) ≤ log(&2) + Σ_{i<n} log(&1 + exp(-(b * &(i + 1))))",
			ByArith(
				bounded.At(a.TermAs[Real]("b * &n")),
				At(real_sum.BelowClauses, leftEnds),
				At(real_sum.SumBelowPeelFirst, n, leftEnds),
				real_exp_log.ExpZero))
		rightSum := a.TermAs[Real]("Σ_{i<n} log(&1 + exp(-(b * &(i + 1))))")
		midSum := a.TermAs[Real]("Σ_{i<n} log(&1 + exp(-b * (&i + &1 / &2)))")
		lower := a.Have(
			"below: b times the right-end sum is at most b·log "+
				"Z(n, b), and the integral exceeds it by at most b·log 2",
			"real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) - b * log(&2) ≤ b * log(«Z»(n, b))",
			ByArith(
				positive,
				bounded.At(a.TermAs[Real]("b * &n")),
				Scaled(b, logPartition),
				integralTest,
				enclosed,
				At(real_order_ring.LessEqMulLeft, b, rightSum, midSum),
				real_exp_log.ExpZero))
		upper := a.Have(
			"above: b·log Z(n, b) is at most b times the left-end sum, at most the integral plus b·log 2",
			"b * log(«Z»(n, b)) ≤ real_integral(λx:real. log(&1 + exp(-x)), &0, b * &n) + b * log(&2)",
			ByArith(
				positive,
				Scaled(b, logPartition),
				shifted,
				integralTest,
				enclosed,
				At(
					real_order_ring.LessEqMulLeft,
					b,
					midSum,
					a.TermAs[Real]("log(&2) + Σ_{i<n} log(&1 + exp(-(b * &(i + 1))))"))))
		a.Show(
			"both bounds",
			By(lower, upper))
	}),
})}
