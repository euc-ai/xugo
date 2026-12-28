package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// CompositionMinStep propagates the lower bound for a minimum through
// one part of a pair of weak compositions. The two losses when a part
// vanishes are bounded by the same multiple of the respective drops in
// waiting time. The first-arrival equation makes those drops sum to one.
var CompositionMinStep = compositionMinStepThm{family.Add(registry.ProofEntry{
	Name: "CompositionMinStep",
	Key:  "prop_ee33e367c770b615",
	Build: family.Theorem(Statement{
		Binders: "∀n M a b k x y z:real.",
		Hypotheses: []string{
			"&1 ≤ M",
			"M ≤ a",
			"M ≤ b",
			"&0 ≤ k",
			"z ≤ k",
			"x ≤ z",
			"y ≤ z",
			"&2 * z = &1 + x + y",
			"&1 ≤ n",
		},
		Conclusion: "M * z / (n + k) ≤ " +
			"«p»(a) * (M * x / (n + k)) + «q»(a) * (&1 + (M - &1) * («p»(b) * y + «q»(b) * z) / (n + k))",
		Abbrev: Abbrev{
			{Name: "p", Text: "λt:real. (n - &1) / (n - &1 + t)"},
			{Name: "q", Text: "λt:real. t / (n - &1 + t)"},
		},
	},
		func(arg *Argument, n, M, a, b, k, x, y, z *Expr[Real],
			unit, leftTotal, rightTotal, nonnegK, timeBound, dropLeft, dropRight, firstArrival, parts Fact) {
			leftSplit := arg.Have(
				"The first part on the left is either zero or positive",
				"«p»(a) + «q»(a) = &1",
				ByArith(unit, leftTotal, parts))
			rightSplit := arg.Have(
				"The same alternatives exhaust the right row",
				"«p»(b) + «q»(b) = &1",
				ByArith(unit, rightTotal, parts))
			nonneg := arg.Have(
				"The weight of a positive left part is nonnegative",
				"&0 ≤ «q»(a)",
				ByArith(unit, leftTotal, parts))
			leftWeight := arg.Have(
				"Bound the weight of a zero left part using M at most a",
				"«p»(a) * M ≤ «q»(a) * (n - &1)",
				ByArith(unit, leftTotal, parts))
			rightWeight := arg.Have(
				"Bound the right weight using M − 1 ≤ b ≤ n − 1 + b",
				"«p»(b) * (M - &1) ≤ n - &1",
				ByArith(unit, rightTotal, parts))
			leftLoss := arg.Have(
				"A zero left part costs the drop from z to x",
				"«p»(a) * M * (z - x) ≤ «q»(a) * (n - &1) * (z - x)",
				ByArith(leftWeight, dropLeft))
			rightLoss := arg.Have(
				"Only a positive left part exposes the drop from z to y",
				"«q»(a) * «p»(b) * (M - &1) * (z - y) ≤ «q»(a) * (n - &1) * (z - y)",
				Derive(func(arg *Argument) {
					weightedDrop := arg.Have(
						"The weighted drop is nonnegative",
						"&0 ≤ «q»(a) * (z - y)",
						ByArith(nonneg, dropRight))
					arg.Show(
						"Multiply the bound for a zero right part by this drop",
						ByArith(rightWeight, weightedDrop))
				}))
			totalLoss := arg.Have(
				"The two drops sum to one by the first-arrival equation",
				"«p»(a) * M * (z - x) + «q»(a) * «p»(b) * (M - &1) * (z - y) ≤ «q»(a) * (n - &1)",
				ByArith(leftLoss, rightLoss, Scaled(arg.TermAs[Real]("«q»(a) * (n - &1)"), firstArrival)))
			gain := arg.Have(
				"The unit removed from a positive left part covers both losses",
				"«q»(a) * (n - &1) ≤ «q»(a) * (n + k - z)",
				ByArith(nonneg, timeBound))
			comparison := arg.Have(
				"Expand the two alternatives in each row before dividing",
				"M * z ≤ «p»(a) * (M * x) + «q»(a) * (n + k + (M - &1) * («p»(b) * y + «q»(b) * z))",
				ByArith(
					totalLoss,
					gain,
					Scaled(arg.TermAs[Real]("M * z"), leftSplit),
					Scaled(arg.TermAs[Real]("«q»(a) * (M - &1) * z"), rightSplit)))
			arg.Show(
				"Divide by the positive sum of n and k",
				ByArith(parts, nonnegK, comparison))
		}),
})}
