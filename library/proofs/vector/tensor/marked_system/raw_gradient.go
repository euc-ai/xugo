package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateDepthAverage bounds the loss from averaging unequal depths. Both inputs
// may carry a common offset since it cancels in the difference.
var GateDepthAverage = gateDepthAverageThm{family.Add(registry.ProofEntry{
	Name: "GateDepthAverage",
	Key:  "prop_32bd8f72b468cc71",
	Build: family.Sections(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀a b ε:real.",
		Hypotheses: []string{
			"fst(I₁) ≤ snd(I₁)",
			"fst(I₂) ≤ snd(I₂)",
			"sector_between(I₁, J, I₂)",
			"&1 / &2 - ε ≤ gate_share(I₁, I₂, J)",
			"&1 / &2 - ε ≤ gate_share(I₂, I₁, J)",
		},
		Conclusion: "(a + b) / &2 - ε * |a - b| ≤ gate_equilibrium_depth(I₁, I₂, J, a, b)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			ordered := ctx.Lemma(Statement{
				Binders: "∀I₁ I₂ J:prod(real, real). ∀a b ε:real.",
				Hypotheses: []string{
					"fst(I₁) ≤ snd(I₁)",
					"snd(I₁) < fst(J)",
					"fst(J) ≤ snd(J)",
					"snd(J) < fst(I₂)",
					"fst(I₂) ≤ snd(I₂)",
					"&1 / &2 - ε ≤ gate_share(I₁, I₂, J)",
					"&1 / &2 - ε ≤ gate_share(I₂, I₁, J)",
				},
				Conclusion: "(a + b) / &2 - ε * |a - b| ≤ gate_equilibrium_depth(I₁, I₂, J, a, b) ∧ " +
					"gate_equilibrium_depth(I₂, I₁, J, b, a) = gate_equilibrium_depth(I₁, I₂, J, a, b)",
			},
				func(
					arg *Argument,
					I1, I2, J *Expr[Prod[Real, Real]],
					a, b, ε *Expr[Real],
					left, gap, middle, space, right, first, second Fact,
				) {
					formula := arg.Have(
						"The higher input contributes its least share of the depth difference",
						"gate_equilibrium_depth(I₁, I₂, J, a, b) = "+
							"COND(b ≤ a, b + gate_share(I₁, I₂, J) * (a - b), a + gate_share(I₂, I₁, J) * (b - a)) ∧ "+
							"gate_equilibrium_depth(I₂, I₁, J, b, a) = gate_equilibrium_depth(I₁, I₂, J, a, b)",
						By(left, gap, middle, space, right, term_circuit.GateShareFormula.At(I1, I2, J, a, b)))
					arg.Show(
						"A share shortfall of ε costs at most ε times the absolute difference",
						ByArith(formula, first, second))
				})
			return ctx.Theorem(headline, func(
				arg *Argument,
				I1, I2, J *Expr[Prod[Real, Real]],
				a, b, ε *Expr[Real],
				first, second, between, left, right Fact,
			) {
				orders := arg.Unfolded(between, term_circuit.SectorBetweenDef)
				sum := arg.Have(
					"Exchanging the inputs preserves their sum",
					"b + a = a + b",
					ByArith())
				swap := arg.Have(
					"Exchanging the depths preserves the correction",
					"(b + a) / &2 - ε * |b - a| = (a + b) / &2 - ε * |a - b|",
					By(sum, real_sgn_abs.AbsSubComm.At(b, a)))
				arg.Show(
					"Apply the bound in the order of the sectors",
					ByArith(
						swap,
						orders,
						first,
						second,
						left,
						right,
						At(ordered, I1, I2, J, a, b, ε),
						At(ordered, I2, I1, J, b, a, ε)))
			})
		}),
})}
