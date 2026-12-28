package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RankStep — a count L that starts at 0 and grows by E(k) from k to k + 1
// places every level m below c·L(N) in exactly one step: one k with
// c·L(k) ≤ m < c·(L(k) + E(k)). The step exists by induction on N, the last
// k whose count does not exceed the level; it is unique because a count never
// decreases, so a later step starts at or above the end of an earlier one.
var RankStep = rankStepThm{family.Add(registry.ProofEntry{
	Name: "RankStep",
	Key:  "prop_bc2821d3f94f80e",
	Build: family.Sections(Statement{
		Binders: "∀L E:(num → num). ∀c m N:num.",
		Hypotheses: []string{
			"L(0) = 0",
			"∀i:num. L(i + 1) = L(i) + E(i)",
			"m < c * L(N)",
		},
		Conclusion: "∃!k:num. c * L(k) ≤ m ∧ m < c * (L(k) + E(k))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		monotone := ctx.Lemma(Statement{
			Binders:    "∀L E:(num → num). ∀k d:num.",
			Hypotheses: []string{"∀i:num. L(i + 1) = L(i) + E(i)"},
			Conclusion: "L(k) ≤ L(k + d)",
		}, func(a *Argument, L, E *Arrow[Nat, Nat], k *Expr[Nat]) {
			a.Induct("d")
			a.Base(
				"L(k) ≤ L(k + 0)",
				ByArith())
			a.Step(
				"one more step adds E(k + d)",
				func(b *Argument, previous Fact) {
					steps := b.Assume()
					b.Show(
						"L(k + d + 1) is L(k + d) + E(k + d)",
						ByArith(steps, steps.At(b.TermAs[Nat]("k + d")), previous))
				})
		})
		reached := ctx.Lemma(Statement{
			Binders: "∀L E:(num → num). ∀c m N:num.",
			Hypotheses: []string{
				"L(0) = 0",
				"∀i:num. L(i + 1) = L(i) + E(i)",
				"m < c * L(N)",
			},
			Conclusion: "∃k:num. c * L(k) ≤ m ∧ m < c * (L(k) + E(k))",
		}, func(a *Argument, L, E *Arrow[Nat, Nat], c, m *Expr[Nat]) {
			a.Induct("N")
			a.Base(
				"m < c · L(0) = 0 is impossible",
				ByArith())
			a.Step(
				"the level lies below the count at N, or in the step from N",
				func(b *Argument, previous Fact) {
					parts := b.Conjuncts(
						b.Assume(),
						"L(0) is 0",
						"L steps by E",
						"m is below c·L(N + 1)")
					b.Cases(b.TermAs[Bool]("m < c * L(N)"))
					b.When(
						"below c·L(N) the earlier step serves",
						func(d *Argument, below Fact) {
							d.Show(
								"by induction",
								By(parts[0], parts[1], below, previous))
						})
					b.Otherwise(
						"at or above c·L(N) the step is N itself",
						func(d *Argument, above Fact) {
							d.Take(d.TermAs[Nat]("N"))
							d.Show(
								"c·L(N) ≤ m < c·L(N + 1) = c·(L(N) + E(N))",
								ByArith(above, parts[1].At(d.TermAs[Nat]("N")), parts[2]))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L, E *Arrow[Nat, Nat],
			c, m, N *Expr[Nat],
			start, steps, level Fact,
		) {
			k, inStep := a.UnpackAs[Nat](a.Have(
				"the level falls in some step",
				"∃k:num. c * L(k) ≤ m ∧ m < c * (L(k) + E(k))",
				By(start, steps, level, reached)))
			a.Take(k)
			a.Show(
				"the step k, and no other",
				SplitConj(
					Case(
						"the level falls in step k",
						By(inStep)),
					Case(
						"a second step would overlap the first",
						Derive(func(b *Argument) {
							l := b.FixAs[Nat]("l")
							other := b.Assume()
							before := b.Have(
								"if l is earlier, its end L(l + 1) is at most L(k)",
								"l < k ⇒ L(l + 1) ≤ L(k)",
								Derive(func(d *Argument) {
									earlier := d.Assume()
									d.Show(
										"L is monotone",
										ByArith(earlier, steps, At(monotone, L, E, d.TermAs[Nat]("l + 1"), d.TermAs[Nat]("k - (l + 1)"))))
								}))
							notBefore := b.Have(
								"l is not earlier than k",
								"¬(l < k)",
								ByArith(
									steps.At(l),
									before,
									inStep,
									other,
									nat_order.LessEqMulMono.At(c, b.TermAs[Nat]("L(l + 1)"), b.TermAs[Nat]("L(k)"))))
							after := b.Have(
								"if k is earlier, its end L(k + 1) is at most L(l)",
								"k < l ⇒ L(k + 1) ≤ L(l)",
								Derive(func(d *Argument) {
									earlier := d.Assume()
									d.Show(
										"L is monotone",
										ByArith(earlier, steps, At(monotone, L, E, d.TermAs[Nat]("k + 1"), d.TermAs[Nat]("l - (k + 1)"))))
								}))
							b.Show(
								"k is not earlier than l either",
								ByArith(
									notBefore,
									steps.At(k),
									after,
									inStep,
									other,
									nat_order.LessEqMulMono.At(c, b.TermAs[Nat]("L(k + 1)"), b.TermAs[Nat]("L(l)"))))
						})),
				))
		})
	}),
})}
