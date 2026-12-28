package real_order_field

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineFanActiveLine identifies the open mesh interval on which a line
// strictly dominates zero and all its rivals. The adjacent lines determine
// both endpoints and give two further bounds under any common majorant.
var AffineFanActiveLine = affineFanActiveLineThm{family.Add(registry.ProofEntry{
	Name: "AffineFanActiveLine",
	Key:  "prop_90edfb0e5651cebc",
	Build: family.Theorem(Statement{
		Binders: "∀m s j:num. ∀g ρ x:real.",
		Hypotheses: []string{
			"&0 < g",
			"&0 < ρ",
			"j < s",
		},
		Conclusion: "(&0 < «line»(j, x) ∧ (∀i:num. i < s + 1 ∧ i ≠ j ⇒ «line»(i, x) < «line»(j, x)) ⇔ " +
			"    «r»(j) < x ∧ x < «r»(j + 1)) ∧ " +
			"(∀y:real. " +
			"    &0 ≤ y ∧ (∀i:num. i < s + 1 ⇒ «line»(i, x) ≤ y) ⇒ " +
			"    «line»(j, x) ≤ y ∧ " +
			"    «line»(j, x) + g * («r»(j) - x) ≤ y ∧ " +
			"    «line»(j, x) + g * (x - «r»(j + 1)) ≤ y)",
		Abbrev: Abbrev{
			{Name: "r", Text: "λj:num. &(m + j) * ρ"},
			{Name: "line", Text: "λj:num. λv:real. &(j + 1) * g * v - &(j + 1) * &(2 * m + j) * g * ρ / &2"},
			{Name: "crossing", Text: "λi:num. ρ * (&2 * &m + &i + &j + &1) / &2"},
		},
	},
		func(a *Argument, m, s, j *Expr[Nat], g, ρ, x *Expr[Real], rise, spacing, interior Fact) {
			next := a.Have(
				"The next line gains at rate g from the right endpoint",
				"«line»(j, x) + g * (x - «r»(j + 1)) = «line»(j + 1, x)",
				ByArith())
			previous := a.Have(
				"The previous line gains at rate g going left from the left endpoint",
				"j ≠ 0 ⇒ «line»(j, x) + g * («r»(j) - x) = «line»(j - 1, x)",
				Derive(func(a *Argument) {
					nonzero := a.Assume()
					successor := a.Have(
						"The index has a predecessor",
						"j - 1 + 1 = j",
						ByArith(nonzero))
					pred := a.Have(
						"The predecessor is one unit lower in real coordinates",
						"&(j - 1) = &j - &1",
						ByArith(successor))
					a.Show(
						"Use the preceding slope and intercept",
						ByArith(pred))
				}))
			baseline := a.Have(
				"The first line meets zero at its left endpoint",
				"j = 0 ⇒ «line»(j, x) + g * («r»(j) - x) = &0",
				ByArith())

			before, after := a.TermAs[Nat]("j - 1"), a.TermAs[Nat]("j + 1")
			active := Derive(func(a *Argument) {
				a.Iff()
				a.Forward(
					"Strict dominance forces both neighboring differences to be negative",
					func(a *Argument, winner Fact) {
						wins := a.Conjuncts(
							winner,
							"The line is positive",
							"Every other line is lower")
						left := a.Have(
							"The left neighbor lies below the active line",
							"g * («r»(j) - x) < &0",
							Derive(func(a *Argument) {
								a.Cases(a.TermAs[Bool]("j = 0"))
								a.When(
									"The neighbor is zero",
									func(a *Argument, first Fact) {
										a.Show(
											"Use positivity",
											ByArith(first, wins[0], baseline))
									})
								a.Otherwise(
									"The preceding index competes",
									func(a *Argument, nonzero Fact) {
										a.Show(
											"Use strict dominance",
											ByArith(nonzero, interior, previous, wins[1].At(before)))
									})
							}))
						right := a.Have(
							"The next index competes even when it is the final guard",
							"g * (x - «r»(j + 1)) < &0",
							ByArith(interior, next, wins[1].At(after)))
						a.Show(
							"Cancel the positive slope increment",
							ByArith(rise, right, left))
					})
				a.Backward(
					"Inside the interval every competing line lies strictly below",
					func(a *Argument, inside Fact) {
						positive := Derive(func(a *Argument) {
							gain := a.Have(
								"The gain since the left endpoint is positive",
								"&0 < g * (x - «r»(j))",
								ByArith(rise, inside))
							offset := a.Have(
								"The intercept correction at that endpoint is nonnegative",
								"&0 ≤ &j * g * ρ",
								ByArith(rise, spacing))
							count := a.Have(
								"There is at least one slope increment",
								"&0 < &(j + 1)",
								ByArith())
							a.Show(
								"The line is positive beyond its left endpoint",
								ByArith(offset, count, gain))
						})
						dominance := Derive(func(a *Argument) {
							a.FixAs[Nat]("i")
							rival := a.Assume()
							difference := a.Have(
								"Factor the difference at the crossing",
								"«line»(j, x) - «line»(i, x) = (&j - &i) * g * (x - «crossing»(i))",
								ByArith())
							a.Cases(a.TermAs[Bool]("i < j"))
							a.When(
								"A shallower rival has already crossed",
								func(a *Argument, earlier Fact) {
									gap := a.Have(
										"The indices differ by at least one",
										"&i + &1 ≤ &j",
										ByArith(earlier))
									past := a.Have(
										"The crossing is behind x",
										"«crossing»(i) < x",
										ByArith(gap, spacing, inside))
									steeper := a.Have(
										"The active slope is larger",
										"&0 < (&j - &i) * g",
										ByArith(gap, rise))
									a.Show(
										"Both factors are positive",
										ByArith(difference, steeper, past))
								})
							a.Otherwise(
								"A steeper rival has yet to cross",
								func(a *Argument, notEarlier Fact) {
									later := a.Have(
										"Distinctness puts the rival at least one index ahead",
										"j + 1 ≤ i",
										ByArith(notEarlier, rival))
									gap := a.Have(
										"The gap persists in real coordinates",
										"&j + &1 ≤ &i",
										ByArith(later))
									ahead := a.Have(
										"The crossing is ahead of x",
										"x < «crossing»(i)",
										ByArith(gap, spacing, inside))
									shallower := a.Have(
										"The active slope is smaller",
										"(&j - &i) * g < &0",
										ByArith(gap, rise))
									a.Show(
										"Both factors are negative",
										ByArith(difference, ahead, shallower))
								})
						})
						a.Show(
							"Compare with zero and with each rival",
							SplitConj(Case(
								"Above zero",
								positive), Case(
								"Above every other line",
								dominance)))
					})
			})
			bounds := Derive(func(a *Argument) {
				a.FixAs[Real]("y")
				upper := a.Conjuncts(
					a.Assume(),
					"Zero lies below the bound",
					"Every line lies below the bound")
				a.Show(
					"Use the three adjacent indices, with zero preceding the first line",
					ByArith(
						interior,
						next,
						upper[0],
						previous,
						baseline,
						upper[1].At(j),
						upper[1].At(before),
						upper[1].At(after)))
			})
			a.Show(
				"Read the envelope from its neighboring lines",
				SplitConj(Case(
					"The interval of strict dominance",
					active), Case(
					"Bounds from a common majorant",
					bounds)))
		}),
})}
