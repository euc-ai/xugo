package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// LogMeshSum approximates the logarithmic length of a positive band
// by reciprocal differences on a subdivision of the given scale. Each weighted
// difference bounds the next logarithmic increment, leaving only the two ends.
var LogMeshSum = logMeshSumThm{family.Add(registry.ProofEntry{
	Name: "LogMeshSum",
	Key:  "prop_5eae19a4d8457449",
	Build: family.Sections(Statement{
		Binders: "∀l u d e:real.",
		Hypotheses: []string{
			"&0 < l",
			"l < u",
			"&0 < d",
			"&0 < e",
		},
		Conclusion: "∃q m s:num. " +
			"    0 < q ∧ " +
			"    0 < s ∧ " +
			"    «step»(q) < e ∧ " +
			"    l + «step»(q) ≤ «r»(q, m, 0) ∧ " +
			"    «r»(q, m, s) + «step»(q) ≤ u ∧ " +
			"    log(u / l) - e ≤ Σ_{j<s} «r»(q, m, j) * (&1 / «r»(q, m, j) - &1 / «r»(q, m, j + 1))",
		Abbrev: Abbrev{
			{Name: "limit", Text: "min(e, min((u - l) / &5, e * l / &4))"},
			{Name: "step", Text: "λq:num. d / &q"},
			{Name: "r", Text: "λq m j:num. &(m + j) * «step»(q)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			logIncrement := ctx.Lemma(Statement{
				Binders: "∀x y:real.",
				Hypotheses: []string{
					"&0 < x",
					"&0 < y",
				},
				Conclusion: "log(y) - log(x) ≤ (y - x) / x",
			},
				func(a *Argument, x, y *Expr[Real], positive Fact) {
					ratio := a.Have(
						"The ratio is positive",
						"&0 < y / x",
						ByArith(positive))
					a.Show(
						"Apply the exponential tangent at the logarithm of the ratio",
						ByArith(
							ratio,
							positive,
							ExpTangent.At(a.TermAs[Real]("log(y / x)")),
							ExpLog.At(a.TermAs[Real]("y / x")),
							LogDiv.At(y, x)))
				})

			shiftedSum := ctx.Lemma(Statement{
				Binders: "∀f:(num → real). ∀h:real. ∀s:num.",
				Hypotheses: []string{
					"∀j:num. &0 < f(j) ∧ f(j + 1) = f(j) + h",
				},
				Conclusion: "log(f(s + 1)) - log(f(0 + 1)) ≤ Σ_{j<s} f(j) * (&1 / f(j) - &1 / f(j + 1))",
			},
				func(a *Argument, f *Arrow[Nat, Real], h *Expr[Real], s *Expr[Nat], grid Fact) {
					covers := a.Have(
						"Each weighted difference covers the following logarithmic increment",
						"∀j:num. log(f(j + 1 + 1)) - log(f(j + 1)) ≤ f(j) * (&1 / f(j) - &1 / f(j + 1))",
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							next := a.TermAs[Nat]("j + 1")
							gain := a.Have(
								"The weight leaves the step divided by the right endpoint",
								"f(j) * (&1 / f(j) - &1 / f(j + 1)) = h / f(j + 1)",
								ByArith(grid.At(j), grid.At(next)))
							a.Show(
								"This is the relative increase across the next interval",
								ByArith(
									grid.At(next),
									grid.At(a.TermAs[Nat]("j + 1 + 1")),
									gain,
									At(logIncrement, f.Apply(next), a.TermAs[Real]("f(j + 1 + 1)"))))
						}))
					a.Show(
						"Sum the inequalities and telescope the shifted logarithms",
						By(
							covers,
							num_segment.FiniteBelowStrict.At(s),
							real_sum.Monotone.At(a.TermAs[Set[Nat]]("{j:num | j < s}"),
								a.TermAs[Fun[Nat, Real]]("λj:num. log(f(j + 1 + 1)) - log(f(j + 1))"),
								a.TermAs[Fun[Nat, Real]]("λj:num. f(j) * (&1 / f(j) - &1 / f(j + 1))")),
							real_sum.TelescopeBelow.At(a.TermAs[Fun[Nat, Real]]("λj:num. log(f(j + 1))"), s)))
				})

			withEndpoints := ctx.Lemma(Statement{
				Binders: "∀f:(num → real). ∀h l u e:real. ∀s:num.",
				Hypotheses: []string{
					"&0 < h",
					"&0 < l",
					"&0 < u",
					"&4 * h ≤ e * l",
					"f(0 + 1) ≤ l + &3 * h",
					"l ≤ f(s + 1)",
					"u ≤ f(s + 1) + h",
					"∀j:num. &0 < f(j) ∧ f(j + 1) = f(j) + h",
				},
				Conclusion: "log(u / l) - e ≤ Σ_{j<s} f(j) * (&1 / f(j) - &1 / f(j + 1))",
			},
				func(a *Argument, f *Arrow[Nat, Real], h, l, u, e *Expr[Real], s *Expr[Nat],
					stepPos, leftPos, rightPos, budget, start, pastLeft, end, grid Fact) {
					last := a.TermAs[Nat]("s + 1")
					tail := a.Have(
						"At most one step remains at the upper end",
						"log(u) - log(f(s + 1)) ≤ h / l",
						ByArith(
							pastLeft,
							end,
							stepPos,
							leftPos,
							rightPos,
							grid.At(last),
							At(logIncrement, f.Apply(last), u)))
					first := a.TermAs[Nat]("0 + 1")
					head := a.Have(
						"The shift and the lower margin cost at most three steps",
						"log(f(0 + 1)) - log(l) ≤ &3 * h / l",
						ByArith(start, leftPos, grid.At(first), At(logIncrement, l, f.Apply(first))))
					a.Show(
						"The two losses together fit the prescribed error",
						ByArith(grid, budget, tail, head, leftPos, rightPos, At(shiftedSum, f, h, s), LogDiv.At(u, l)))
				})

			floorOnGrid := ctx.Lemma(Statement{
				Binders: "∀x h:real.",
				Hypotheses: []string{
					"&0 < x",
					"&0 < h",
				},
				Conclusion: "∃k:num. &k * h ≤ x ∧ x < &k * h + h",
			},
				func(a *Argument, x, h *Expr[Real], positive Fact) {
					ratio := a.TermAs[Real]("x / h")
					n, upper := a.UnpackAs[Nat](real_archimedean.ExistsNumStrictlyAbove.At(ratio), "n")
					k, floor := a.ObtainAs[Nat](
						"Take the natural floor in units of the step",
						"∃k:num. k < n ∧ &k ≤ x / h ∧ x / h < &k + &1",
						ByArith(upper, positive, real_archimedean.NaturalFloor.At(n, ratio)))
					a.Take(k)
					a.Show(
						"Multiply both bounds by the step",
						ByArith(positive, floor))
				})

			interior := ctx.Lemma(Statement{
				Binders: "∀l u h:real.",
				Hypotheses: []string{
					"&0 < l",
					"&0 < h",
					"&5 * h < u - l",
				},
				Conclusion: "∃m s:num. " +
					"    0 < s ∧ " +
					"    l + h ≤ &m * h ∧ " +
					"    &m * h ≤ l + &2 * h ∧ " +
					"    &(m + s) * h + h ≤ u ∧ " +
					"    u ≤ &(m + s) * h + &2 * h",
			},
				func(a *Argument, l, u, h *Expr[Real], room Fact) {
					_, lower := a.UnpackAs[Nat](GroupPremises(room, At(floorOnGrid, l, h)), "L")
					_, upper := a.ObtainAs[Nat](
						"Locate the upper endpoint on the same grid",
						"∃U:num. &U * h ≤ u ∧ u < &U * h + h",
						ByArith(room, At(floorOnGrid, u, h)))
					gap := a.Have(
						"The two margins leave a nonempty run",
						"L + 3 < U",
						ByArith(lower, upper, room))
					a.Take(a.TermAs[Nat]("L + 2"))
					a.Take(a.TermAs[Nat]("U - (L + 3)"))
					last := a.Have(
						"One step beyond the run lands at the upper floor",
						"L + 2 + (U - (L + 3)) + 1 = U",
						ByArith(gap))
					a.Show(
						"Both margins lie between one and two steps",
						ByArith(gap, last, lower, upper, room))
				})

			return ctx.Theorem(headline, func(a *Argument, l, u, d, e *Expr[Real], band Fact) {
				positive := a.Have(
					"All three upper bounds for the step are positive",
					"&0 < «limit»",
					ByArith(band))
				q, large := a.UnpackAs[Nat](
					GroupPremises(positive, real_archimedean.Archimedean.At(a.TermAs[Real]("«limit»"), d)), "q")
				fine := a.Have(
					"The subdivision fits the band and the logarithmic error",
					"0 < q ∧ &0 < «step»(q) ∧ «step»(q) < e ∧ &5 * «step»(q) < u - l ∧ &4 * «step»(q) ≤ e * l",
					ByArith(large, positive, band))
				h := a.TermAs[Real]("«step»(q)")
				m, s, margins := a.Unpack2As[Nat, Nat](GroupPremises(band, fine, At(interior, l, u, h)), "m", "s")
				a.Take(q)
				a.Take(m)
				a.Take(s)
				grid := a.Have(
					"The selected points form a positive arithmetic progression",
					"∀j:num. &0 < «r»(q, m, j) ∧ «r»(q, m, j + 1) = «r»(q, m, j) + «step»(q)",
					a.ForEach(func(j *Expr[Nat]) Action { return ByArith(band, fine, margins) }))
				a.Show(
					"The shifted sum recovers the logarithmic length within the error",
					ByArith(
						grid,
						band,
						fine,
						margins,
						At(withEndpoints, a.TermAs[Fun[Nat, Real]]("λj:num. «r»(q, m, j)"), h, l, u, e, s)))
			})
		}),
})}
