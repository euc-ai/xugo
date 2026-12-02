package lebesgue_riemann

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

// ArctanIntegral — the integral of 1/(1 + t²) over the line is π. The
// arctangent is a primitive of the weight 1/(1 + t²), and it is odd, so
// by Newton–Leibniz the integral over ⟦−n, n⟧ is arctan n − arctan(−n) =
// 2·arctan n, which tends to 2·π/2 = π. The weight is nonnegative and
// continuous, the quotient of 1 by the continuous 1 + t², which never
// vanishes, so the integrals over the centered windows give its Lebesgue
// integral.
var ArctanIntegral = arctanIntegralThm{family.Add(registry.ProofEntry{
	Name: "ArctanIntegral",
	Key:  "prop_8dba91cd8a44e7c3",
	Build: family.Theorem(Statement{
		Conclusion: "lebesgue_integrable(λt:real. &1 / (&1 + t ^ 2)) ∧ " +
			"lebesgue_integral(λt:real. &1 / (&1 + t ^ 2)) = pi",
		Abbrev: Abbrev{
			{Name: "weight", Text: "λt:real. &1 / (&1 + t ^ 2)"},
		},
	},
		func(a *Argument) {
			weight := a.TermAs[Fun[Real, Real]]("«weight»")
			nonnegative := a.Have(
				"the weight is nonnegative",
				"∀x:real. &0 ≤ «weight»(x)",
				ByArith())
			continuous := a.Have(
				"the weight is continuous on every set: 1 + t², the "+
					"constant 1 plus t² = t·t, is continuous and never vanishes",
				"∀S:set(real). real_continuous_on(S, «weight»)",
				a.ForEach(func(S *Expr[Set[Real]]) Action {
					one := a.TermAs[Fun[Real, Real]]("λt:real. &1")
					identity := a.TermAs[Fun[Real, Real]]("λt:real. t")
					return ByArith(
						real_pow.PowTwo,
						real_continuous.ContinuousOnId.At(S),
						real_continuous.ContinuousOnMul.At(identity, identity, S),
						real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&1"), S),
						real_continuous.ContinuousOnAdd.At(one, a.TermAs[Fun[Real, Real]]("λt:real. t ^ 2"), S),
						real_continuous.ContinuousOnDiv.At(one, a.TermAs[Fun[Real, Real]]("λt:real. &1 + t ^ 2"), S))
				}))
			primitive := a.Have(
				"the arctangent has derivative 1/(1 + x²), the weight",
				"∀x:real. real_derivative_at(arctan, x, «weight»(x))",
				a.ForEach(func(x *Expr[Real]) Action {
					return ByArith(real_inverse_trigonometry.ArctanDerivative.At(x))
				}))
			windows := a.Have(
				"the integral over ⟦−n, n⟧ is 2·arctan n",
				"∀n:num. real_integral(«weight», -&n, &n) = &2 * arctan(&n)",
				Derive(func(d *Argument) {
					n := d.FixAs[Nat]("n")
					window := d.TermAs[Set[Real]]("⟦-&n, &n⟧")
					arctan := d.TermAs[Fun[Real, Real]]("arctan")
					left, right := d.TermAs[Real]("-&n"), d.TermAs[Real]("&n")
					newtonLeibniz := d.Have(
						"the window ⟦−n, n⟧ is ordered (−n ≤ n), and arctan, continuous "+
							"on it with derivative the weight inside it, is a primitive there",
						"real_has_integral(«weight», -&n, &n, arctan(&n) - arctan(-&n))",
						ByArith(
							continuous.At(window),
							primitive,
							real_order_ring.NumNonneg.At(n),
							real_derivative.DerivativeContinuousOn.At(arctan, weight, window),
							real_integral.NewtonLeibnizContinuous.At(arctan, weight, left, right)))
					d.Show(
						"and arctan is odd, so arctan n − arctan(−n) = 2·arctan n",
						ByArith(
							newtonLeibniz,
							real_inverse_trigonometry.ArctanNeg.At(right),
							real_integral.HasIntegralValue.At(weight, left, right, d.TermAs[Real]("arctan(&n) - arctan(-&n)"))))
				}))
			limit := a.Have(
				"so the window integrals, 2·arctan n, tend to 2·π/2 = π",
				"(λn:num. real_integral(«weight», -&n, &n)) ⟶ pi",
				ByArith(
					windows,
					real_inverse_trigonometry.ArctanTendsToHalfPi,
					real_sequences.LimitScale.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. arctan(&n)"), a.TermAs[Real]("pi / &2"), a.TermAs[Real]("&2"))))
			a.Show(
				"a nonnegative continuous weight whose centered window integrals tend to π has Lebesgue integral π",
				By(
					nonnegative,
					continuous.At(a.TermAs[Set[Real]]("𝕌")),
					limit,
					LebesgueIntegralByCenteredWindows.At(weight, a.TermAs[Real]("pi")),
					lebesgue_integral.LebesgueHasIntegralIff.At(weight, a.TermAs[Real]("pi"))))
		}),
})}

// ArctanIntegralScale — a multiple c/(1 + t²) of the weight is integrable on
// the line for the Lebesgue measure, with integral c·π: the weight's
// integral π (ArctanIntegral) read at the measure, and the factor c taken
// out of the integral.
var ArctanIntegralScale = arctanIntegralScaleThm{family.Add(registry.ProofEntry{
	Name: "ArctanIntegralScale",
	Key:  "prop_6460e7cb28926fbf",
	Build: family.Theorem(Statement{
		Binders: "∀c:real.",
		Conclusion: "real_integrable(𝕌, " +
			"    «lebesgueSets», " +
			"    lebesgue_outer_measure, " +
			"    λt:real. c * «weight»(t)) ∧ " +
			"measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, λt:real. c * «weight»(t)) = c * π",
		Abbrev: Abbrev{
			{Name: "weight", Text: "λt:real. &1 / (&1 + t ^ 2)"},
		},
	}, func(a *Argument, c *Expr[Real]) {
		line := a.TermAs[Set[Real]]("𝕌")
		sets := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		lebesgue := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"lebesgue_outer_measure")
		weight := a.TermAs[Fun[Real, Real]]("«weight»")
		a.Show(
			"the weight has integral π for the Lebesgue measure, and the factor c comes out of the integral",
			By(
				ArctanIntegral,
				lebesgue_measure.LebesgueMeasureOn,
				lebesgue_integral.LebesgueHasIntegralIff.At(weight, a.TermAs[Real]("π")),
				measure_integral.IntegrableScale.At(line, sets, lebesgue, weight, c),
				measure_integral.IntegralScale.At(line, sets, lebesgue, weight, c)))
	}),
})}
