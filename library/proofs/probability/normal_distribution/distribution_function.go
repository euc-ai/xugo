// distribution_function.go — the standard distribution function Φ. Its
// increments are integrals of the standard density, so it is differentiable
// with derivative φ; it is nondecreasing with values in ⟦0, 1⟧; Φ(−t) = 1 − Φ(t),
// and it tends to 1 at +∞ and to 0 at −∞. The normal law of mean m and
// variance v gives the ray up to t the mass Φ((t − m)/√v) and the points beyond
// c the mass Φ((m − c)/√v), and measures converging weakly to the standard law
// have distribution functions converging to Φ.

package normal_distribution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/probability/probability_space"
	"github.com/euc-ai/xugo/library/proofs/probability/weak_convergence"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardNormalCdfIntegral — Φ(b) − Φ(a) is the integral of the standard
// normal density from a to b. The ray {y | y ≤ b} is the ray {y | y ≤ a}
// together with the points beyond a, which are the window ⟦a, b⟧ less its left
// end; the standard normal gives that end no mass and the window the integral
// of its density, and the masses are finite, the distribution being a
// probability.
var StandardNormalCdfIntegral = standardNormalCdfIntegralThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfIntegral",
	Key:  "prop_5a76c49a348952fe",
	Build: family.Theorem(Statement{
		Binders: "∀a b:real.",
		Hypotheses: []string{
			"a ≤ b",
		},
		Conclusion: "standard_normal_cdf(b) - standard_normal_cdf(a) = " +
			"real_integral(normal_density(&0, &1), a, b)",
	}, func(arg *Argument, a, b *Expr[Real], ordered Fact) {
		line := arg.TermAs[Set[Real]]("𝕌")
		borel := arg.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		standard := arg.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(&0, &1)")
		zero, one := arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")
		density := arg.TermAs[Fun[Real, Real]]("normal_density(&0, &1)")
		integral := arg.TermAs[Real]("real_integral(normal_density(&0, &1), a, b)")
		belowA := arg.TermAs[Set[Real]]("{y:real | y ≤ a}")
		window := arg.TermAs[Set[Real]]("⟦a, b⟧")
		probability := arg.Have(
			"the standard normal distribution is a probability on the Borel sets",
			"probability_on(𝕌, borel_sets(real_topology), normal_distribution(&0, &1))",
			By(NormalDistributionProbability.At(zero, one)))
		measure := arg.Have(
			"so it is a measure there",
			"measure_on(𝕌, borel_sets(real_topology), normal_distribution(&0, &1))",
			By(probability, probability_space.ProbabilityOnDef.At(line, borel, standard)))
		nested := arg.Have(
			"the ray up to a lies in the ray up to b",
			"{y:real | y ≤ a} ⊆ {y:real | y ≤ b}",
			Simp(Fwd(set_basic.SubsetDef)),
			ByArith(ordered))
		rays := arg.Have(
			"the ray up to b carries the mass of the ray up to a and of the points beyond a",
			"normal_distribution(&0, &1, {y:real | y ≤ b}) = "+
				"normal_distribution(&0, &1, {y:real | y ≤ a}) + "+
				"normal_distribution(&0, &1, {y:real | y ≤ b} ∖ {y:real | y ≤ a})",
			By(
				measure,
				nested,
				borel_function.RaysBorel.At(a),
				borel_function.RaysBorel.At(b),
				measure_space.MeasureAddDiff.At(
					line, borel, standard, belowA, arg.TermAs[Set[Real]]("{y:real | y ≤ b}"))))
		point := arg.Have(
			"the point a is the window from a to itself",
			"{a} = ⟦a, a⟧",
			Simp(Fwd(set_basic.Extension)),
			arg.ForEach(func(x *Expr[Real]) Action {
				return ByArith(real_topology.ClosedIntervalMembership.At(x, a, a), set_basic.InSing.At(x, a))
			}))
		end := arg.Have(
			"so it is a Borel set, and it lies in ⟦a, b⟧",
			"{a} ∈ borel_sets(real_topology) ∧ {a} ⊆ ⟦a, b⟧",
			By(
				point,
				ordered,
				borel_function.ClosedIntervalBorel.At(a, a),
				set_order.SingSubset.At(window, a),
				real_topology.ClosedIntervalMembership.At(a, a, b),
				real_order_ring.LessEqRefl))
		windowSplit := arg.Have(
			"the window carries the mass of its left end and of the rest",
			"normal_distribution(&0, &1, ⟦a, b⟧) = "+
				"normal_distribution(&0, &1, {a}) + normal_distribution(&0, &1, ⟦a, b⟧ ∖ {a})",
			By(
				measure,
				end,
				borel_function.ClosedIntervalBorel.At(a, b),
				measure_space.MeasureAddDiff.At(line, borel, standard, arg.TermAs[Set[Real]]("{a}"), window)))
		beyond := arg.Have(
			"the points beyond a up to b are the window less its left end",
			"{y:real | y ≤ b} ∖ {y:real | y ≤ a} = ⟦a, b⟧ ∖ {a}",
			Simp(
				Fwd(set_basic.Extension),
				Fwd(set_basic.InDiff),
				Fwd(real_topology.ClosedIntervalMembership),
				Fwd(set_basic.InSing)),
			arg.ForEach(func(_ *Expr[Real]) Action { return ByArith() }))
		rest := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
			"normal_distribution(&0, &1, ⟦a, b⟧ ∖ {a})")
		mass := arg.Have(
			"the end has no mass and the window the integral of the density, "+
				"so the ray up to b carries the ray up to a and that integral",
			"normal_distribution(&0, &1, {y:real | y ≤ b}) = "+
				"normal_distribution(&0, &1, {y:real | y ≤ a}) + "+
				"extended_of_real(real_integral(normal_density(&0, &1), a, b))",
			By(
				rays,
				windowSplit,
				beyond,
				ordered,
				NormalDistributionNoAtom.At(zero, one, a),
				NormalDistributionIntervalMass.At(zero, one, a, b),
				extended_nonneg_real.AddComm.At(
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&0)"), rest),
				extended_nonneg_real.AddZero.At(rest)))
		nonnegative := arg.Have(
			"the integral of the nonnegative continuous density is nonnegative",
			"&0 ≤ real_integral(normal_density(&0, &1), a, b)",
			By(
				ordered,
				At(NormalDensityNonneg, zero, one),
				NormalDensityContinuous.At(zero, one, window),
				real_integral.ContinuousHasIntegral.At(density, a, b),
				real_integral.RiemannIntegralNonneg.At(density, a, b, integral)))
		arg.Show(
			"both masses are finite, so Φ(b) − Φ(a) is the integral",
			Simp(Fwd(StandardNormalCdfDef)),
			ByArith(
				mass,
				nonnegative,
				probability,
				borel_function.RaysBorel.At(a),
				probability_space.ProbabilityEventFinite.At(line, borel, standard, belowA),
				extended_nonneg_real.OfRealNotInfinity.At(integral),
				extended_nonneg_real.ToRealAdd.At(
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
						"normal_distribution(&0, &1, {y:real | y ≤ a})"),
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
						"extended_of_real(real_integral(normal_density(&0, &1), a, b))")),
				extended_nonneg_real.ToRealOfReal.At(integral)))
	}),
})}

// StandardNormalCdfDerivative — the standard normal distribution function is
// differentiable at every point, its derivative there the standard normal
// density. Within 1 of t, Φ is the constant Φ(t − 1) plus F, the integral of
// the density from t − 1; the density is continuous, so by the fundamental
// theorem of calculus F has derivative φ(t) at t, and a derivative reads a
// function only near its point.
var StandardNormalCdfDerivative = standardNormalCdfDerivativeThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfDerivative",
	Key:  "prop_7ebffd20a5b375",
	Build: family.Theorem(Statement{
		Binders:    "∀t:real.",
		Conclusion: "real_derivative_at(standard_normal_cdf, t, normal_density(&0, &1, t))",
		Abbrev: Abbrev{
			{Name: "F", Text: "real_integral(normal_density(&0, &1), t - &1)"},
		},
	}, func(a *Argument, t *Expr[Real]) {
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		left, right := a.TermAs[Real]("t - &1"), a.TermAs[Real]("t + &1")
		window := a.TermAs[Set[Real]]("⟦t - &1, t + &1⟧")
		density := a.TermAs[Fun[Real, Real]]("normal_density(&0, &1)")
		agree := a.Have(
			"within 1 of t a point x lies right of t − 1, so Φ(x) is Φ(t − 1) plus F(x)",
			"∀x:real. |x - t| < &1 ⇒ standard_normal_cdf(x) = standard_normal_cdf(t - &1) + «F»(x)",
			a.ForEach(func(x *Expr[Real]) Action {
				return ByArith(StandardNormalCdfIntegral.At(left, x))
			}))
		integral := a.Have(
			"φ is continuous on ⟦t − 1, t + 1⟧, whose interior holds t, so F has derivative φ(t) at t",
			"real_derivative_at(«F», t, normal_density(&0, &1, t))",
			ByArith(
				NormalDensityContinuous.At(zero, one, window),
				real_integral.IntegralDerivative.At(density, left, right, t)))
		sum := a.Have(
			"the constant Φ(t − 1) has derivative 0, so adding it to F leaves the derivative φ(t)",
			"real_derivative_at(λx:real. standard_normal_cdf(t - &1) + «F»(x), t, normal_density(&0, &1, t))",
			ByArith(
				integral,
				real_derivative.DerivativeConst.At(a.TermAs[Real]("standard_normal_cdf(t - &1)"), t),
				real_derivative.DerivativeAdd.At(
					a.TermAs[Fun[Real, Real]]("λx:real. standard_normal_cdf(t - &1)"),
					a.TermAs[Fun[Real, Real]]("«F»"),
					t,
					zero,
					a.TermAs[Real]("normal_density(&0, &1, t)"))))
		a.Show(
			"Φ agrees with Φ(t − 1) + F within 1 of t, so it has the same derivative at t",
			By(agree, sum, real_derivative.DerivativeLocal))
	}),
})}

// StandardNormalCdfMono — the standard normal distribution function is
// nondecreasing: for a ≤ b the ray up to a lies in the ray up to b, so its mass
// is no larger, and both masses are finite.
var StandardNormalCdfMono = standardNormalCdfMonoThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfMono",
	Key:  "prop_a85e8de2a08aaaac",
	Build: family.Theorem(Statement{
		Binders: "∀a b:real.",
		Hypotheses: []string{
			"a ≤ b",
		},
		Conclusion: "standard_normal_cdf(a) ≤ standard_normal_cdf(b)",
	}, func(arg *Argument, a, b *Expr[Real], ordered Fact) {
		line := arg.TermAs[Set[Real]]("𝕌")
		borel := arg.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		standard := arg.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("normal_distribution(&0, &1)")
		belowA, belowB :=
			arg.TermAs[Set[Real]]("{y:real | y ≤ a}"), arg.TermAs[Set[Real]]("{y:real | y ≤ b}")
		nested := arg.Have(
			"the ray up to a lies in the ray up to b",
			"{y:real | y ≤ a} ⊆ {y:real | y ≤ b}",
			Simp(Fwd(set_basic.SubsetDef)),
			ByArith(ordered))
		arg.Show(
			"so its mass is no larger, and both masses are finite",
			Simp(Fwd(StandardNormalCdfDef)),
			By(
				nested,
				NormalDistributionProbability.At(arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")),
				probability_space.ProbabilityOnDef.At(line, borel, standard),
				borel_function.RaysBorel.At(a),
				borel_function.RaysBorel.At(b),
				measure_space.MeasureMono.At(line, borel, standard, belowA, belowB),
				probability_space.ProbabilityEventFinite.At(line, borel, standard, belowA),
				probability_space.ProbabilityEventFinite.At(line, borel, standard, belowB),
				extended_nonneg_real.OfRealLe.At(
					arg.TermAs[Real]("extended_to_real(normal_distribution(&0, &1, {y:real | y ≤ a}))"),
					arg.TermAs[Real]("extended_to_real(normal_distribution(&0, &1, {y:real | y ≤ b}))")),
				extended_nonneg_real.ToRealNonneg.At(
					arg.TermAs[ExtendedNonnegReal]("normal_distribution(&0, &1, {y:real | y ≤ b})"))))
	}),
})}

// StandardNormalUpperRay — the standard normal mass beyond a point is 1 less
// the distribution function there: the points beyond s are those off the ray
// up to s, whose mass is Φ(s), and the two masses are finite and add up to 1.
var StandardNormalUpperRay = standardNormalUpperRayThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalUpperRay",
	Key:  "prop_938a20c175319df6",
	Build: family.Theorem("∀s:real. "+
		"    extended_to_real(normal_distribution(&0, &1, {y:real | s < y})) = &1 - standard_normal_cdf(s)",
		func(a *Argument, s *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			standard := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
				"normal_distribution(&0, &1)")
			zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			ray, beyond := a.TermAs[Set[Real]]("{y:real | y ≤ s}"), a.TermAs[Set[Real]]("{y:real | s < y}")
			rest := a.Have(
				"the points beyond s are those off the ray up to s",
				"𝕌 ∖ {y:real | y ≤ s} = {y:real | s < y}",
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InDiff), Fwd(set_basic.InUniv)),
				a.ForEach(func(_ *Expr[Real]) Action { return ByArith() }))
			a.Show(
				"the two masses are finite and add up to 1, and Φ(s) is the mass of the ray",
				ByArith(
					rest,
					NormalDistributionProbability.At(zero, one),
					borel_function.RaysBorel.At(s),
					probability_space.ProbabilityBounds.At(line, borel, standard, ray),
					probability_space.ProbabilityEventFinite.At(line, borel, standard, ray),
					probability_space.ProbabilityEventFinite.At(line, borel, standard, beyond),
					extended_nonneg_real.ToRealAdd.At(
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("normal_distribution(&0, &1, {y:real | s < y})"),
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("normal_distribution(&0, &1, {y:real | y ≤ s})")),
					extended_nonneg_real.ToRealOfReal.At(one),
					StandardNormalCdfDef.At(s)))
		}),
})}

// StandardNormalCdfBounds — the standard normal distribution function takes
// its values in ⟦0, 1⟧: Φ(t) is the real value of a mass, so it is not
// negative, and 1 − Φ(t) is the real value of the mass beyond t, which is not
// negative either.
var StandardNormalCdfBounds = standardNormalCdfBoundsThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfBounds",
	Key:  "prop_8db8211095f3eee2",
	Build: family.Theorem("∀t:real. &0 ≤ standard_normal_cdf(t) ∧ standard_normal_cdf(t) ≤ &1",
		func(a *Argument, t *Expr[Real]) {
			a.Show(
				"Φ(t) and 1 − Φ(t), the mass beyond t, are real values of masses",
				ByArith(
					StandardNormalCdfDef.At(t),
					StandardNormalUpperRay.At(t),
					extended_nonneg_real.ToRealNonneg.At(
						a.TermAs[ExtendedNonnegReal]("normal_distribution(&0, &1, {y:real | y ≤ t})")),
					extended_nonneg_real.ToRealNonneg.At(
						a.TermAs[ExtendedNonnegReal]("normal_distribution(&0, &1, {y:real | t < y})"))))
		}),
})}

// cdfTendsToOneAlongShifts — Φ(t + n) tends to 1 as n grows: the rays
// {y | y ≤ t + n} increase to the line, which the standard normal distribution
// gives mass 1.
var cdfTendsToOneAlongShifts = cdfTendsToOneAlongShiftsThm{family.Add(registry.ProofEntry{
	Name: "cdfTendsToOneAlongShifts",
	Key:  "prop_778d0cbe62804a8d",
	Build: family.Theorem("∀t:real. (λn:num. standard_normal_cdf(t + &n)) ⟶ &1",
		func(a *Argument, t *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			standard := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("normal_distribution(&0, &1)")
			below := a.Have(
				"every point lies at or below t + n for some n",
				"∀x:real. ∃n:num. x ≤ t + &n",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					n, above := b.UnpackAs[Nat](real_archimedean.ExistsNumAbove.At(b.TermAs[Real]("x - t")), "n")
					b.Take(n)
					b.Show(
						"x − t ≤ n puts x at or below t + n",
						ByArith(above))
				}))
			exhausting := a.Have(
				"so the rays exhaust the line",
				"⋃image(λn:num. {y:real | y ≤ t + &n}, 𝕌) = 𝕌",
				BySets(below))
			increasing := a.Have(
				"and they increase with n",
				"∀n:num. {y:real | y ≤ t + &n} ⊆ {y:real | y ≤ t + &(n + 1)}",
				Simp(Fwd(set_basic.SubsetDef)),
				ByArith())
			a.Show(
				"Φ(t + n) is the mass of the ray up to t + n, and a probability is continuous from below",
				Simp(Fwd(StandardNormalCdfDef)),
				By(
					increasing,
					exhausting,
					NormalDistributionProbability.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1")),
					borel_function.RaysBorel,
					probability_space.ProbabilityContinuousFromBelow.At(
						line,
						borel,
						standard,
						a.TermAs[Fun2[Nat, Real, Bool]]("λn:num. {y:real | y ≤ t + &n}"))))
		}),
})}

// cdfTendsToZeroAlongShifts — Φ(t − n) tends to 0 as n grows: Φ(s) is 1 less
// the mass of the points beyond s, and the rays {y | t − n < y} increase to the
// line, so their masses tend to 1.
var cdfTendsToZeroAlongShifts = cdfTendsToZeroAlongShiftsThm{family.Add(registry.ProofEntry{
	Name: "cdfTendsToZeroAlongShifts",
	Key:  "prop_bfe8fccc16717623",
	Build: family.Theorem("∀t:real. (λn:num. standard_normal_cdf(t - &n)) ⟶ &0",
		func(a *Argument, t *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			standard := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("normal_distribution(&0, &1)")
			one := a.TermAs[Real]("&1")
			above := a.Have(
				"every point lies beyond t − n for some n",
				"∀x:real. ∃n:num. t - &n < x",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					n, below := b.UnpackAs[Nat](
						real_archimedean.ExistsNumStrictlyAbove.At(b.TermAs[Real]("t - x")), "n")
					b.Take(n)
					b.Show(
						"t − x < n puts x beyond t − n",
						ByArith(below))
				}))
			exhausting := a.Have(
				"so the rays beyond t − n exhaust the line",
				"⋃image(λn:num. {y:real | t - &n < y}, 𝕌) = 𝕌",
				BySets(above))
			increasing := a.Have(
				"and they increase with n",
				"∀n:num. {y:real | t - &n < y} ⊆ {y:real | t - &(n + 1) < y}",
				Simp(Fwd(set_basic.SubsetDef)),
				ByArith())
			beyondMasses := a.Have(
				"so their masses tend to 1, a probability being continuous from below",
				"(λn:num. extended_to_real(normal_distribution(&0, &1, {y:real | t - &n < y}))) ⟶ &1",
				By(
					increasing,
					exhausting,
					NormalDistributionProbability.At(a.TermAs[Real]("&0"), one),
					borel_function.RaysBorel,
					probability_space.ProbabilityContinuousFromBelow.At(
						line,
						borel,
						standard,
						a.TermAs[Fun2[Nat, Real, Bool]]("λn:num. {y:real | t - &n < y}"))))
			complements := a.Simplified(beyondMasses, Fwd(StandardNormalUpperRay))
			a.Show(
				"and Φ(t − n), 1 less that mass, tends to 1 − 1 = 0",
				ByArith(
					complements,
					real_sequences.LimitConst.At(one),
					real_sequences.LimitSub.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. &1"),
						a.TermAs[Fun[Nat, Real]]("λn:num. &1 - standard_normal_cdf(t - &n)"),
						one,
						one)))
		}),
})}

// StandardNormalCdfReflect — the standard normal distribution function at −t is
// 1 less its value at t: the mass below −t is the mass above t. The density is
// even, so substituting x = −y shows that the windows ⟦−t − n, −t⟧ and
// ⟦t, t + n⟧ carry one mass, and Φ(t + n) + Φ(−t − n) is Φ(−t) + Φ(t) for every
// n. As n grows the first term tends to 1 and the second to 0, so the constant
// Φ(−t) + Φ(t) is 1.
var StandardNormalCdfReflect = standardNormalCdfReflectThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfReflect",
	Key:  "prop_af1779cf4640d5e8",
	Build: family.Theorem("∀t:real. standard_normal_cdf(-t) = &1 - standard_normal_cdf(t)",
		func(a *Argument, t *Expr[Real]) {
			zero, one, minusOne := a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), a.TermAs[Real]("-&1")
			negated := a.TermAs[Real]("-t")
			density := a.TermAs[Fun[Real, Real]]("normal_density(&0, &1)")
			reflected := a.Have(
				"the density is even, so φ(0 + (−1)·y)·(−1) is −φ(y)",
				"(λy:real. normal_density(&0, &1, &0 + -&1 * y) * -&1) = "+
					"(λy:real. -&1 * normal_density(&0, &1, y))",
				Funext(),
				a.ForEach(func(y *Expr[Real]) Action { return ByArith(NormalDensityEven.At(one, y)) }))
			constant := a.Have(
				"Φ(t + n) + Φ(−t − n) does not depend on n",
				"∀n:num. "+
					"    standard_normal_cdf(t + &n) + standard_normal_cdf(-t - &n) = "+
					"    standard_normal_cdf(-t) + standard_normal_cdf(t)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					upper, lower := b.TermAs[Real]("t + &n"), b.TermAs[Real]("-t - &n")
					right, left := b.TermAs[Set[Real]]("⟦t, t + &n⟧"), b.TermAs[Set[Real]]("⟦-t - &n, -t⟧")
					ordered := b.Have(
						"both windows are ordered",
						"t ≤ t + &n ∧ -t - &n ≤ -t",
						ByArith())
					same := b.Have(
						"φ being even, the windows ⟦−t − n, −t⟧ and ⟦t, t + n⟧ carry one integral",
						"real_integral(normal_density(&0, &1), -t - &n, -t) = "+
							"real_integral(normal_density(&0, &1), t, t + &n)",
						CalcEq(
							Leg(
								b.TermAs[Real]("-real_integral(normal_density(&0, &1), -t, -t - &n)"),
								"reversing the bounds negates the integral",
								ByArith(
									NormalDensityContinuous.At(zero, one, left),
									real_integral.ContinuousHasIntegral.At(density, lower, negated),
									real_integral.IntegralReverse.At(
										density, lower, negated, b.TermAs[Real]("real_integral(normal_density(&0, &1), -t - &n, -t)")))),
							Leg(
								b.TermAs[Real]("-real_integral(λy:real. normal_density(&0, &1, &0 + -&1 * y) * -&1, t, t + &n)"),
								"the substitution x = p + q·y at p = 0, q = −1 carries ⟦t, t + n⟧ to "+
									"the window from −t to −t − n, and the integrand to φ(0 + (−1)·y)·(−1)",
								ByArith(
									NormalDensityContinuous.At(zero, one, left),
									real_integral.RiemannIntegralAffineChange.At(density, lower, negated, zero, minusOne, t, upper))),
							Leg(
								b.TermAs[Real]("-real_integral(λy:real. -&1 * normal_density(&0, &1, y), t, t + &n)"),
								"φ being even, that integrand is −φ(y)",
								By(reflected)),
							FinalLeg(
								"the factor −1 comes out of the integral",
								ByArith(
									NormalDensityContinuous.At(zero, one, right),
									real_integral.ContinuousHasIntegral.At(density, t, upper),
									real_integral.RiemannIntegralScale.At(
										density, t, upper, b.TermAs[Real]("real_integral(normal_density(&0, &1), t, t + &n)"), minusOne)))))
					b.Show(
						"Φ(t + n) − Φ(t) and Φ(−t) − Φ(−t − n) are those integrals",
						ByArith(
							same,
							ordered,
							StandardNormalCdfIntegral.At(lower, negated),
							StandardNormalCdfIntegral.At(t, upper)))
				}))
			sums := a.Have(
				"Φ(t + n) tends to 1 and Φ(−t − n) to 0, so their sum tends to 1 + 0",
				"(λn:num. standard_normal_cdf(t + &n) + standard_normal_cdf(-t - &n)) ⟶ &1 + &0",
				By(
					cdfTendsToOneAlongShifts.At(t),
					cdfTendsToZeroAlongShifts.At(negated),
					real_sequences.LimitAdd.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(t + &n)"),
						a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(-t - &n)"),
						one,
						zero)))
			value := a.TermAs[Real]("standard_normal_cdf(-t) + standard_normal_cdf(t)")
			steady := a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(-t) + standard_normal_cdf(t)")
			limit := a.TermAs[Real]("&1 + &0")
			a.Show(
				"the sums are the constant Φ(−t) + Φ(t), whose only limit is itself, so it is 1",
				ByArith(
					constant,
					sums,
					real_sequences.LimitConst.At(value),
					real_sequences.LimitEventuallyEqual.At(
						a.TermAs[Fun[Nat, Real]]("λn:num. standard_normal_cdf(t + &n) + standard_normal_cdf(-t - &n)"),
						steady,
						limit,
						a.TermAs[Nat]("0")),
					real_sequences.LimitUnique.At(steady, value, limit)))
		}),
})}

// StandardNormalCdfLimits — the standard normal distribution function tends to
// 1 at +∞ and to 0 at −∞. Given ε > 0, Φ(n) is within ε of 1, and Φ(−n) within
// ε of 0, for every natural n past some N, by its limits along n and −n. Φ is
// nondecreasing with values in ⟦0, 1⟧, so past N it lies between Φ(N) and 1,
// and below −N between 0 and Φ(−N).
var StandardNormalCdfLimits = standardNormalCdfLimitsThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalCdfLimits",
	Key:  "prop_8a4aa7663743116d",
	Build: family.Theorem("standard_normal_cdf ⟶ &1 (at +∞) ∧ standard_normal_cdf ⟶ &0 (at -∞)",
		func(a *Argument) {
			zero := a.TermAs[Real]("&0")
			a.Show(
				"Φ is squeezed to 1 past large naturals and to 0 below their negatives",
				SplitConj(
					Case(
						"past N, Φ lies between Φ(N) and 1, and Φ(N) is within ε of 1",
						Unfold(real_function_limits.RealLimitAtPosInfinityDef),
						Derive(func(b *Argument) {
							eps := b.FixAs[Real]("ε")
							positive := b.Assume()
							rising := b.Unfolded(cdfTendsToOneAlongShifts.At(zero), real_sequences.RealConvergesToDef)
							N, near := b.ObtainAs[Nat](
								"Φ(0 + n) tends to 1, so past some N it is within ε of 1",
								"∃N:num. ∀n:num. N ≤ n ⇒ |standard_normal_cdf(&0 + &n) - &1| < ε",
								By(rising.At(eps), positive))
							b.Take(b.TermAs[Real]("&N"))
							x := b.FixAs[Real]("x")
							beyond := b.Assume()
							b.Show(
								"Φ(N) ≤ Φ(x) ≤ 1, so Φ(x) is within ε of 1",
								ByArith(
									near.At(N),
									beyond,
									StandardNormalCdfMono.At(b.TermAs[Real]("&0 + &N"), x),
									StandardNormalCdfBounds.At(x)))
						})),
					Case(
						"below −N, Φ lies between 0 and Φ(−N), and Φ(−N) is within ε of 0",
						Unfold(real_function_limits.RealLimitAtNegInfinityDef),
						Derive(func(b *Argument) {
							eps := b.FixAs[Real]("ε")
							positive := b.Assume()
							falling := b.Unfolded(cdfTendsToZeroAlongShifts.At(zero), real_sequences.RealConvergesToDef)
							N, near := b.ObtainAs[Nat](
								"Φ(0 − n) tends to 0, so past some N it is within ε of 0",
								"∃N:num. ∀n:num. N ≤ n ⇒ |standard_normal_cdf(&0 - &n) - &0| < ε",
								By(falling.At(eps), positive))
							b.Take(b.TermAs[Real]("-&N"))
							x := b.FixAs[Real]("x")
							below := b.Assume()
							b.Show(
								"0 ≤ Φ(x) ≤ Φ(−N), so Φ(x) is within ε of 0",
								ByArith(
									near.At(N),
									below,
									StandardNormalCdfMono.At(x, b.TermAs[Real]("&0 - &N")),
									StandardNormalCdfBounds.At(x)))
						}))))
		}),
})}

// NormalDistributionLowerTail — the distribution function of a normal law of
// positive variance is Φ read in standard deviations: the mass at or below t is
// Φ at s = (t − m)/√v. The mass is the expectation of the indicator of the ray
// up to t; under the standard law, read through y ↦ m + √v·y, that indicator is
// the indicator of the ray up to s, √v being positive, whose mass is Φ(s).
var NormalDistributionLowerTail = normalDistributionLowerTailThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionLowerTail",
	Key:  "prop_468a2f7b913cc08",
	Build: family.Theorem(Statement{
		Binders: "∀m v t:real.",
		Hypotheses: []string{
			"&0 < v",
		},
		Conclusion: "extended_to_real(normal_distribution(m, v, {z:real | z ≤ t})) = " +
			"standard_normal_cdf((t - m) / real_sqrt(v))",
		Abbrev: Abbrev{
			{Name: "s", Text: "(t - m) / real_sqrt(v)"},
		},
	}, func(a *Argument, m, v, t *Expr[Real], vPositive Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		law := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(m, v)")
		standard := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(&0, &1)")
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		s, difference, root :=
			a.TermAs[Real]("«s»"), a.TermAs[Real]("t - m"), a.TermAs[Real]("real_sqrt(v)")
		belowT, belowS :=
			a.TermAs[Set[Real]]("{z:real | z ≤ t}"), a.TermAs[Set[Real]]("{y:real | y ≤ «s»}")
		indicator := a.TermAs[Fun[Real, Real]]("λx:real. COND(x ∈ {z:real | z ≤ t}, &1, &0)")
		pulled := a.Have(
			"√v being positive, m + √v·y lies at or below t exactly when y lies at or below s",
			"(λy:real. COND(m + real_sqrt(v) * y ∈ {z:real | z ≤ t}, &1, &0)) = "+
				"(λy:real. COND(y ∈ {y:real | y ≤ «s»}, &1, &0))",
			Funext(),
			a.ForEach(func(y *Expr[Real]) Action {
				return ByArith(
					vPositive,
					real_sqrt.SqrtPos.At(v),
					real_order_field.LessEqDivMulLeft.At(y, difference, root))
			}))
		a.Show(
			"the mass up to t is the standard mass up to s, which is Φ(s)",
			CalcEq(
				Leg(
					a.TermAs[Real](
						"expectation(𝕌, "+
							"    borel_sets(real_topology), "+
							"    normal_distribution(m, v), "+
							"    λx:real. COND(x ∈ {z:real | z ≤ t}, &1, &0))"),
					"the mass of the ray up to t is the expectation of its indicator",
					ByArith(
						vPositive,
						NormalDistributionProbability.At(m, v),
						borel_function.RaysBorel.At(t),
						probability_space.ExpectationIndicator.At(line, borel, law, belowT, one))),
				Leg(
					a.TermAs[Real](
						"expectation(𝕌, "+
							"    borel_sets(real_topology), "+
							"    normal_distribution(&0, &1), "+
							"    λy:real. COND(m + real_sqrt(v) * y ∈ {z:real | z ≤ t}, &1, &0))"),
					"the normal law is the standard one carried by y ↦ m + √v·y, and the indicator is Borel",
					By(
						vPositive,
						borel_function.LineBorelSigmaAlgebra,
						borel_function.RaysBorel.At(t),
						measurable_function.RealMeasurableIndicator.At(line, borel, belowT, one),
						NormalDistributionAffine.At(m, v, indicator))),
				Leg(
					a.TermAs[Real](
						"expectation(𝕌, "+
							"    borel_sets(real_topology), "+
							"    normal_distribution(&0, &1), "+
							"    λy:real. COND(y ∈ {y:real | y ≤ «s»}, &1, &0))"),
					"read through that map, the indicator is the indicator of the ray up to s",
					By(pulled)),
				Leg(
					a.TermAs[Real]("extended_to_real(normal_distribution(&0, &1, {y:real | y ≤ «s»}))"),
					"whose expectation is the standard mass of the ray up to s",
					ByArith(
						NormalDistributionProbability.At(zero, one),
						borel_function.RaysBorel.At(s),
						probability_space.ExpectationIndicator.At(line, borel, standard, belowS, one))),
				FinalLeg(
					"which is Φ(s)",
					By(StandardNormalCdfDef.At(s)))))
	}),
})}

// NormalDistributionUpperTail — the mass a normal law of positive variance puts
// beyond c is the standard distribution function at the number of standard
// deviations by which its mean exceeds c. The points beyond c are those off the
// ray up to c, whose mass is Φ(s) at s = (c − m)/√v; the two masses are finite
// and add up to 1, and 1 − Φ(s) = Φ(−s).
var NormalDistributionUpperTail = normalDistributionUpperTailThm{family.Add(registry.ProofEntry{
	Name: "NormalDistributionUpperTail",
	Key:  "prop_a2bebe3da29d9a3",
	Build: family.Theorem(Statement{
		Binders: "∀m v c:real.",
		Hypotheses: []string{
			"&0 < v",
		},
		Conclusion: "extended_to_real(normal_distribution(m, v, {z:real | c < z})) = " +
			"standard_normal_cdf((m - c) / real_sqrt(v))",
		Abbrev: Abbrev{
			{Name: "s", Text: "(c - m) / real_sqrt(v)"},
		},
	}, func(a *Argument, m, v, c *Expr[Real], vPositive Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		law := a.TermAs[Fun[Set[Real], extended_nonneg_real.ExtendedNonnegReal]](
			"normal_distribution(m, v)")
		one := a.TermAs[Real]("&1")
		ray, beyond := a.TermAs[Set[Real]]("{z:real | z ≤ c}"), a.TermAs[Set[Real]]("{z:real | c < z}")
		rest := a.Have(
			"the points beyond c are those off the ray up to c",
			"𝕌 ∖ {z:real | z ≤ c} = {z:real | c < z}",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InDiff), Fwd(set_basic.InUniv)),
			a.ForEach(func(_ *Expr[Real]) Action { return ByArith() }))
		a.Show(
			"the mass beyond c is 1 less the mass up to c, which is Φ(s), and 1 − Φ(s) = Φ(−s)",
			CalcEq(
				Leg(
					a.TermAs[Real]("&1 - standard_normal_cdf(«s»)"),
					"the two masses are finite and add up to 1, the mass up to c being Φ(s)",
					ByArith(
						rest,
						vPositive,
						NormalDistributionProbability.At(m, v),
						borel_function.RaysBorel.At(c),
						probability_space.ProbabilityBounds.At(line, borel, law, ray),
						probability_space.ProbabilityEventFinite.At(line, borel, law, ray),
						probability_space.ProbabilityEventFinite.At(line, borel, law, beyond),
						extended_nonneg_real.ToRealAdd.At(
							a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("normal_distribution(m, v, {z:real | c < z})"),
							a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("normal_distribution(m, v, {z:real | z ≤ c})")),
						extended_nonneg_real.ToRealOfReal.At(one),
						NormalDistributionLowerTail.At(m, v, c))),
				FinalLeg(
					"Φ(−s) = 1 − Φ(s), and −s = (m − c)/√v",
					ByArith(StandardNormalCdfReflect.At(a.TermAs[Real]("«s»"))))))
	}),
})}

// StandardNormalDistributionFunctionLimit — measures converging weakly to the
// standard normal distribution have distribution functions converging to Φ at
// every point. Weak convergence carries the masses of {y | y ≤ t} across at
// every t the limit gives no mass, the standard normal gives no point mass, and
// its mass of {y | y ≤ t} is Φ(t).
var StandardNormalDistributionFunctionLimit = standardNormalDistributionFunctionLimitThm{family.Add(registry.ProofEntry{
	Name: "StandardNormalDistributionFunctionLimit",
	Key:  "prop_427a7de981bdb7e6",
	Build: family.Theorem(Statement{
		Binders: "∀ν:(num → set(real) → extended_nonneg_real). ∀t:real.",
		Hypotheses: []string{
			"weakly_converges(real_topology, ν, normal_distribution(&0, &1))",
		},
		Conclusion: "(λn:num. extended_to_real(ν(n, {y:real | y ≤ t}))) ⟶ standard_normal_cdf(t)",
	}, func(
		a *Argument,
		ν *Arrow2[Nat, Set[Real], extended_nonneg_real.ExtendedNonnegReal],
		t *Expr[Real],
		weak Fact,
	) {
		a.Show(
			"Φ(t) is the limit's mass of {y | y ≤ t}, and weak convergence "+
				"carries those masses across, the limit giving t no mass",
			Simp(Fwd(StandardNormalCdfDef)),
			By(
				weak,
				NormalDistributionNoAtom.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), t),
				weak_convergence.WeakConvergenceDistributionFunction))
	}),
})}
