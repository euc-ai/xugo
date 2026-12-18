// mellin_integral.go — the gamma integral ∫₀^∞ t^(s−1)e^(−t) dt on Re s > 0:
// bounds for its integrand, convergence of its cut-offs, its recurrence, and
// its holomorphy.

package gamma_factors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_series"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// MellinIntegrable — on an interval to the right of zero the gamma integrand
// t^(s−1)e^(−t) is integrable, its weight e^(−t) being differentiable.
var MellinIntegrable = mellinIntegrableThm{family.Add(registry.ProofEntry{
	Name: "MellinIntegrable",
	Key:  "prop_30cecb69f396ac8e",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀a b:real.",
		Hypotheses: []string{"&0 < a", "a ≤ b"},
		Conclusion: "complex_has_integral(«mellin», a, b, complex_integral(«mellin», a, b))",
		Abbrev: Abbrev{
			{Name: "mellin", Text: "λt:real. complex_cpow(&t, s - &1) * &exp(-t)"},
		},
	}, func(arg *Argument, s *Expr[Complex], a, b *Expr[Real], positive, ordered Fact) {
		rates := arg.Have(
			"e^(−t) is differentiable on ⟦a, b⟧",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ real_derivative_at(λu:real. exp(-u), t, -exp(-t))",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				d.Assume()
				d.Show(
					"e^(−u) has derivative −e^(−u)",
					By(real_exp_log.ExpNegDerivative.At(t)))
			}))
		arg.Show(
			"t^(s−1) times a differentiable weight",
			By(
				rates,
				positive,
				ordered,
				CpowWeightIntegrable.At(
					arg.TermAs[Complex]("s - &1"),
					arg.TermAs[Fun[Real, Real]]("λu:real. exp(-u)"),
					arg.TermAs[Fun[Real, Real]]("λt:real. -exp(-t)"),
					a,
					b)))
	}),
})}

// MellinIntegrandBound — the gamma integrand t^(s−1)e^(−t) has modulus
// t^(σ−1)e^(−t), which is at most t^(σ−1), and for t ≥ 1 at most
// (2(σ + 1))^(σ+1)·e^(−t/2): there t^(σ−1) ≤ t^(σ+1) ≤ (2(σ + 1))^(σ+1)·e^(t/2).
var MellinIntegrandBound = mellinIntegrandBoundThm{family.Add(registry.ProofEntry{
	Name: "MellinIntegrandBound",
	Key:  "prop_730b858861c8ca3",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀t:real.",
		Hypotheses: []string{"&0 < re(s)", "&0 < t"},
		Conclusion: "|complex_cpow(&t, s - &1) * &exp(-t)| = real_rpow(t, re(s) - &1) * exp(-t) ∧ " +
			"real_rpow(t, re(s) - &1) * exp(-t) ≤ real_rpow(t, re(s) - &1) ∧ " +
			"(&1 ≤ t ⇒ real_rpow(t, re(s) - &1) * exp(-t) ≤ «bound» * exp(-t / &2))",
		Abbrev: Abbrev{
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
		},
	}, func(a *Argument, s *Expr[Complex], t *Expr[Real], rePositive, tPositive Fact) {
		a.Do(SplitConj(
			Case(
				"the modulus is t^(σ−1)e^(−t), and e^(−t) ≤ 1",
				ByArith(
					tPositive,
					rePositive,
					complex_cpow.AbsCpow.At(t, a.TermAs[Complex]("s - &1")),
					complex_field.PartsSub.At(s, a.TermAs[Complex]("complex_of_real(&1)")),
					complex_field.PartsOfReal.At(a.TermAs[Real]("&1")),
					real_exp_log.ExpPositive.At(a.TermAs[Real]("-t")),
					real_exp_log.ExpLessIff.At(a.TermAs[Real]("-t"), a.TermAs[Real]("&0")),
					real_exp_log.ExpZero,
					real_rpow.RpowNonneg.At(t, a.TermAs[Real]("re(s) - &1")))),
			Case(
				"for t ≥ 1, t^(σ−1) ≤ t^(σ+1) ≤ (2(σ + 1))^(σ+1)·e^(t/2)",
				Derive(func(b *Argument) {
					large := b.Assume()
					halves := b.Have(
						"e^(t/2)·e^(−t) = e^(−t/2)",
						"exp(t / &2) * exp(-t) = exp(-t / &2)",
						ByArith(real_exp_log.ExpAdd.At(b.TermAs[Real]("t / &2"), b.TermAs[Real]("-t"))))
					b.Show(
						"multiply by e^(−t)",
						halves.RwRev(),
						ByArith(
							large,
							tPositive,
							rePositive,
							real_rpow.RpowExpDomination.At(b.TermAs[Real]("re(s) + &1"), t),
							real_rpow.RpowLessEqExponent.At(t, b.TermAs[Real]("re(s) - &1"), b.TermAs[Real]("re(s) + &1")),
							real_exp_log.ExpPositive.At(b.TermAs[Real]("-t"))))
				}))))
	}),
})}

// MellinTailBound — a gamma integral over an interval ⟦a, b⟧ containing
// ⟦1/(k + 1), k + 1⟧ is within (k + 1)^(−σ)/σ + 4(2(σ + 1))^(σ+1)/(k + 1) of
// the cut-off integral over ⟦1/(k + 1), k + 1⟧, σ = Re s > 0. The difference
// is the integral over ⟦a, 1/(k + 1)⟧, where the integrand is at most t^(σ−1),
// plus the integral over ⟦k + 1, b⟧, where it is at most
// (2(σ + 1))^(σ+1)·e^(−t/2).
var MellinTailBound = mellinTailBoundThm{family.Add(registry.ProofEntry{
	Name: "MellinTailBound",
	Key:  "prop_b4dfcf85b409eb7b",
	Build: family.Theorem(Statement{
		Binders: "∀s:complex. ∀k:num. ∀a b:real.",
		Hypotheses: []string{
			"&0 < re(s)",
			"&0 < a",
			"a ≤ &1 / &suc(k)",
			"&suc(k) ≤ b",
		},
		Conclusion: "|complex_integral(«mellin», a, b) - gamma_cutoff(s, k)| ≤ " +
			"real_inv(re(s)) * real_rpow(&(k + 1), -re(s)) + &4 * «bound» * real_rpow(&(k + 1), -&1)",
		Abbrev: Abbrev{
			{Name: "mellin", Text: "λt:real. complex_cpow(&t, s - &1) * &exp(-t)"},
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
		},
	}, func(
		arg *Argument,
		s *Expr[Complex],
		k *Expr[Nat],
		a, b *Expr[Real],
		rePositive, aPositive, aBelow, bAbove Fact,
	) {
		σ := arg.TermAs[Real]("re(s)")
		arg.Do(Simp(Fwd(GammaCutoffDef)))
		mellin := arg.TermAs[Fun[Real, Complex]]("«mellin»")
		weight := arg.TermAs[Fun[Real, Real]]("λu:real. exp(-u)")
		rate := arg.TermAs[Fun[Real, Real]]("λt:real. -exp(-t)")
		power := arg.TermAs[Complex]("s - &1")
		inner := arg.TermAs[Real]("&1 / &suc(k)")
		K := arg.TermAs[Real]("&suc(k)")
		positions := arg.Have(
			"0 < 1/(k + 1) ≤ 1 ≤ k + 1, and a ≤ 1/(k + 1) ≤ k + 1 ≤ b",
			"&0 < &1 / &suc(k) ∧ "+
				"&1 / &suc(k) ≤ &1 ∧ "+
				"&0 < &suc(k) ∧ "+
				"&1 ≤ &suc(k) ∧ "+
				"&1 / &suc(k) ≤ &suc(k) ∧ "+
				"&1 / &suc(k) ≤ b ∧ "+
				"a ≤ b",
			ByArith(aBelow, bAbove, aPositive))
		split := arg.Have(
			"the difference is the integral over ⟦a, 1/(k + 1)⟧ plus the integral over ⟦k + 1, b⟧",
			"complex_integral(«mellin», a, b) - complex_integral(«mellin», &1 / &suc(k), &suc(k)) = "+
				"complex_integral(«mellin», a, &1 / &suc(k)) + complex_integral(«mellin», &suc(k), b)",
			ByArith(
				positions,
				aPositive,
				aBelow,
				bAbove,
				real_exp_log.ExpNegDerivative,
				CpowWeightAdditive.At(power, weight, rate, a, inner, b),
				CpowWeightAdditive.At(power, weight, rate, inner, K, b)))
		nearZero := arg.Have(
			"near zero the integrand is at most t^(σ−1)",
			"∀t:real. a ≤ t ∧ t ≤ &1 / &suc(k) ⇒ |«mellin»(t)| ≤ real_rpow(t, re(s) - &1)",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				d.Show(
					"t is positive",
					ByArith(rePositive, aPositive, inside, positions, MellinIntegrandBound.At(s, t)))
			}))
		farOut := arg.Have(
			"beyond k + 1 ≥ 1 it is at most (2(σ + 1))^(σ+1)·e^(−t/2)",
			"∀t:real. &suc(k) ≤ t ∧ t ≤ b ⇒ |«mellin»(t)| ≤ «bound» * exp(-t / &2)",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				d.Show(
					"t ≥ 1",
					ByArith(rePositive, inside, positions, MellinIntegrandBound.At(s, t)))
			}))
		low := arg.Have(
			"so the integral near zero is at most ((k + 1)^(−σ) − a^σ)/σ",
			"|complex_integral(«mellin», a, &1 / &suc(k))| ≤ "+
				"(real_rpow(&1 / &suc(k), re(s)) - real_rpow(a, re(s))) / re(s)",
			By(
				nearZero,
				aBelow,
				aPositive,
				rePositive,
				positions,
				MellinIntegrable.At(s, a, inner),
				path_integral.IntegralBoundByRpow.At(
					mellin,
					σ,
					a,
					inner,
					arg.TermAs[Complex]("complex_integral(«mellin», a, &1 / &suc(k))"))))
		high := arg.Have(
			"and the integral beyond k + 1 at most 2(2(σ + 1))^(σ+1)(e^(−(k+1)/2) − e^(−b/2))",
			"|complex_integral(«mellin», &suc(k), b)| ≤ &2 * «bound» * (exp(-&suc(k) / &2) - exp(-b / &2))",
			ByArith(
				farOut,
				bAbove,
				positions,
				MellinIntegrable.At(s, K, b),
				path_integral.IntegralBoundByHalfExp.At(
					mellin,
					arg.TermAs[Real]("«bound»"),
					K,
					b,
					arg.TermAs[Complex]("complex_integral(«mellin», &suc(k), b)"))))
		powerRate := arg.Have(
			"(1/(k + 1))^σ = (k + 1)^(−σ)",
			"real_rpow(&1 / &suc(k), re(s)) = real_rpow(&(k + 1), -re(s))",
			ByArith(positions, real_rpow.RpowInvBase.At(K, σ), real_rpow.RpowNeg.At(K, σ)))
		tangent := arg.Have(
			"k + 1 ≤ 2e^((k+1)/2), by the tangent bound, e^(−(k+1)/2) "+
				"= 1/e^((k+1)/2), and (k + 1)^(−1) = 1/(k + 1)",
			"&suc(k) ≤ &2 * exp(&suc(k) / &2) ∧ "+
				"exp(-&suc(k) / &2) = real_inv(exp(&suc(k) / &2)) ∧ "+
				"real_rpow(&(k + 1), -&1) = real_inv(&suc(k))",
			ByArith(
				positions,
				real_rpow.RpowNeg.At(K, arg.TermAs[Real]("&1")),
				real_rpow.RpowOneExponent.At(K),
				real_exp_log.ExpTangent.At(arg.TermAs[Real]("&suc(k) / &2")),
				real_exp_log.ExpNeg.At(arg.TermAs[Real]("&suc(k) / &2"))))
		parts := arg.Conjuncts(
			tangent,
			"k + 1 ≤ 2e^((k+1)/2)",
			"e^(−(k+1)/2) = 1/e^((k+1)/2)",
			"(k + 1)^(−1) = 1/(k + 1)")
		expRate := arg.Have(
			"so e^(−(k+1)/2) ≤ 2(k + 1)^(−1)",
			"exp(-&suc(k) / &2) ≤ &2 * real_rpow(&(k + 1), -&1)",
			parts[1].Rw(),
			parts[2].Rw(),
			ByArith(parts[0], positions, real_exp_log.ExpPositive.At(arg.TermAs[Real]("&suc(k) / &2"))))
		arg.Show(
			"the triangle inequality on the two pieces",
			split.Rw(),
			ByArith(
				low,
				high,
				rePositive,
				powerRate,
				expRate,
				complex_abs.AbsTriangle.At(
					arg.TermAs[Complex]("complex_integral(«mellin», a, &1 / &suc(k))"),
					arg.TermAs[Complex]("complex_integral(«mellin», &suc(k), b)")),
				real_rpow.RpowNonneg.At(a, σ),
				real_rpow.RpowNonneg.At(arg.TermAs[Real]("&2 * (re(s) + &1)"), arg.TermAs[Real]("re(s) + &1")),
				real_exp_log.ExpPositive.At(arg.TermAs[Real]("-b / &2"))))
	}),
})}

// MellinIntegralConverges — for Re s = σ > 0 the cut-off gamma integrals
// ∫_{1/(n+1)}^{n+1} t^(s−1)e^(−t) dt converge. For k ≤ m the interval
// ⟦1/(m+1), m+1⟧ contains ⟦1/(k+1), k+1⟧, so by MellinTailBound the m-th
// integral is within (k + 1)^(−σ)/σ + 4(2(σ + 1))^(σ+1)/(k + 1) of the k-th,
// and that bound tends to 0.
var MellinIntegralConverges = mellinIntegralConvergesThm{family.Add(registry.ProofEntry{
	Name: "MellinIntegralConverges",
	Key:  "prop_56d71e6be1a52a70",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "∃L:complex. (λn:num. gamma_cutoff(s, n)) ⟶ L",
		Abbrev: Abbrev{
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
		},
	}, func(arg *Argument, s *Expr[Complex], rePositive Fact) {
		σ := arg.TermAs[Real]("re(s)")
		tail := arg.Have(
			"for k ≤ m the m-th integral is within (k + 1)^(−σ)/σ + 4(2(σ + 1))^(σ+1)/(k + 1) of the k-th",
			Statement{
				Binders:    "∀m k:num.",
				Hypotheses: []string{"k ≤ m"},
				Conclusion: "|gamma_cutoff(s, m) - gamma_cutoff(s, k)| ≤ " +
					"real_inv(re(s)) * real_rpow(&(k + 1), -re(s)) + &4 * «bound» * real_rpow(&(k + 1), -&1)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("m")
				k := b.FixAs[Nat]("k")
				ordered := b.Assume()
				b.Show(
					"⟦1/(m + 1), m + 1⟧ contains ⟦1/(k + 1), k + 1⟧, so the tail bound applies",
					By(
						rePositive,
						GammaCutoffDef.At(s, b.TermAs[Nat]("m")),
						b.Have(
							"0 < 1/(m + 1) ≤ 1/(k + 1) and k + 1 ≤ m + 1",
							"&0 < &1 / &suc(m) ∧ &1 / &suc(m) ≤ &1 / &suc(k) ∧ &suc(k) ≤ &suc(m)",
							ByArith(ordered)),
						MellinTailBound.At(s, k, b.TermAs[Real]("&1 / &suc(m)"), b.TermAs[Real]("&suc(m)"))))
			}))
		arg.Show(
			"the tail bound tends to 0, so the integrals form a Cauchy sequence",
			By(
				tail,
				rePositive,
				real_rpow.PowerRateTendsToZero.At(σ, arg.TermAs[Real]("&4 * «bound»")),
				complex_topology.ConvergentByTailBound.At(
					arg.TermAs[Fun[Nat, Complex]]("λn:num. gamma_cutoff(s, n)"),
					arg.TermAs[Fun[Nat, Real]](
						"λn:num. "+
							"    real_inv(re(s)) * real_rpow(&(n + 1), -re(s)) + &4 * «bound» * real_rpow(&(n + 1), -&1)"))))
	}),
})}

// MellinNonzero — the gamma integral does not vanish on the right half-plane:
// the Euler approximants Γₙ(s) tend to it and keep modulus at least
// δ = 1/(|s|·e^(σ + |s|²)) from n = 1 on, so past the index where they are
// within δ of the limit the reverse triangle inequality keeps the limit away
// from 0.
var MellinNonzero = mellinNonzeroThm{family.Add(registry.ProofEntry{
	Name: "MellinNonzero",
	Key:  "prop_a2d1007082232cca",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "gamma_mellin(s) ≠ &0",
		Abbrev: Abbrev{
			{Name: "δ", Text: "&1 / (|s| * exp(re(s) + |s| ^ 2))"},
		},
	}, func(a *Argument, s *Expr[Complex], rePositive Fact) {
		parts := a.Conjuncts(
			GroupPremises(rePositive, EulerGammaBound.At(s)),
			"the Euler approximants tend to the gamma integral",
			"and from n = 1 on |Γₙ(s)|·|s|·e^(σ + |s|²) is at least 1")
		near := a.Unfolded(parts[0], complex_topology.ComplexConvergesToDef)
		modulus := a.Have(
			"s is not zero, its real part being positive",
			"&0 < |s|",
			ByArith(rePositive, complex_abs.ReLessEqAbs.At(s)))
		exponential := real_exp_log.ExpPositive.At(a.TermAs[Real]("re(s) + |s| ^ 2"))
		_, tail := a.ObtainAs[Nat](
			"from some N on the approximants are within δ of the gamma integral",
			"∃N:num. ∀n:num. N ≤ n ⇒ |gamma_partial(s, n) - gamma_mellin(s)| < «δ»",
			ByArith(near.At(a.TermAs[Real]("«δ»")), modulus, exponential),
			Named("N"))
		next := a.TermAs[Nat]("N + 1")
		approximant := a.TermAs[Complex]("gamma_partial(s, N + 1)")
		limit := a.TermAs[Complex]("gamma_mellin(s)")
		above := a.Have(
			"the approximant at N + 1 has modulus at least δ",
			"«δ» ≤ |gamma_partial(s, N + 1)|",
			ByArith(parts[1].At(next), modulus, exponential))
		away := a.Have(
			"so the gamma integral has positive modulus",
			"&0 < |gamma_mellin(s)|",
			ByArith(above, tail.At(next), complex_abs.AbsTriangleReverse.At(approximant, limit)))
		a.Show(
			"a complex number of positive modulus is not zero",
			By(away, complex_abs.AbsPosIffNonzero.At(limit)))
	}),
})}

// MellinRecurrence — Γ(s + 1) = s·Γ(s) on the right half-plane: the Euler
// approximants at s + 1 are n/(s + n + 1)·s·Γₙ(s) (EulerApproximantShift); the
// factor n/(s + n + 1) is within |s + 1|/(n + 1) of 1, so it tends to 1, and the
// approximants at s and at s + 1 tend to the gamma integral at s and at s + 1.
var MellinRecurrence = mellinRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "MellinRecurrence",
	Key:  "prop_552c01129679c897",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "gamma_mellin(s + &1) = s * gamma_mellin(s)",
	}, func(a *Argument, s *Expr[Complex], rePositive Fact) {
		one := a.TermAs[Complex]("&1")
		shiftedArgument := a.TermAs[Complex]("s + &1")
		shifted := a.Have(
			"s + 1 lies in the right half-plane too",
			"&0 < re(s + &1)",
			ByArith(
				rePositive,
				complex_field.PartsAdd.At(s, one),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&1"))))
		atShifted := a.Have(
			"the approximants at s + 1 tend to the gamma integral there",
			"(λn:num. gamma_partial(s + &1, n)) ⟶ gamma_mellin(s + &1)",
			By(shifted, EulerGammaBound.At(shiftedArgument)))
		atS := a.Have(
			"and those at s to the gamma integral at s",
			"(λn:num. gamma_partial(s, n)) ⟶ gamma_mellin(s)",
			By(rePositive, EulerGammaBound.At(s)))
		shift := a.Have(
			"at every n, Γₙ(s + 1) = n/(s + n + 1)·s·Γₙ(s)",
			"∀n:num. gamma_partial(s + &1, n) = &n / (s + &(n + 1)) * (s * gamma_partial(s, n))",
			a.ForEach(func(n *Expr[Nat]) Action {
				return By(rePositive, EulerApproximantShift.At(s, n))
			}))
		near := a.Have(
			"the factor n/(s + n + 1) is within |s + 1|/(n + 1) of 1",
			"∀n:num. |&n / (s + &(n + 1)) - &1| ≤ |s + &1| * real_rpow(&(n + 1), -&1)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				top := b.TermAs[Complex]("s + &(n + 1)")
				shiftBy := b.TermAs[Complex]("&(n + 1)")
				count := b.TermAs[Real]("&(n + 1)")
				positive := b.Have(
					"n + 1 is positive",
					"&0 < &(n + 1)",
					ByArith())
				nonzero := b.Have(
					"s + n + 1 is not zero, its real part being positive",
					"s + &(n + 1) ≠ &0",
					ByArith(
						rePositive,
						complex_field.PartsAdd.At(s, shiftBy),
						complex_field.PartsOfReal.At(count),
						complex_field.PartsOfReal.At(b.TermAs[Real]("&0"))))
				size := b.Have(
					"|s + n + 1| is at least its real part Re s + n + 1",
					"&(n + 1) ≤ |s + &(n + 1)|",
					ByArith(
						rePositive,
						complex_abs.ReLessEqAbs.At(top),
						complex_field.PartsAdd.At(s, shiftBy),
						complex_field.PartsOfReal.At(count)))
				cast := b.Have(
					"the cast of n + 1 is n + 1",
					"complex_of_real(&(n + 1)) = complex_of_real(&n) + complex_of_real(&1)",
					ByArith(complex_field.OfRealAdd.At(b.TermAs[Real]("&n"), b.TermAs[Real]("&1"))))
				difference := b.Have(
					"n/(s + n + 1) − 1 = −(s + 1)/(s + n + 1)",
					"&n / (s + &(n + 1)) - &1 = -(s + &1) / (s + &(n + 1))",
					ByArith(nonzero, Scaled(b.TermAs[Complex]("complex_inv(s + &(n + 1))"), cast)))
				b.Do(difference.Rw())
				b.Show(
					"divide |s + 1| by |s + n + 1| ≥ n + 1",
					ByArith(
						positive,
						size,
						complex_abs.AbsDiv.At(b.TermAs[Complex]("-(s + &1)"), top),
						complex_abs.AbsNeg.At(shiftedArgument),
						complex_abs.AbsNonneg.At(shiftedArgument),
						real_rpow.RpowNeg.At(count, b.TermAs[Real]("&1")),
						real_rpow.RpowOneExponent.At(count)))
			}))
		powers := a.TermAs[Fun[Nat, Real]]("λn:num. real_rpow(&(n + 1), -&1)")
		majorant := a.Have(
			"|s + 1|/(n + 1) tends to 0",
			"(λn:num. |s + &1| * real_rpow(&(n + 1), -&1)) ⟶ &0",
			ByArith(
				real_rpow.RpowNegTendsToZero.At(a.TermAs[Real]("&1")),
				real_sequences.LimitScale.At(powers, a.TermAs[Real]("&0"), a.TermAs[Real]("|s + &1|"))))
		factor := a.TermAs[Fun[Nat, Complex]]("λn:num. &n / (s + &(n + 1))")
		gap := a.TermAs[Fun[Nat, Complex]]("λn:num. &n / (s + &(n + 1)) - &1")
		small := a.Have(
			"so the factor minus 1 tends to 0",
			"(λn:num. &n / (s + &(n + 1)) - &1) ⟶ complex_of_real(&0)",
			By(
				near,
				majorant,
				complex_topology.LimitSqueezeZero.At(
					gap, a.TermAs[Fun[Nat, Real]]("λn:num. |s + &1| * real_rpow(&(n + 1), -&1)"))))
		zero := a.TermAs[Complex]("&0")
		restored := a.Have(
			"adding 1 back",
			"(λn:num. &n / (s + &(n + 1)) - &1 + &1) ⟶ complex_of_real(&0) + complex_of_real(&1)",
			By(
				small,
				complex_topology.LimitConst.At(one),
				complex_topology.LimitAdd.At(gap, a.TermAs[Fun[Nat, Complex]]("λn:num. &1"), zero, one)))
		cancel := a.Have(
			"z − 1 + 1 = z",
			"∀z:complex. z - &1 + &1 = z",
			a.ForEach(func(z *Expr[Complex]) Action { return ByArith() }))
		toOne := a.Simplified(restored, Fwd(cancel))
		scaled := a.TermAs[Fun[Nat, Complex]]("λn:num. s * gamma_partial(s, n)")
		limit := a.TermAs[Complex]("gamma_mellin(s)")
		times := a.Have(
			"s·Γₙ(s) tends to s·Γ(s)",
			"(λn:num. s * gamma_partial(s, n)) ⟶ s * gamma_mellin(s)",
			By(
				atS,
				complex_topology.LimitConst.At(s),
				complex_topology.LimitMul.At(
					a.TermAs[Fun[Nat, Complex]]("λn:num. s"),
					a.TermAs[Fun[Nat, Complex]]("λn:num. gamma_partial(s, n)"),
					s,
					limit)))
		product := a.Have(
			"so n/(s + n + 1)·s·Γₙ(s) tends to (0 + 1)·s·Γ(s)",
			"(λn:num. &n / (s + &(n + 1)) * (s * gamma_partial(s, n))) ⟶ "+
				"(complex_of_real(&0) + complex_of_real(&1)) * (s * gamma_mellin(s))",
			By(
				toOne,
				times,
				complex_topology.LimitMul.At(
					factor,
					scaled,
					a.TermAs[Complex]("complex_of_real(&0) + complex_of_real(&1)"),
					a.TermAs[Complex]("s * gamma_mellin(s)"))))
		rewritten := a.Simplified(atShifted, Fwd(shift))
		a.Show(
			"a sequence has one limit",
			ByArith(
				complex_topology.LimitUnique.At(
					a.TermAs[Fun[Nat, Complex]]("λn:num. &n / (s + &(n + 1)) * (s * gamma_partial(s, n))"),
					a.TermAs[Complex]("gamma_mellin(s + &1)"),
					a.TermAs[Complex]("(complex_of_real(&0) + complex_of_real(&1)) * (s * gamma_mellin(s))")),
				rewritten,
				product))
	}),
})}

// MellinPieceEntire — over an interval ⟦a, b⟧ to the right of 0 the gamma
// integral ∫_a^b t^(z−1)e^(−t) dt is an entire function of z. Its derivative at
// z is ∫_a^b t^(z−1)·log t·e^(−t) dt: on the interval the integrand's tangent
// remainder at z + h is at most 2e^(|Re(z − 1)|Λ + Λ)·|h|², Λ = |log a| + |log b|
// (complex_cpow.CpowExponentRemainder, |log t| ≤ Λ, e^(−t) ≤ 1), so the integral's remainder
// is at most (b − a) times that.
var MellinPieceEntire = mellinPieceEntireThm{family.Add(registry.ProofEntry{
	Name: "MellinPieceEntire",
	Key:  "prop_16d82bbcf1239340",
	Build: family.Theorem(Statement{
		Binders:    "∀a b:real.",
		Hypotheses: []string{"&0 < a", "a ≤ b"},
		Conclusion: "holomorphic_on(𝕌, «piece»)",
		Abbrev: Abbrev{
			{Name: "piece", Text: "λz:complex. " +
				"    complex_integral(λt:real. complex_cpow(&t, z - &1) * &exp(-t), a, b)"},
			{Name: "moment", Text: "λz:complex. " +
				"    complex_integral(λt:real. complex_cpow(&t, z - &1) * &(log(t) * exp(-t)), a, b)"},
			{Name: "growth", Text: "λz:complex. " +
				"    exp(|re(z - &1)| * (|log(a)| + |log(b)|) + |log(a)| + |log(b)|)"},
			{Name: "difference", Text: "λz h:complex. λt:real. " +
				"    complex_cpow(&t, z + h - &1) * &exp(-t) - " +
				"    complex_cpow(&t, z - &1) * &exp(-t) - " +
				"    h * (complex_cpow(&t, z - &1) * &(log(t) * exp(-t)))"},
			{Name: "tangent", Text: "λz h:complex. λt:real. " +
				"    complex_cpow(&t, z - &1 + h) - " +
				"    complex_cpow(&t, z - &1) - " +
				"    complex_cpow(&t, z - &1) * &log(t) * h"},
		},
	}, func(arg *Argument, a, b *Expr[Real], positive, ordered Fact) {
		weightRate := arg.Have(
			"log t·e^(−t) has derivative e^(−t)/t − log t·e^(−t) on the interval",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"a ≤ t", "t ≤ b"},
				Conclusion: "real_derivative_at(λt:real. log(t) * exp(-t), " +
					"    t, " +
					"    real_inv(t) * exp(-t) + log(t) * -exp(-t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[Real]("t")
				inside := c.Assume()
				c.Show(
					"the product rule, t being positive",
					ByArith(
						inside,
						positive,
						real_exp_log.LogDerivative.At(t),
						real_exp_log.ExpNegDerivative.At(t),
						real_derivative.DerivativeMul.At(
							c.TermAs[Fun[Real, Real]]("real_log"),
							c.TermAs[Fun[Real, Real]]("λu:real. exp(-u)"),
							t,
							c.TermAs[Real]("real_inv(t)"),
							c.TermAs[Real]("-exp(-t)"))))
			}))
		pointwise := arg.Have(
			"at each z the integral has derivative ∫_a^b t^(z−1)·log t·e^(−t) dt",
			"∀z:complex. complex_derivative_at(«piece», z, «moment»(z))",
			Derive(func(c *Argument) {
				z := c.FixAs[Complex]("z")
				power := c.TermAs[Complex]("z - &1")
				integrable := c.Have(
					"the derivative's integrand is integrable, its weight log t·e^(−t) being differentiable",
					"complex_has_integral(λt:real. complex_cpow(&t, z - &1) * &(log(t) * exp(-t)), a, b, «moment»(z))",
					By(
						weightRate,
						positive,
						ordered,
						CpowWeightIntegrable.At(
							power,
							c.TermAs[Fun[Real, Real]]("λt:real. log(t) * exp(-t)"),
							c.TermAs[Fun[Real, Real]]("λt:real. real_inv(t) * exp(-t) + log(t) * -exp(-t)"),
							a,
							b)))
				uniform := c.Have(
					"for |h| < 1/2 the integrand's tangent remainder is at most 2·«growth»(z)·|h|² on the interval",
					Statement{
						Binders:    "∀h:complex.",
						Hypotheses: []string{"|h| < &1 / &2"},
						Conclusion: "∀t:real. a ≤ t ∧ t ≤ b ⇒ |«difference»(z, h, t)| ≤ &2 * «growth»(z) * |h| ^ 2",
					},
					Derive(func(d *Argument) {
						h := d.FixAs[Complex]("h")
						small := d.Assume()
						t := d.FixAs[Real]("t")
						inside := d.Assume()
						logT := d.TermAs[Real]("log(t)")
						inner := d.TermAs[Real]("re(z - &1) * log(t) + |log(t)|")
						positions := d.Have(
							"t and b are positive, and |h| ≤ 1/2",
							"&0 < t ∧ &0 < b ∧ |h| ≤ &1 / &2",
							ByArith(inside, small, positive))
						logBound := d.Have(
							"log a ≤ log t ≤ log b, so |log t| ≤ |log a| + |log b|",
							"|log(t)| ≤ |log(a)| + |log(b)|",
							ByArith(
								inside,
								positive,
								positions,
								real_exp_log.LogLessIff.At(t, a),
								real_exp_log.LogLessIff.At(b, t)))
						exponent := d.Have(
							"Re(z − 1)·log t ≤ |Re(z − 1)|·|log t|",
							"re(z - &1) * log(t) + |log(t)| ≤ |re(z - &1)| * (|log(a)| + |log(b)|) + |log(a)| + |log(b)|",
							ByArith(logBound, real_sgn_abs.AbsMul.At(d.TermAs[Real]("re(z - &1)"), logT)))
						growth := d.Have(
							"so the exponential factor is at most «growth»(z)",
							"exp(re(z - &1) * log(t) + |log(t)|) ≤ «growth»(z)",
							ByArith(
								exponent,
								real_exp_log.ExpLessIff.At(
									d.TermAs[Real]("|re(z - &1)| * (|log(a)| + |log(b)|) + |log(a)| + |log(b)|"), inner)))
						remainder := d.Have(
							"the tangent remainder of t^w at w = z − 1",
							"|«tangent»(z, h, t)| ≤ &2 * exp(re(z - &1) * log(t) + |log(t)|) * |h| ^ 2",
							By(positions, complex_cpow.CpowExponentRemainder.At(t, power, h)))
						bounded := d.Have(
							"which is at most 2·«growth»(z)·|h|²",
							"|«tangent»(z, h, t)| ≤ &2 * «growth»(z) * |h| ^ 2",
							ByArith(
								growth,
								remainder,
								real_exp_log.ExpPositive.At(inner),
								real_order_ring.LessEqMul2.At(
									d.TermAs[Real]("exp(re(z - &1) * log(t) + |log(t)|)"),
									d.TermAs[Real]("«growth»(z)"),
									d.TermAs[Real]("|h| ^ 2"),
									d.TermAs[Real]("|h| ^ 2"))))
						decay := d.Have(
							"e^(−t) ≤ 1 for t ≥ 0",
							"exp(-t) ≤ &1",
							ByArith(
								positions,
								real_exp_log.ExpLessIff.At(d.TermAs[Real]("-t"), d.TermAs[Real]("&0")),
								real_exp_log.ExpZero))
						regroup := d.Have(
							"t^(z + h − 1) = t^((z − 1) + h)",
							"complex_cpow(&t, z + h - &1) = complex_cpow(&t, z - &1 + h)",
							ByArith())
						factored := d.Have(
							"the integrand's remainder is the tangent remainder times e^(−t)",
							"«difference»(z, h, t) = «tangent»(z, h, t) * &exp(-t)",
							ByArith(
								regroup,
								Scaled(
									d.TermAs[Complex]("h * complex_cpow(&t, z - &1)"),
									complex_field.OfRealMul.At(logT, d.TermAs[Real]("exp(-t)")))))
						d.Show(
							"|r·e^(−t)| = |r|·e^(−t) ≤ |r|",
							ByArith(
								factored,
								decay,
								bounded,
								complex_abs.AbsMul.At(d.TermAs[Complex]("«tangent»(z, h, t)"), d.TermAs[Complex]("&exp(-t)")),
								complex_abs.AbsOfReal.At(d.TermAs[Real]("exp(-t)")),
								real_exp_log.ExpPositive.At(d.TermAs[Real]("-t"))))
					}))
				quadratic := c.Have(
					"so the integral's tangent remainder is at most (b − a)·2·«growth»(z)·|h|²",
					Statement{
						Binders:    "∀h:complex.",
						Hypotheses: []string{"|h| < &1 / &2"},
						Conclusion: "|«piece»(z + h) - «piece»(z) - «moment»(z) * h| ≤ " +
							"&2 * «growth»(z) * (b - a) * |h| ^ 2",
					},
					Derive(func(d *Argument) {
						h := d.FixAs[Complex]("h")
						small := d.Assume()
						shifted := d.TermAs[Fun[Real, Complex]]("λt:real. complex_cpow(&t, z + h - &1) * &exp(-t)")
						base := d.TermAs[Fun[Real, Complex]]("λt:real. complex_cpow(&t, z - &1) * &exp(-t)")
						rate := d.TermAs[Fun[Real, Complex]]("λt:real. complex_cpow(&t, z - &1) * &(log(t) * exp(-t))")
						atShifted := d.TermAs[Complex]("«piece»(z + h)")
						atBase := d.TermAs[Complex]("«piece»(z)")
						moment := d.TermAs[Complex]("«moment»(z)")
						integral := d.Have(
							"the integrand's remainder has the integral's remainder as integral",
							"complex_has_integral(«difference»(z, h), a, b, «piece»(z + h) - «piece»(z) - h * «moment»(z))",
							By(
								integrable,
								MellinIntegrable.At(d.TermAs[Complex]("z + h"), a, b),
								MellinIntegrable.At(z, a, b),
								positive,
								ordered,
								path_integral.ComplexHasIntegralSub.At(shifted, base, a, b, atShifted, atBase),
								path_integral.ComplexHasIntegralScale.At(rate, a, b, h, moment),
								path_integral.ComplexHasIntegralSub.At(
									d.TermAs[Fun[Real, Complex]](
										"λt:real. complex_cpow(&t, z + h - &1) * &exp(-t) - complex_cpow(&t, z - &1) * &exp(-t)"),
									d.TermAs[Fun[Real, Complex]]("λt:real. h * (complex_cpow(&t, z - &1) * &(log(t) * exp(-t)))"),
									a,
									b,
									d.TermAs[Complex]("«piece»(z + h) - «piece»(z)"),
									d.TermAs[Complex]("h * «moment»(z)"))))
						d.Show(
							"an integral is at most the length times a bound on its integrand",
							ByArith(
								integral,
								uniform.At(h),
								small,
								path_integral.ComplexHasIntegralBound.At(
									d.TermAs[Fun[Real, Complex]]("«difference»(z, h)"),
									a,
									b,
									d.TermAs[Real]("&2 * «growth»(z) * |h| ^ 2"),
									d.TermAs[Complex]("«piece»(z + h) - «piece»(z) - h * «moment»(z)"))))
					}))
				c.Show(
					"a quadratic tangent remainder gives the derivative",
					By(
						quadratic,
						complex_derivative.DerivativeFromQuadraticRemainder.At(
							c.TermAs[Fun[Complex, Complex]]("«piece»"),
							z,
							c.TermAs[Complex]("«moment»(z)"),
							c.TermAs[Real]("&2 * «growth»(z) * (b - a)"),
							c.TermAs[Real]("&1 / &2"))))
			}))
		arg.Show(
			"so the integral is holomorphic everywhere",
			By(pointwise, complex_derivative.HolomorphicOnDef))
	}),
})}

// MellinDifferenceBound — consecutive cut-off gamma integrals differ by
// O((n + 1)^(−σ−1)), uniformly in s with σ < Re s ≤ τ. The difference is the
// integral over ⟦1/(n + 2), 1/(n + 1)⟧, where the integrand is at most
// t^(σ−1), so at most ((n + 1)^(−σ) − (n + 2)^(−σ))/σ ≤ (n + 1)^(−σ−1), plus the
// integral over ⟦n + 1, n + 2⟧, where it is at most B·e^(−t/2) with
// B = (2(τ + 1))^(τ+1), so at most 2B·e^(−(n+1)/2) ≤ 2B(2(σ + 1))^(σ+1)(n + 1)^(−σ−1).
var MellinDifferenceBound = mellinDifferenceBoundThm{family.Add(registry.ProofEntry{
	Name: "MellinDifferenceBound",
	Key:  "prop_2225d8aaf13afbba",
	Build: family.Theorem(Statement{
		Binders: "∀s:complex. ∀σ τ:real. ∀n:num.",
		Hypotheses: []string{
			"&0 < σ",
			"σ < re(s)",
			"re(s) ≤ τ",
		},
		Conclusion: "|gamma_cutoff(s, n + 1) - gamma_cutoff(s, n)| ≤ " +
			"(&1 + &2 * «bound» * real_rpow(&2 * (σ + &1), σ + &1)) * real_rpow(&(n + 1), -σ - &1)",
		Abbrev: Abbrev{
			{Name: "mellin", Text: "λt:real. complex_cpow(&t, s - &1) * &exp(-t)"},
			{Name: "bound", Text: "real_rpow(&2 * (τ + &1), τ + &1)"},
		},
	}, func(
		arg *Argument,
		s *Expr[Complex],
		σ, τ *Expr[Real],
		n *Expr[Nat],
		positive, above, below Fact,
	) {
		arg.Do(Simp(Fwd(GammaCutoffDef)))
		mellin := arg.TermAs[Fun[Real, Complex]]("«mellin»")
		weight := arg.TermAs[Fun[Real, Real]]("λu:real. exp(-u)")
		rate := arg.TermAs[Fun[Real, Real]]("λt:real. -exp(-t)")
		power := arg.TermAs[Complex]("s - &1")
		outer := arg.TermAs[Real]("&1 / &suc(n + 1)")
		inner := arg.TermAs[Real]("&1 / &suc(n)")
		K := arg.TermAs[Real]("&suc(n)")
		M := arg.TermAs[Real]("&suc(n + 1)")
		B := arg.TermAs[Real]("«bound»")
		positions := arg.Have(
			"0 < 1/(n + 2) ≤ 1/(n + 1) ≤ 1 ≤ n + 1 ≤ n + 2",
			"&0 < &1 / &suc(n + 1) ∧ "+
				"&0 < &1 / &suc(n) ∧ "+
				"&1 / &suc(n + 1) ≤ &1 / &suc(n) ∧ "+
				"&1 / &suc(n) ≤ &suc(n) ∧ "+
				"&1 / &suc(n) ≤ &1 ∧ "+
				"&1 ≤ &suc(n) ∧ "+
				"&suc(n) ≤ &suc(n + 1) ∧ "+
				"&1 / &suc(n) ≤ &suc(n + 1) ∧ "+
				"&0 < &suc(n) ∧ "+
				"&0 ≤ &suc(n) ∧ "+
				"&0 < σ + &1 ∧ "+
				"&0 < re(s) ∧ "+
				"&0 < τ",
			ByArith(positive, above, below))
		split := arg.Have(
			"the difference is the integral over ⟦1/(n + 2), 1/(n + 1)⟧ plus the integral over ⟦n + 1, n + 2⟧",
			"complex_integral(«mellin», &1 / &suc(n + 1), &suc(n + 1)) - "+
				"complex_integral(«mellin», &1 / &suc(n), &suc(n)) = "+
				"complex_integral(«mellin», &1 / &suc(n + 1), &1 / &suc(n)) + "+
				"complex_integral(«mellin», &suc(n), &suc(n + 1))",
			ByArith(
				positions,
				real_exp_log.ExpNegDerivative,
				CpowWeightAdditive.At(power, weight, rate, outer, inner, M),
				CpowWeightAdditive.At(power, weight, rate, inner, K, M)))
		nearZero := arg.Have(
			"below 1 the integrand is at most t^(Re s − 1) ≤ t^(σ−1)",
			"∀t:real. &1 / &suc(n + 1) ≤ t ∧ t ≤ &1 / &suc(n) ⇒ |«mellin»(t)| ≤ real_rpow(t, σ - &1)",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				gap := d.TermAs[Real]("re(s) - σ")
				small := d.Have(
					"t^(Re s − σ) ≤ 1^(Re s − σ) = 1, for 0 < t ≤ 1 and Re s > σ > 0",
					"&0 < re(s) ∧ &0 < t ∧ real_rpow(t, re(s) - σ) ≤ &1",
					ByArith(
						inside,
						positions,
						positive,
						above,
						real_rpow.RpowLessEqBase.At(t, d.TermAs[Real]("&1"), gap),
						real_rpow.RpowOneBase.At(gap)))
				d.Show(
					"t^(Re s − 1) = t^(σ−1)·t^(Re s − σ)",
					ByArith(
						small,
						MellinIntegrandBound.At(s, t),
						real_rpow.RpowAdd.At(t, d.TermAs[Real]("σ - &1"), gap),
						real_rpow.RpowNonneg.At(t, d.TermAs[Real]("σ - &1"))))
			}))
		farOut := arg.Have(
			"beyond 1 it is at most t^(τ−1)e^(−t) ≤ B·e^(−t/2)",
			"∀t:real. &suc(n) ≤ t ∧ t ≤ &suc(n + 1) ⇒ |«mellin»(t)| ≤ «bound» * exp(-t / &2)",
			Derive(func(d *Argument) {
				t := d.FixAs[Real]()
				inside := d.Assume()
				ceiling := d.TermAs[Complex]("&τ")
				exponent := d.Have(
					"t^(Re s − 1) ≤ t^(τ−1) for t ≥ 1",
					"real_rpow(t, re(s) - &1) * exp(-t) ≤ real_rpow(t, τ - &1) * exp(-t)",
					ByArith(
						inside,
						positions,
						below,
						real_rpow.RpowLessEqExponent.At(t, d.TermAs[Real]("re(s) - &1"), d.TermAs[Real]("τ - &1")),
						real_exp_log.ExpPositive.At(d.TermAs[Real]("-t"))))
				d.Show(
					"the integrand bound at the real exponent τ",
					ByArith(
						inside,
						positions,
						exponent,
						MellinIntegrandBound.At(s, t),
						MellinIntegrandBound.At(ceiling, t),
						complex_field.PartsOfReal.At(τ)))
			}))
		low := arg.Have(
			"so the integral near zero is at most ((n + 1)^(−σ) − (n + 2)^(−σ))/σ",
			"|complex_integral(«mellin», &1 / &suc(n + 1), &1 / &suc(n))| ≤ "+
				"(real_rpow(&1 / &suc(n), σ) - real_rpow(&1 / &suc(n + 1), σ)) / σ",
			By(
				nearZero,
				positive,
				positions,
				MellinIntegrable.At(s, outer, inner),
				path_integral.IntegralBoundByRpow.At(
					mellin,
					σ,
					outer,
					inner,
					arg.TermAs[Complex]("complex_integral(«mellin», &1 / &suc(n + 1), &1 / &suc(n))"))))
		high := arg.Have(
			"and the integral beyond n + 1 at most 2B(e^(−(n+1)/2) − e^(−(n+2)/2))",
			"|complex_integral(«mellin», &suc(n), &suc(n + 1))| ≤ "+
				"&2 * «bound» * (exp(-&suc(n) / &2) - exp(-&suc(n + 1) / &2))",
			ByArith(
				farOut,
				positions,
				MellinIntegrable.At(s, K, M),
				path_integral.IntegralBoundByHalfExp.At(
					mellin, B, K, M, arg.TermAs[Complex]("complex_integral(«mellin», &suc(n), &suc(n + 1))"))))
		counts := arg.Have(
			"n + 1 and n + 2 are positive",
			"&0 < &suc(n) ∧ &0 ≤ &suc(n) ∧ &0 < &suc(n + 1) ∧ &0 ≤ &suc(n + 1)",
			ByArith())
		reciprocals := arg.Have(
			"(1/(n + 1))^σ = (n + 1)^(−σ) and (1/(n + 2))^σ = (n + 2)^(−σ)",
			"real_rpow(&1 / &suc(n), σ) = real_rpow(&(n + 1), -σ) ∧ "+
				"real_rpow(&1 / &suc(n + 1), σ) = real_rpow(&(n + 1 + 1), -σ)",
			ByArith(
				counts,
				real_rpow.RpowInvBase.At(K, σ),
				real_rpow.RpowNeg.At(K, σ),
				real_rpow.RpowInvBase.At(M, σ),
				real_rpow.RpowNeg.At(M, σ)))
		step := arg.Have(
			"(n + 1)^(−σ) − (n + 2)^(−σ) ≤ σ(n + 1)^(−σ−1)",
			"real_rpow(&1 / &suc(n), σ) - real_rpow(&1 / &suc(n + 1), σ) ≤ σ * real_rpow(&(n + 1), -σ - &1)",
			ByArith(reciprocals, positive, real_rpow.RpowStepBounds.At(σ, arg.TermAs[Nat]("n + 1"))))
		a := arg.TermAs[Real]("σ + &1")
		half := arg.TermAs[Real]("&suc(n) / &2")
		inverses := arg.Have(
			"e^(−(n+1)/2) = 1/e^((n+1)/2) and (n + 1)^(−σ−1) = 1/(n + 1)^(σ+1)",
			"exp(-&suc(n) / &2) = real_inv(exp(&suc(n) / &2)) ∧ "+
				"real_rpow(&(n + 1), -σ - &1) = real_inv(real_rpow(&suc(n), σ + &1))",
			ByArith(positions, real_rpow.RpowNeg.At(K, a), real_exp_log.ExpNeg.At(half)))
		parts := arg.Conjuncts(
			inverses,
			"e^(−(n+1)/2) = 1/e^((n+1)/2)",
			"(n + 1)^(−σ−1) = 1/(n + 1)^(σ+1)")
		decay := arg.Have(
			"e^(−(n+1)/2) ≤ (2(σ + 1))^(σ+1)(n + 1)^(−σ−1), as (n + 1)^(σ+1) ≤ (2(σ + 1))^(σ+1)e^((n+1)/2)",
			"exp(-&suc(n) / &2) ≤ real_rpow(&2 * (σ + &1), σ + &1) * real_rpow(&(n + 1), -σ - &1)",
			parts[0].Rw(),
			parts[1].Rw(),
			ByArith(
				positions,
				real_rpow.RpowExpDomination.At(a, K),
				real_rpow.RpowPositive.At(K, a),
				real_exp_log.ExpPositive.At(half)))
		lowBound := arg.Have(
			"so the integral near zero is at most (n + 1)^(−σ−1)",
			"|complex_integral(«mellin», &1 / &suc(n + 1), &1 / &suc(n))| ≤ real_rpow(&(n + 1), -σ - &1)",
			ByArith(low, step, positive))
		highBound := arg.Have(
			"and the integral beyond n + 1 at most 2B(2(σ + 1))^(σ+1)(n + 1)^(−σ−1)",
			"|complex_integral(«mellin», &suc(n), &suc(n + 1))| ≤ "+
				"&2 * «bound» * real_rpow(&2 * (σ + &1), σ + &1) * real_rpow(&(n + 1), -σ - &1)",
			ByArith(
				high,
				decay,
				real_rpow.RpowNonneg.At(arg.TermAs[Real]("&2 * (τ + &1)"), arg.TermAs[Real]("τ + &1")),
				real_exp_log.ExpPositive.At(arg.TermAs[Real]("-&suc(n + 1) / &2"))))
		arg.Show(
			"the triangle inequality on the two pieces",
			split.Rw(),
			ByArith(
				lowBound,
				highBound,
				complex_abs.AbsTriangle.At(
					arg.TermAs[Complex]("complex_integral(«mellin», &1 / &suc(n + 1), &1 / &suc(n))"),
					arg.TermAs[Complex]("complex_integral(«mellin», &suc(n), &suc(n + 1))"))))
	}),
})}

// MellinHolomorphic — the gamma integral is holomorphic on the right
// half-plane. It is the sum of the series of differences of consecutive
// cut-off integrals ∫_{1/(n+1)}^{n+1} t^(z−1)e^(−t) dt, each entire
// (MellinPieceEntire), plus the first; near c, with σ = Re c/2, the n-th
// difference is O((n + 1)^(−σ−1)) uniformly (MellinDifferenceBound), so the
// series sums to a holomorphic function (SeriesHolomorphic), and its partial
// sums telescope to the cut-off integrals, whose limit is the gamma integral.
var MellinHolomorphic = mellinHolomorphicThm{family.Add(registry.ProofEntry{
	Name: "MellinHolomorphic",
	Key:  "prop_2d3780329926eb0c",
	Build: family.Theorem(Statement{
		Conclusion: "holomorphic_on({s:complex | &0 < re(s)}, gamma_mellin)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λn:num. λz:complex. gamma_cutoff(z, n)"},
			{Name: "half", Text: "{s:complex | &0 < re(s)}"},
			{Name: "step", Text: "λn:num. λz:complex. «cut»(n + 1, z) - «cut»(n, z)"},
			{Name: "size", Text: "λc:complex. " +
				"    &1 + " +
				"    &2 * " +
				"    real_rpow(&2 * (&2 * re(c) + &1), &2 * re(c) + &1) * " +
				"    real_rpow(&2 * (re(c) / &2 + &1), re(c) / &2 + &1)"},
			{Name: "majorant", Text: "λc:complex. λn:num. «size»(c) * real_rpow(&(n + 1), -(re(c) / &2 + &1))"},
		},
	}, func(arg *Argument) {
		plane := arg.TermAs[Set[Complex]]("𝕌")
		half := arg.TermAs[Set[Complex]]("«half»")
		pieces := arg.Have(
			"each cut-off integral is entire",
			"∀n:num. holomorphic_on(𝕌, «cut»(n))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				ends := b.Have(
					"0 < 1/(n + 1) ≤ n + 1",
					"&0 < &1 / &suc(n) ∧ &1 / &suc(n) ≤ &suc(n)",
					ByArith())
				b.Show(
					"the gamma integral over ⟦1/(n + 1), n + 1⟧ is entire in its exponent",
					Simp(Fwd(GammaCutoffDef)),
					By(ends, MellinPieceEntire.At(b.TermAs[Real]("&1 / &suc(n)"), b.TermAs[Real]("&suc(n)"))))
			}))
		terms := arg.Have(
			"so each difference of consecutive ones is holomorphic on the half-plane",
			"∀n:num. holomorphic_on(«half», «step»(n))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				following := b.TermAs[Fun[Complex, Complex]]("«cut»(n + 1)")
				current := b.TermAs[Fun[Complex, Complex]]("«cut»(n)")
				b.Show(
					"a difference of entire functions, restricted",
					By(
						pieces.At(b.TermAs[Nat]("n + 1")),
						pieces.At(n),
						set_order.SubsetUniv.At(half),
						complex_derivative.HolomorphicOnSub.At(plane, following, current),
						complex_derivative.HolomorphicOnSubset.At(
							plane, half, b.TermAs[Fun[Complex, Complex]]("«step»(n)"))))
			}))
		local := arg.Have(
			"near each c of the half-plane the differences are dominated by a summable sequence",
			Statement{
				Binders:    "∀c:complex.",
				Hypotheses: []string{"c ∈ «half»"},
				Conclusion: "∃r:real. ∃M:(num → real). ∃t:real. " +
					"    &0 < r ∧ " +
					"    real_sums(M, t) ∧ " +
					"    (∀n:num. ∀z:complex. |z - c| < r ⇒ z ∈ «half» ∧ |«step»(n, z)| ≤ M(n))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				inside := b.Assume()
				σ := b.TermAs[Real]("re(c) / &2")
				τ := b.TermAs[Real]("&2 * re(c)")
				size := b.TermAs[Real]("«size»(c)")
				powers := b.TermAs[Fun[Nat, Real]]("λn:num. real_rpow(&(n + 1), -(re(c) / &2 + &1))")
				positive := b.Have(
					"Re c > 0, so σ = Re c/2 is positive and σ + 1 > 1",
					"&0 < re(c) / &2 ∧ &1 < re(c) / &2 + &1",
					ByArith(inside))
				T, series := b.ObtainAs[Real](
					"the series of (n + 1)^(−σ−1) converges",
					"∃T:real. real_sums(λn:num. real_rpow(&(n + 1), -(re(c) / &2 + &1)), T)",
					By(positive, real_rpow.RpowSeriesConverges.At(b.TermAs[Real]("re(c) / &2 + &1"))),
					Named("T"))
				scaled := b.Have(
					"and so does the majorant, «size»(c) times it",
					"real_sums(«majorant»(c), «size»(c) * T)",
					By(series, real_series.SumsScale.At(powers, T, size)))
				dominated := b.Have(
					"on the disc |z − c| < σ, σ < Re z ≤ 2·Re c, so the n-th difference is at most the majorant",
					"∀n:num. ∀z:complex. |z - c| < re(c) / &2 ⇒ z ∈ «half» ∧ |«step»(n, z)| ≤ «majorant»(c, n)",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						z := d.FixAs[Complex]("z")
						near := d.Assume()
						strip := d.Have(
							"Re z lies within Re c/2 of Re c",
							"&0 < re(z) ∧ re(c) / &2 < re(z) ∧ re(z) ≤ &2 * re(c)",
							ByArith(near, inside, complex_abs.PartsNonexpanding.At(z, c)))
						d.Show(
							"consecutive cut-off integrals at z differ by at most the majorant, σ = Re c/2 < Re z ≤ 2·Re c = τ",
							ByArith(strip, positive, MellinDifferenceBound.At(z, σ, τ, n)))
					}))
				b.Take(σ)
				b.Take(b.TermAs[Fun[Nat, Real]]("«majorant»(c)"))
				b.Take(b.TermAs[Real]("«size»(c) * T"))
				b.Show(
					"the radius, the summable majorant and the domination",
					By(positive, scaled, dominated))
			}))
		f, sum := arg.ObtainAs[Fun[Complex, Complex]](
			"so the series of differences sums to a holomorphic function f on the half-plane",
			"∃f:(complex → complex). "+
				"    (∀z:complex. z ∈ «half» ⇒ complex_sums(λn:num. «step»(n, z), f(z))) ∧ "+
				"    holomorphic_on(«half», f)",
			By(
				terms,
				local,
				cauchy_integral.SeriesHolomorphic.At(half, arg.TermAs[Fun[Nat, Fun[Complex, Complex]]]("«step»"))),
			Named("f"))
		parts := arg.Conjuncts(
			sum,
			"at each z the series sums to f(z)",
			"f is holomorphic on the half-plane")
		agree := arg.Have(
			"on the half-plane the gamma integral is f plus the first cut-off integral",
			"∀z:complex. z ∈ «half» ⇒ gamma_mellin(z) = f(z) + «cut»(0, z)",
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				inside := b.Assume()
				cuts := b.TermAs[Fun[Nat, Complex]]("λn:num. «cut»(n, z)")
				first := b.TermAs[Complex]("«cut»(0, z)")
				partial := b.Have(
					"the partial sums of the differences tend to f(z)",
					"(λn:num. Σ_{k∈0 .. n} «step»(k, z)) ⟶ f(z)",
					By(
						parts[0].At(z),
						inside,
						complex_series.SumsIffPartialSums.At(
							b.TermAs[Fun[Nat, Complex]]("λn:num. «step»(n, z)"), b.TermAs[Complex]("f(z)"))))
				telescope := b.Have(
					"they telescope to the cut-off integral at n + 1 less the first",
					"∀n:num. Σ_{k∈0 .. n} «step»(k, z) = «cut»(n + 1, z) - «cut»(0, z)",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						c.Show(
							"consecutive differences telescope",
							By(complex_series.SumTelescope.At(cuts, n)))
					}))
				shifted := b.Simplified(partial, Fwd(telescope))
				restored := b.Have(
					"adding the first cut-off integral back",
					"(λn:num. «cut»(n + 1, z) - «cut»(0, z) + «cut»(0, z)) ⟶ f(z) + «cut»(0, z)",
					By(
						shifted,
						complex_topology.LimitConst.At(first),
						complex_topology.LimitAdd.At(
							b.TermAs[Fun[Nat, Complex]]("λn:num. «cut»(n + 1, z) - «cut»(0, z)"),
							b.TermAs[Fun[Nat, Complex]]("λn:num. «cut»(0, z)"),
							b.TermAs[Complex]("f(z)"),
							first)))
				// The restored sequence at n equals «cut»(n + 1, z), so the squeeze
				// through the shift, with gap 0, passes its limit to «cut»(n, z).
				converges := b.Have(
					"so the cut-off integrals tend to f(z) + «cut»(0, z)",
					"(λn:num. «cut»(n, z)) ⟶ f(z) + «cut»(0, z)",
					ByArith(
						restored,
						real_sequences.LimitConst.At(b.TermAs[Real]("&0")),
						complex_topology.LimitShiftedSqueeze.At(
							cuts,
							b.TermAs[Fun[Nat, Complex]]("λn:num. «cut»(n + 1, z) - «cut»(0, z) + «cut»(0, z)"),
							b.TermAs[Fun[Nat, Real]]("λn:num. &0"),
							b.TermAs[Complex]("f(z) + «cut»(0, z)"))))
				exists := b.Have(
					"they converge, so they tend to the gamma integral",
					"(λn:num. «cut»(n, z)) ⟶ gamma_mellin(z)",
					By(inside, MellinIntegralConverges.At(z), GammaMellinDef.At(z)))
				b.Show(
					"a sequence has one limit",
					By(
						exists,
						converges,
						complex_topology.LimitUnique.At(
							cuts, b.TermAs[Complex]("gamma_mellin(z)"), b.TermAs[Complex]("f(z) + «cut»(0, z)"))))
			}))
		start := arg.TermAs[Fun[Complex, Complex]]("«cut»(0)")
		sum0 := arg.Have(
			"f plus the first cut-off integral is holomorphic on the half-plane",
			"holomorphic_on(«half», λz:complex. f(z) + «cut»(0, z))",
			By(
				parts[1],
				pieces.At(arg.TermAs[Nat]("0")),
				set_order.SubsetUniv.At(half),
				complex_derivative.HolomorphicOnSubset.At(plane, half, start),
				complex_derivative.HolomorphicOnAdd.At(half, f, start)))
		arg.Show(
			"so is the gamma integral, which agrees with it on the open half-plane",
			By(
				sum0,
				agree,
				complex_topology.RightHalfPlaneOpen.At(arg.TermAs[Real]("&0")),
				complex_derivative.HolomorphicOnAgree.At(
					half,
					arg.TermAs[Fun[Complex, Complex]]("gamma_mellin"),
					arg.TermAs[Fun[Complex, Complex]]("λz:complex. f(z) + «cut»(0, z)"))))
	}),
})}
