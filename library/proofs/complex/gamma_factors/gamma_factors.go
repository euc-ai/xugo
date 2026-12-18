// gamma_factors.go — Γ on the whole plane, continued by the recurrence, its
// zeros and its entire reciprocal, and the complex place's gamma factor.

package gamma_factors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_derivative"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// MellinQuotientShift — the quotient Γ(s + n)/(s(s + 1)…(s + n − 1)) does not
// depend on n once Re s + n > 0: raising n by one multiplies the numerator by
// s + n (MellinRecurrence) and the denominator by the same nonzero factor.
var MellinQuotientShift = mellinQuotientShiftThm{family.Add(registry.ProofEntry{
	Name: "MellinQuotientShift",
	Key:  "prop_42b9a1ccf334339c",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n k:num.",
		Hypotheses: []string{"&0 < re(s) + &n"},
		Conclusion: "gamma_mellin(s + &(n + k)) / complex_rising(s, n + k) = " +
			"gamma_mellin(s + &n) / complex_rising(s, n)",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], admissible Fact) {
		a.Induct("k")
		a.Base(
			"at k = 0 there is nothing to shift",
			Simp(Fwd(nat_arith.AddZero)),
			Refl())
		a.Step(
			"one more step multiplies numerator and denominator by s + n + k",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				regroup := b.Have(
					"n + (k + 1) = n + k + 1",
					"n + (k + 1) = n + k + 1",
					ByArith())
				b.Do(regroup.Rw())
				m := b.TermAs[Nat]("n + k")
				top := b.TermAs[Complex]("s + &(n + k)")
				count := b.TermAs[Real]("&(n + k)")
				positive := b.Have(
					"s + n + k lies in the right half-plane",
					"&0 < re(s + &(n + k))",
					ByArith(
						admissible,
						complex_field.PartsAdd.At(s, b.TermAs[Complex]("&(n + k)")),
						complex_field.PartsOfReal.At(count)))
				nonzero := b.Have(
					"so it is not zero",
					"s + &(n + k) ≠ &0",
					ByArith(
						admissible,
						complex_field.PartsAdd.At(s, b.TermAs[Complex]("&(n + k)")),
						complex_field.PartsOfReal.At(count),
						complex_field.PartsOfReal.At(b.TermAs[Real]("&0"))))
				cast := b.Have(
					"the cast of n + k + 1 is that of n + k plus 1",
					"complex_of_real(&(n + k + 1)) = complex_of_real(&(n + k)) + complex_of_real(&1)",
					ByArith(complex_field.OfRealAdd.At(count, b.TermAs[Real]("&1"))))
				recurrence := b.Have(
					"Γ(s + n + k + 1) = (s + n + k)·Γ(s + n + k)",
					"gamma_mellin(s + &(n + k + 1)) = (s + &(n + k)) * gamma_mellin(s + &(n + k))",
					ByArith(cast, GroupPremises(positive, MellinRecurrence.At(top))))
				step := b.Have(
					"the product up to n + k peels off s + n + k",
					"complex_rising(s, n + k + 1) = (s + &(n + k)) * complex_rising(s, n + k)",
					By(complex_field.ComplexRisingSucc.At(s, m)))
				b.Do(recurrence.Rw(), step.Rw())
				b.Show(
					"cancel the common factor s + n + k",
					ByArith(ih, nonzero))
			})
	}),
})}

// EulerGammaValue — Γ(s) is the quotient Γ(s + n)/(s(s + 1)…(s + n − 1)) at
// every n with Re s + n > 0: the definition chooses the quotient at some
// admissible m, and MellinQuotientShift carries the quotient from the smaller
// of m and n to the larger.
var EulerGammaValue = eulerGammaValueThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaValue",
	Key:  "prop_24c2451a2481516c",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s) + &n"},
		Conclusion: "euler_gamma(s) = gamma_mellin(s + &n) / complex_rising(s, n)",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], admissible Fact) {
		chosen := a.Have(
			"the quotient at n witnesses the choice, so Γ(s) is the quotient at some admissible m",
			"∃m:num. &0 < re(s) + &m ∧ euler_gamma(s) = gamma_mellin(s + &m) / complex_rising(s, m)",
			By(admissible, EulerGammaDef.At(s)))
		m, at := a.UnpackAs[Nat](chosen, "m")
		parts := a.Conjuncts(
			at,
			"m is admissible",
			"Γ(s) is the quotient at m")
		a.Cases(a.TermAs[Bool]("n ≤ m"))
		a.When(
			"for n ≤ m, shift the quotient from n up to m",
			func(b *Argument, below Fact) {
				span := b.Have(
					"n + (m − n) = m",
					"n + (m - n) = m",
					ByArith(below))
				shift := b.Simplified(
					GroupPremises(admissible, MellinQuotientShift.At(s, n, b.TermAs[Nat]("m - n"))),
					Fwd(span))
				b.Show(
					"the quotients at m and at n agree",
					ByArith(parts[1], shift))
			})
		a.Otherwise(
			"for m < n, shift the quotient from m up to n",
			func(b *Argument, above Fact) {
				span := b.Have(
					"m + (n − m) = n",
					"m + (n - m) = n",
					ByArith(above))
				shift := b.Simplified(
					GroupPremises(parts[0], MellinQuotientShift.At(s, m, b.TermAs[Nat]("n - m"))),
					Fwd(span))
				b.Show(
					"the quotients at m and at n agree",
					ByArith(parts[1], shift))
			})
	}),
})}

// EulerGammaMellin — on the right half-plane Γ(s) is the gamma integral: the
// quotient at n = 0 is Γ(s)/1, and the cut-off integrals converge
// (MellinIntegralConverges), to the limit the gamma integral chooses.
var EulerGammaMellin = eulerGammaMellinThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaMellin",
	Key:  "prop_5a4dad2d3094bac8",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "(λn:num. gamma_cutoff(s, n)) ⟶ euler_gamma(s)",
	}, func(a *Argument, s *Expr[Complex], rePositive Fact) {
		admissible := a.Have(
			"n = 0 is admissible",
			"&0 < re(s) + &0",
			ByArith(rePositive))
		value := a.Have(
			"so Γ(s) is the gamma integral",
			"euler_gamma(s) = gamma_mellin(s)",
			ByArith(a.Simplified(
				GroupPremises(admissible, EulerGammaValue.At(s, a.TermAs[Nat]("0"))),
				Fwd(complex_field.ComplexRisingZero))))
		converges := a.Have(
			"the cut-off gamma integrals converge",
			"∃L:complex. (λn:num. gamma_cutoff(s, n)) ⟶ L",
			By(rePositive, MellinIntegralConverges.At(s)))
		chosen := a.Have(
			"so they tend to the limit the gamma integral chooses",
			"(λn:num. gamma_cutoff(s, n)) ⟶ gamma_mellin(s)",
			By(converges, GammaMellinDef.At(s)))
		a.Do(value.Rw())
		a.Show(
			"which is Γ(s)",
			By(chosen))
	}),
})}

// EulerGammaRecurrence — Γ(s + 1) = s·Γ(s) wherever Γ(s) ≠ 0: at an n with
// Re s + n > 0, Γ(s) is the quotient at n + 1 and Γ(s + 1) the quotient at n,
// whose denominators differ by the factor s (ComplexRisingShift); and s ≠ 0,
// since at s = 0 the denominator vanishes and Γ(0) = 0.
var EulerGammaRecurrence = eulerGammaRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaRecurrence",
	Key:  "prop_4af57ea6b87b78d2",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"euler_gamma(s) ≠ &0"},
		Conclusion: "euler_gamma(s + &1) = s * euler_gamma(s)",
	}, func(a *Argument, s *Expr[Complex], nonzero Fact) {
		one := a.TermAs[Complex]("&1")
		n, above := a.ObtainAs[Nat](
			"some n exceeds −Re s",
			"∃n:num. -re(s) < &n",
			By(real_archimedean.ExistsNumStrictlyAbove.At(a.TermAs[Real]("-re(s)"))),
			Named("n"))
		next := a.TermAs[Nat]("n + 1")
		admissible := a.Have(
			"n + 1 is admissible at s",
			"&0 < re(s) + &(n + 1)",
			ByArith(above))
		shiftedAdmissible := a.Have(
			"and n is admissible at s + 1",
			"&0 < re(s + &1) + &n",
			ByArith(
				above,
				complex_field.PartsAdd.At(s, one),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&1"))))
		atS := a.Have(
			"Γ(s) is the quotient at n + 1",
			"euler_gamma(s) = gamma_mellin(s + &(n + 1)) / complex_rising(s, n + 1)",
			By(admissible, EulerGammaValue.At(s, next)))
		atShifted := a.Have(
			"Γ(s + 1) is the quotient at n",
			"euler_gamma(s + &1) = gamma_mellin(s + &1 + &n) / complex_rising(s + &1, n)",
			By(shiftedAdmissible, EulerGammaValue.At(a.TermAs[Complex]("s + &1"), n)))
		product := a.Have(
			"the denominator at n + 1 is s times the shifted one at n",
			"complex_rising(s, n + 1) = s * complex_rising(s + &1, n)",
			By(complex_field.ComplexRisingShift.At(s, n)))
		cast := a.Have(
			"the cast of n + 1 is that of n plus 1",
			"complex_of_real(&(n + 1)) = complex_of_real(&n) + complex_of_real(&1)",
			ByArith(complex_field.OfRealAdd.At(a.TermAs[Real]("&n"), a.TermAs[Real]("&1"))))
		numerator := a.Have(
			"the two numerators are Γ at one point",
			"gamma_mellin(s + &(n + 1)) = gamma_mellin(s + &1 + &n)",
			ByArith(cast))
		denominator := a.Have(
			"the denominator at n + 1 is not zero, else Γ(s) would be a quotient by 0",
			"complex_rising(s, n + 1) ≠ &0",
			Derive(func(b *Argument) {
				vanishing := b.SupposeNot()
				b.Show(
					"a quotient by 0 is 0",
					ByArith(
						nonzero,
						atS,
						vanishing,
						field.InvZero.Read(complex_field.Field),
						complex_field.ComplexDivDef.At(
							b.TermAs[Complex]("gamma_mellin(s + &(n + 1))"),
							b.TermAs[Complex]("complex_of_real(&0)"))))
			}))
		sNonzero := a.Have(
			"so neither is its factor s",
			"s ≠ &0",
			ByArith(denominator, product))
		a.Do(atS.Rw(), product.Rw())
		a.Do(atShifted.Rw(), numerator.Rw())
		a.Show(
			"cancel the factor s",
			ByArith(sNonzero))
	}),
})}

// EulerGammaZeros — Γ vanishes exactly at 0, −1, −2, …: at s = −m the
// denominator up to m + 1 has the zero factor s + m and a quotient by 0 is 0;
// conversely Γ(s) = 0 at an admissible n makes the denominator vanish, the
// gamma integral at s + n not being zero (MellinNonzero), so some factor s + j
// with j < n is 0 (ComplexRisingNonzero).
var EulerGammaZeros = eulerGammaZerosThm{family.Add(registry.ProofEntry{
	Name: "EulerGammaZeros",
	Key:  "prop_566ad8d4d34ef969",
	Build: family.Theorem("∀s:complex. euler_gamma(s) = &0 ⇔ ∃n:num. s = -&n",
		func(a *Argument, s *Expr[Complex]) {
			a.Iff()
			a.Forward(
				"a zero of Γ makes the denominator vanish, so some factor s + j is 0",
				func(b *Argument, zero Fact) {
					n, above := b.ObtainAs[Nat](
						"some n exceeds −Re s",
						"∃n:num. -re(s) < &n",
						By(real_archimedean.ExistsNumStrictlyAbove.At(b.TermAs[Real]("-re(s)"))),
						Named("n"))
					admissible := b.Have(
						"n is admissible",
						"&0 < re(s) + &n",
						ByArith(above))
					shifted := b.Have(
						"s + n lies in the right half-plane",
						"&0 < re(s + &n)",
						ByArith(
							admissible,
							complex_field.PartsAdd.At(s, b.TermAs[Complex]("&n")),
							complex_field.PartsOfReal.At(b.TermAs[Real]("&n"))))
					value := b.Have(
						"Γ(s) is the quotient at n",
						"euler_gamma(s) = gamma_mellin(s + &n) / complex_rising(s, n)",
						By(admissible, EulerGammaValue.At(s, n)))
					integral := b.Have(
						"the gamma integral at s + n is not zero",
						"gamma_mellin(s + &n) ≠ &0",
						By(shifted, MellinNonzero.At(b.TermAs[Complex]("s + &n"))))
					vanishing := b.Have(
						"so the denominator is 0",
						"complex_rising(s, n) = &0",
						Derive(func(c *Argument) {
							nonzero := c.SupposeNot()
							quotient := c.Have(
								"else the quotient at n would be a quotient of nonzero numbers",
								"gamma_mellin(s + &n) / complex_rising(s, n) ≠ &0",
								ByArith(integral, nonzero))
							c.Show(
								"contradicting Γ(s) = 0",
								ByArith(zero, value, quotient))
						}))
					factor := b.Have(
						"and one of its factors is 0",
						"∃j:num. j < n ∧ s + &j = &0",
						By(vanishing, complex_field.ComplexRisingNonzero.At(s, n)))
					j, jZero := b.UnpackAs[Nat](factor, "j")
					b.Take(j)
					b.Show(
						"s = −j",
						ByArith(jZero))
				})
			a.Backward(
				"at s = −m the denominator up to m + 1 has the zero factor s + m",
				func(b *Argument, negative Fact) {
					m, at := b.UnpackAs[Nat](negative, "m")
					next := b.TermAs[Nat]("m + 1")
					admissible := b.Have(
						"m + 1 is admissible",
						"&0 < re(s) + &(m + 1)",
						ByArith(
							at,
							complex_field.PartsNeg.At(b.TermAs[Complex]("&m")),
							complex_field.PartsOfReal.At(b.TermAs[Real]("&m"))))
					value := b.Have(
						"Γ(s) is the quotient at m + 1",
						"euler_gamma(s) = gamma_mellin(s + &(m + 1)) / complex_rising(s, m + 1)",
						By(admissible, EulerGammaValue.At(s, next)))
					vanishing := b.Have(
						"the denominator has the factor s + m = 0",
						"complex_rising(s, m + 1) = &0",
						ByArith(at, complex_field.ComplexRisingSucc.At(s, m)))
					b.Show(
						"a quotient by 0 is 0",
						ByArith(
							value,
							vanishing,
							field.InvZero.Read(complex_field.Field),
							complex_field.ComplexDivDef.At(
								b.TermAs[Complex]("gamma_mellin(s + &(m + 1))"),
								b.TermAs[Complex]("complex_of_real(&0)"))))
				})
		}),
})}

// ReciprocalGammaQuotient — at every n with Re s + n > 0 the reciprocal 1/Γ(s)
// is s(s + 1)…(s + n − 1)/Γ(s + n): where the product vanishes both sides are
// 0, and elsewhere Γ(s) is the quotient Γ(s + n)/(s(s + 1)…(s + n − 1)) of two
// nonzero numbers (MellinNonzero), inverted.
var ReciprocalGammaQuotient = reciprocalGammaQuotientThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalGammaQuotient",
	Key:  "prop_ed1a15b499523d27",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"&0 < re(s) + &n"},
		Conclusion: "complex_inv(euler_gamma(s)) = complex_rising(s, n) / gamma_mellin(s + &n)",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], admissible Fact) {
		integralValue := a.TermAs[Complex]("gamma_mellin(s + &n)")
		zero := a.TermAs[Complex]("complex_of_real(&0)")
		value := a.Have(
			"Γ(s) is the quotient at n",
			"euler_gamma(s) = gamma_mellin(s + &n) / complex_rising(s, n)",
			By(admissible, EulerGammaValue.At(s, n)))
		shifted := a.Have(
			"s + n lies in the right half-plane",
			"&0 < re(s + &n)",
			ByArith(
				admissible,
				complex_field.PartsAdd.At(s, a.TermAs[Complex]("&n")),
				complex_field.PartsOfReal.At(a.TermAs[Real]("&n"))))
		integral := a.Have(
			"the gamma integral at s + n is not zero",
			"gamma_mellin(s + &n) ≠ &0",
			By(shifted, MellinNonzero.At(a.TermAs[Complex]("s + &n"))))
		a.Cases(a.TermAs[Bool]("complex_rising(s, n) = &0"))
		a.When(
			"where the product vanishes, Γ(s) = 0 and both sides are 0",
			func(b *Argument, vanishing Fact) {
				gammaZero := b.Have(
					"Γ(s) is a quotient by 0",
					"euler_gamma(s) = &0",
					ByArith(
						value,
						vanishing,
						field.InvZero.Read(complex_field.Field),
						complex_field.ComplexDivDef.At(integralValue, zero)))
				b.Do(gammaZero.Rw(), vanishing.Rw())
				b.Show(
					"1/0 = 0 = 0/Γ(s + n)",
					ByArith(
						field.InvZero.Read(complex_field.Field),
						complex_field.ComplexDivDef.At(zero, integralValue)))
			})
		a.Otherwise(
			"elsewhere invert the quotient of two nonzero numbers",
			func(b *Argument, nonvanishing Fact) {
				quotient := b.Have(
					"the quotient is not zero",
					"gamma_mellin(s + &n) / complex_rising(s, n) ≠ &0",
					ByArith(integral, nonvanishing))
				inverse := b.Have(
					"so 1/Γ(s) times Γ(s) is 1",
					"complex_inv(euler_gamma(s)) * euler_gamma(s) = &1",
					ByArith(value, quotient))
				scale := b.TermAs[Complex]("complex_rising(s, n) / gamma_mellin(s + &n)")
				b.Show(
					"multiply through by the product over the gamma integral",
					ByArith(
						integral,
						nonvanishing,
						Scaled(scale, inverse),
						Scaled(
							b.TermAs[Complex]("complex_rising(s, n) / gamma_mellin(s + &n) * complex_inv(euler_gamma(s))"),
							value)))
			})
	}),
})}

// ReciprocalGammaContinuation — 1/Γ is entire: near any z, on the half-plane
// Re w > −n with Re z + n > 0, 1/Γ(w) is the quotient of the entire polynomial
// w(w + 1)…(w + n − 1) by Γ(w + n), which is holomorphic there
// (MellinHolomorphic) and nowhere zero (ReciprocalGammaQuotient).
var ReciprocalGammaContinuation = reciprocalGammaContinuationThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalGammaContinuation",
	Key:  "prop_a26855632b4ba53e",
	Build: family.Theorem("holomorphic_on(𝕌, "+
		"    λz:complex. complex_inv(euler_gamma(z)))", func(a *Argument) {
		pointwise := a.Have(
			"1/Γ has a derivative at each z: on a half-plane Re w > −n around it",
			Statement{
				Binders:    "∀z:complex.",
				Hypotheses: []string{"z ∈ 𝕌"},
				Conclusion: "∃l:complex. complex_derivative_at(λz:complex. complex_inv(euler_gamma(z)), z, l)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("z")
				b.Assume()
				n, above := b.ObtainAs[Nat](
					"some n exceeds −Re z",
					"∃n:num. -re(z) < &n",
					By(real_archimedean.ExistsNumStrictlyAbove.At(b.TermAs[Real]("-re(z)"))),
					Named("n"))
				region := b.TermAs[Set[Complex]]("{w:complex | -&n < re(w)}")
				right := b.TermAs[Set[Complex]]("{s:complex | &0 < re(s)}")
				shift := b.TermAs[Fun[Complex, Complex]]("λw:complex. w + &n")
				numerator := b.TermAs[Fun[Complex, Complex]]("λw:complex. complex_rising(w, n)")
				denominator := b.TermAs[Fun[Complex, Complex]]("λw:complex. gamma_mellin(w + &n)")
				open := complex_topology.RightHalfPlaneOpen.At(b.TermAs[Real]("-&n"))
				agree := b.Have(
					"on the half-plane 1/Γ(w) is the quotient at n",
					Statement{
						Binders:    "∀w:complex.",
						Hypotheses: []string{"w ∈ {w:complex | -&n < re(w)}"},
						Conclusion: "complex_inv(euler_gamma(w)) = complex_rising(w, n) / gamma_mellin(w + &n)",
					},
					Derive(func(c *Argument) {
						w := c.FixAs[Complex]("w")
						inside := c.Assume()
						admissible := c.Have(
							"n is admissible at w",
							"&0 < re(w) + &n",
							ByArith(inside))
						c.Show(
							"1/Γ(w) = w(w + 1)…(w + n − 1)/Γ(w + n), n being admissible",
							By(admissible, ReciprocalGammaQuotient.At(w, n)))
					}))
				maps := b.Have(
					"w ↦ w + n carries the half-plane into the right half-plane",
					"∀w:complex. w ∈ {w:complex | -&n < re(w)} ⇒ w + &n ∈ {s:complex | &0 < re(s)}",
					Derive(func(c *Argument) {
						w := c.FixAs[Complex]("w")
						inside := c.Assume()
						c.Show(
							"Re(w + n) = Re w + n > 0",
							ByArith(
								inside,
								complex_field.PartsAdd.At(w, c.TermAs[Complex]("&n")),
								complex_field.PartsOfReal.At(c.TermAs[Real]("&n"))))
					}))
				nonvanishing := b.Have(
					"where Γ does not vanish",
					"∀w:complex. w ∈ {w:complex | -&n < re(w)} ⇒ gamma_mellin(w + &n) ≠ &0",
					Derive(func(c *Argument) {
						w := c.FixAs[Complex]("w")
						inside := c.Assume()
						c.Show(
							"the gamma integral does not vanish at w + n, which lies in the right half-plane",
							By(GroupPremises(inside, maps.At(w)), MellinNonzero.At(c.TermAs[Complex]("w + &n"))))
					}))
				shifted := b.Have(
					"w ↦ w + n is entire",
					"holomorphic_on({w:complex | -&n < re(w)}, λw:complex. w + &n)",
					By(
						complex_derivative.HolomorphicOnId.At(region),
						complex_derivative.HolomorphicOnConst.At(region, b.TermAs[Complex]("&n")),
						complex_derivative.HolomorphicOnAdd.At(
							region,
							b.TermAs[Fun[Complex, Complex]]("λw:complex. w"),
							b.TermAs[Fun[Complex, Complex]]("λw:complex. &n"))))
				composite := b.Simplified(
					GroupPremises(
						shifted,
						MellinHolomorphic.AsFact(),
						maps,
						complex_derivative.HolomorphicOnCompose.At(
							region,
							right,
							b.TermAs[Fun[Complex, Complex]]("gamma_mellin"),
							shift)),
					Fwd(functions.ComposeApply))
				polynomial := b.Have(
					"the polynomial is holomorphic on the half-plane",
					"holomorphic_on({w:complex | -&n < re(w)}, λw:complex. complex_rising(w, n))",
					By(
						RisingHolomorphic.At(n),
						set_order.SubsetUniv.At(region),
						complex_derivative.HolomorphicOnSubset.At(b.TermAs[Set[Complex]]("𝕌"), region, numerator)))
				quotient := b.Have(
					"so is the quotient by the nowhere-vanishing Γ(w + n)",
					"holomorphic_on({w:complex | -&n < re(w)}, "+
						"    λw:complex. complex_rising(w, n) / gamma_mellin(w + &n))",
					By(
						polynomial,
						composite,
						nonvanishing,
						complex_derivative.HolomorphicOnDiv.At(region, numerator, denominator)))
				local := b.Have(
					"so 1/Γ is holomorphic on the half-plane",
					"holomorphic_on({w:complex | -&n < re(w)}, λw:complex. complex_inv(euler_gamma(w)))",
					By(
						open,
						quotient,
						agree,
						complex_derivative.HolomorphicOnAgree.At(
							region,
							b.TermAs[Fun[Complex, Complex]]("λw:complex. complex_inv(euler_gamma(w))"),
							b.TermAs[Fun[Complex, Complex]]("λw:complex. complex_rising(w, n) / gamma_mellin(w + &n)"))))
				inside := b.Have(
					"z lies in the half-plane",
					"z ∈ {w:complex | -&n < re(w)}",
					ByArith(above))
				b.Show(
					"and has a derivative at z",
					By(inside, local, complex_derivative.HolomorphicOnDef))
			}))
		a.Show(
			"so 1/Γ is holomorphic on ℂ",
			By(pointwise, complex_derivative.HolomorphicOnDef))
	}),
})}

// GaussianMellinIntegrand — the integrand of the complex gamma factor after
// the substitution u = 2πt²: 4e^(−2πt²)·t^(2s−1) is 2(2π)^(−s) times
// (2πt²)^(s−1)e^(−2πt²) times du/dt = 4πt, for t > 0. The power splits as
// (2π)^s·(2π)^(−1)·t^(s−1)·t^(s−1), and t^(2s−1) = t^(s−1)·t^(s−1)·t.
var GaussianMellinIntegrand = gaussianMellinIntegrandThm{family.Add(registry.ProofEntry{
	Name: "GaussianMellinIntegrand",
	Key:  "prop_814ae01695abbe2f",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀t:real.",
		Hypotheses: []string{"&0 < t"},
		Conclusion: "complex_of_real(&4 * exp(-(&2 * π * t ^ 2))) * complex_cpow(&t, s + s - &1) = " +
			"&2 * " +
			"complex_cpow(&(&2 * π), -s) * " +
			"(complex_cpow(&(&2 * π * t ^ 2), s - &1) * &exp(-(&2 * π * t ^ 2))) * " +
			"&(&4 * π * t)",
	}, func(a *Argument, s *Expr[Complex], t *Expr[Real], positive Fact) {
		exponent := a.TermAs[Complex]("s - &1")
		one := a.TermAs[Complex]("complex_of_real(&1)")
		twoPi := a.TermAs[Real]("&2 * π")
		bases := a.Have(
			"2π and t² are positive",
			"&0 < &2 * π ∧ &0 < t ^ 2 ∧ &0 < t * t",
			ByArith(positive, real_trigonometry.PiBounds))
		power := a.Have(
			"t^(2s−1) = t^(s−1)·t^(s−1)·t",
			"complex_cpow(&t, s + s - &1) = complex_cpow(&t, s - &1) * complex_cpow(&t, s - &1) * &t",
			ByArith(
				positive,
				complex_cpow.CpowAdd.At(t, exponent, exponent),
				complex_cpow.CpowAdd.At(t, a.TermAs[Complex]("s - &1 + (s - &1)"), one),
				complex_cpow.CpowNat.At(t, a.TermAs[Nat]("1"))))
		split := a.Have(
			"(2πt²)^(s−1) = (2π)^s·(2π)^(−1)·t^(s−1)·t^(s−1)",
			"complex_cpow(&(&2 * π * t ^ 2), s - &1) = "+
				"complex_cpow(&(&2 * π), s) * "+
				"complex_inv(&(&2 * π)) * "+
				"(complex_cpow(&t, s - &1) * complex_cpow(&t, s - &1))",
			ByArith(
				positive,
				bases,
				complex_cpow.CpowMulPositive.At(twoPi, a.TermAs[Real]("t ^ 2"), exponent),
				complex_cpow.CpowMulPositive.At(t, t, exponent),
				complex_cpow.CpowAdd.At(twoPi, s, a.TermAs[Complex]("-complex_of_real(&1)")),
				complex_cpow.CpowNeg.At(twoPi, one),
				complex_cpow.CpowNat.At(twoPi, a.TermAs[Nat]("1"))))
		inverse := a.Have(
			"(2π)^(−s)·(2π)^s = 1",
			"complex_cpow(&(&2 * π), -s) * complex_cpow(&(&2 * π), s) = &1",
			Derive(func(b *Argument) {
				negative := b.Have(
					"(2π)^(−s) is the inverse of (2π)^s",
					"complex_cpow(&(&2 * π), -s) = complex_inv(complex_cpow(&(&2 * π), s))",
					By(bases, complex_cpow.CpowNeg.At(twoPi, s)))
				b.Do(negative.Rw())
				b.Show(
					"(2π)^s is not zero",
					ByArith(bases, complex_cpow.CpowNonzero.At(twoPi, s)))
			}))
		piNonzero := a.Have(
			"π is not zero",
			"complex_of_real(π) ≠ &0",
			ByArith(
				real_trigonometry.PiBounds,
				complex_field.OfRealInjective.At(a.TermAs[Real]("π"), a.TermAs[Real]("&0"))))
		constant := a.Have(
			"2·(2π)^(−1)·4πt = 4t",
			"&2 * complex_inv(complex_of_real(&2 * π)) * complex_of_real(&4 * π * t) = "+
				"complex_of_real(&4) * complex_of_real(t)",
			Derive(func(b *Argument) {
				product := b.Have(
					"the cast of 4πt",
					"complex_of_real(&4 * π * t) = complex_of_real(&4 * π) * complex_of_real(t)",
					By(complex_field.OfRealMul.At(b.TermAs[Real]("&4 * π"), t)))
				fourPi := b.Have(
					"the cast of 4π",
					"complex_of_real(&4 * π) = complex_of_real(&4) * complex_of_real(π)",
					By(complex_field.OfRealMul.At(b.TermAs[Real]("&4"), b.TermAs[Real]("π"))))
				twoPiCast := b.Have(
					"the cast of 2π",
					"complex_of_real(&2 * π) = complex_of_real(&2) * complex_of_real(π)",
					By(complex_field.OfRealMul.At(b.TermAs[Real]("&2"), b.TermAs[Real]("π"))))
				b.Do(product.Rw(), fourPi.Rw(), twoPiCast.Rw())
				b.Show(
					"cancel π",
					ByArith(piNonzero))
			}))
		a.Do(power.Rw(), split.Rw())
		a.Show(
			"collect the factors",
			ByArith(
				Scaled(
					a.TermAs[Complex](
						"&2 * "+
							"complex_inv(complex_of_real(&2 * π)) * "+
							"(complex_cpow(&t, s - &1) * complex_cpow(&t, s - &1)) * "+
							"complex_of_real(exp(-(&2 * π * t ^ 2))) * "+
							"complex_of_real(&4 * π * t)"),
					inverse),
				Scaled(
					a.TermAs[Complex](
						"(complex_cpow(&t, s - &1) * complex_cpow(&t, s - &1)) * complex_of_real(exp(-(&2 * π * t ^ 2)))"),
					constant),
				Scaled(
					a.TermAs[Complex]("(complex_cpow(&t, s - &1) * complex_cpow(&t, s - &1)) * complex_of_real(t)"),
					complex_field.OfRealMul.At(a.TermAs[Real]("&4"), a.TermAs[Real]("exp(-(&2 * π * t ^ 2))")))))
	}),
})}

// GammaComplexPlaceMellin — on the right half-plane the Gaussian integrals
// ∫_{1/(n+1)}^{n+1} 4e^(−2πt²)·t^(2s−1) dt tend to the complex gamma factor
// 2(2π)^(−s)Γ(s). The substitution u = 2πt² turns the n-th into 2(2π)^(−s)
// times the gamma integral over ⟦2π/(n+1)², 2π(n+1)²⟧; from an N past 1/π + 8
// on, that interval contains ⟦1/(n+1), n+1⟧, so the integral is within the
// tail rate of the cut-off gamma integral (MellinTailBound), and those tend to
// Γ(s) (EulerGammaMellin).
var GammaComplexPlaceMellin = gammaComplexPlaceMellinThm{family.Add(registry.ProofEntry{
	Name: "GammaComplexPlaceMellin",
	Key:  "prop_41cec7c69f85ae61",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex.",
		Hypotheses: []string{"&0 < re(s)"},
		Conclusion: "(λn:num. complex_integral(«gauss», real_of_num(1) / &suc(n), &suc(n))) ⟶ " +
			"gamma_complex_place(s)",
		Abbrev: Abbrev{
			{Name: "gauss", Text: "λt:real. &(&4 * exp(-(&2 * π * t ^ 2))) * complex_cpow(&t, s + s - &1)"},
			{Name: "mellin", Text: "λt:real. complex_cpow(&t, s - &1) * &exp(-t)"},
			{Name: "bound", Text: "real_rpow(&2 * (re(s) + &1), re(s) + &1)"},
			{Name: "factor", Text: "&2 * complex_cpow(&(&2 * π), -s)"},
			{Name: "scaled", Text: "λu:real. «factor» * «mellin»(u)"},
			{Name: "slope", Text: "λu:real. " +
				"    «factor» * " +
				"    ((s - &1) * complex_cpow(&u, s - &1 - &1) * &exp(-u) + " +
				"        complex_cpow(&u, s - &1) * &(-exp(-u)))"},
			{Name: "image", Text: "λn:num. " +
				"    complex_integral(«mellin», &2 * π * (&1 / &suc(n)) ^ 2, &2 * π * &suc(n) ^ 2)"},
		},
	}, func(a *Argument, s *Expr[Complex], rePositive Fact) {
		factor := a.TermAs[Complex]("«factor»")
		scaling := a.Have(
			"multiplying by the factor 2(2π)^(−s) has that factor as derivative",
			"∀z:complex. complex_derivative_at(λw:complex. «factor» * w, z, «factor»)",
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				b.Show(
					"the derivative of the identity, scaled",
					ByArith(
						complex_derivative.DerivativeId.At(z),
						complex_derivative.DerivativeScale.At(
							b.TermAs[Fun[Complex, Complex]]("λw:complex. w"), z, b.TermAs[Complex]("&1"), factor)))
			}))
		slope := a.Have(
			"for u > 0 the scaled gamma integrand has a derivative",
			"∀u:real. &0 < u ⇒ path_derivative_at(«scaled», u, «slope»(u))",
			Derive(func(b *Argument) {
				u := b.FixAs[Real]("u")
				positive := b.Assume()
				b.Show(
					"the product rule for the power times e^(−u), then the chain rule through the scaling",
					By(
						positive,
						scaling.At(b.TermAs[Complex]("«mellin»(u)")),
						complex_cpow.CpowPathDerivative.At(u, b.TermAs[Complex]("s - &1")),
						real_exp_log.ExpNegDerivative.At(u),
						complex_derivative.PathDerivativeTimesReal.At(
							b.TermAs[Fun[Real, Complex]]("λu:real. complex_cpow(&u, s - &1)"),
							b.TermAs[Fun[Real, Real]]("λu:real. exp(-u)"),
							u,
							b.TermAs[Complex]("(s - &1) * complex_cpow(&u, s - &1 - &1)"),
							b.TermAs[Real]("-exp(-u)")),
						path_integral.PathDerivativeCompose.At(
							b.TermAs[Fun[Complex, Complex]]("λw:complex. «factor» * w"),
							b.TermAs[Fun[Real, Complex]]("«mellin»"),
							u,
							factor,
							b.TermAs[Complex](
								"(s - &1) * complex_cpow(&u, s - &1 - &1) * &exp(-u) + complex_cpow(&u, s - &1) * &(-exp(-u))"))))
			}))
		square := a.Have(
			"u ↦ 2πu² has derivative 4πu",
			"∀t:real. real_derivative_at(λt:real. &2 * π * t ^ 2, t, &4 * π * t)",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				b.Show(
					"the derivative of t², scaled by 2π",
					ByArith(
						real_derivative.DerivativePow.At(b.TermAs[Nat]("2"), t),
						real_derivative.DerivativeScale.At(
							b.TermAs[Fun[Real, Real]]("λx:real. x ^ 2"),
							t,
							b.TermAs[Real]("&2 * t ^ (2 - 1)"),
							b.TermAs[Real]("&2 * π"))))
			}))
		substituted := a.Have(
			"u = 2πt² turns the n-th Gaussian integral into the "+
				"factor times the gamma integral over ⟦2π/(n+1)², 2π(n+1)²⟧",
			"∀n:num. complex_integral(«gauss», &1 / &suc(n), &suc(n)) = «factor» * «image»(n)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				A := b.TermAs[Real]("&1 / &suc(n)")
				B := b.TermAs[Real]("&suc(n)")
				L := b.TermAs[Real]("π * (&1 / &suc(n)) ^ 2")
				R := b.TermAs[Real]("&4 * π * &suc(n) ^ 2")
				lower := b.TermAs[Real]("&2 * π * (&1 / &suc(n)) ^ 2")
				upper := b.TermAs[Real]("&2 * π * &suc(n) ^ 2")
				scaled := b.TermAs[Fun[Real, Complex]]("«scaled»")
				outer := b.TermAs[Set[Real]]("⟦π * (&1 / &suc(n)) ^ 2, &4 * π * &suc(n) ^ 2⟧")
				positions := b.Have(
					"0 < 1/(n + 1) ≤ n + 1, the ends of the interval in order",
					"&0 < &1 / &suc(n) ∧ "+
						"&1 / &suc(n) ≤ &suc(n) ∧ "+
						"min(&1 / &suc(n), &suc(n)) = &1 / &suc(n) ∧ "+
						"max(&1 / &suc(n), &suc(n)) = &suc(n)",
					ByArith())
				agree := b.Have(
					"on the interval the integrand is F(2πt²)·4πt, with F the scaled gamma integrand",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"min(&1 / &suc(n), &suc(n)) ≤ t", "t ≤ max(&1 / &suc(n), &suc(n))"},
						Conclusion: "«gauss»(t) = «scaled»(&2 * π * t ^ 2) * &(&4 * π * t)",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						inside := c.Assume()
						c.Show(
							"t is positive",
							ByArith(inside, positions, GaussianMellinIntegrand.At(s, t)))
					}))
				integrand := b.Have(
					"so the n-th integral is that of F(2πt²)·4πt",
					"complex_integral(«gauss», &1 / &suc(n), &suc(n)) = "+
						"complex_integral(λt:real. «scaled»(&2 * π * t ^ 2) * &(&4 * π * t), &1 / &suc(n), &suc(n))",
					By(
						agree,
						path_integral.ComplexIntegralCongruence.At(
							b.TermAs[Fun[Real, Complex]]("«gauss»"),
							b.TermAs[Fun[Real, Complex]]("λt:real. «scaled»(&2 * π * t ^ 2) * &(&4 * π * t)"),
							A,
							B)))
				inRange := b.Have(
					"on ⟦1/(n + 1), n + 1⟧, 2πt² has derivative 4πt "+
						"and lies strictly between π/(n + 1)² and 4π(n + 1)²",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"&1 / &suc(n) ≤ t", "t ≤ &suc(n)"},
						Conclusion: "real_derivative_at(λt:real. &2 * π * t ^ 2, t, &4 * π * t) ∧ " +
							"π * (&1 / &suc(n)) ^ 2 < &2 * π * t ^ 2 ∧ " +
							"&2 * π * t ^ 2 < &4 * π * &suc(n) ^ 2",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						inside := c.Assume()
						signs := c.Have(
							"1/(n + 1) and t are nonnegative, and 1/(n + 1)² positive",
							"&0 ≤ &1 / &suc(n) ∧ &0 ≤ t ∧ &0 < &1 / &suc(n) * (&1 / &suc(n))",
							ByArith(inside, positions, real_order_ring.MulPos.At(A, A)))
						bounds := c.Have(
							"(1/(n + 1))² ≤ t² ≤ (n + 1)², and π > 0",
							"π * (&1 / &suc(n)) ^ 2 < &2 * π * t ^ 2 ∧ &2 * π * t ^ 2 < &4 * π * &suc(n) ^ 2",
							ByArith(
								inside,
								positions,
								signs,
								real_trigonometry.PiBounds,
								real_order_ring.LessEqMul2.At(A, t, A, t),
								real_order_ring.LessEqMul2.At(t, B, t, B)))
						c.Show(
							"with the derivative of 2πt²",
							By(square.At(t), bounds))
					}))
				rateContinuous := b.Have(
					"4πt is continuous",
					"real_continuous_on(⟦&1 / &suc(n), &suc(n)⟧, λt:real. &4 * π * t)",
					By(
						real_continuous.ContinuousOnConst.At(
							b.TermAs[Real]("&4 * π"), b.TermAs[Set[Real]]("⟦&1 / &suc(n), &suc(n)⟧")),
						real_continuous.ContinuousOnId.At(b.TermAs[Set[Real]]("⟦&1 / &suc(n), &suc(n)⟧")),
						real_continuous.ContinuousOnMul.At(
							b.TermAs[Fun[Real, Real]]("λx:real. &4 * π"),
							b.TermAs[Fun[Real, Real]]("λx:real. x"),
							b.TermAs[Set[Real]]("⟦&1 / &suc(n), &suc(n)⟧"))))
				continuous := b.Have(
					"F has a derivative on ⟦π/(n + 1)², 4π(n + 1)²⟧, which "+
						"lies right of 0, so its parts are continuous there",
					"real_continuous_on(⟦π * (&1 / &suc(n)) ^ 2, &4 * π * &suc(n) ^ 2⟧, λu:real. re(«scaled»(u))) ∧ "+
						"real_continuous_on(⟦π * (&1 / &suc(n)) ^ 2, &4 * π * &suc(n) ^ 2⟧, λu:real. im(«scaled»(u)))",
					Derive(func(c *Argument) {
						rates := c.Have(
							"each point of the interval is positive",
							Statement{
								Binders:    "∀t:real.",
								Hypotheses: []string{"t ∈ ⟦π * (&1 / &suc(n)) ^ 2, &4 * π * &suc(n) ^ 2⟧"},
								Conclusion: "path_derivative_at(«scaled», t, «slope»(t))",
							},
							Derive(func(d *Argument) {
								t := d.FixAs[Real]("t")
								inside := d.Assume()
								d.Show(
									"π/(n + 1)² > 0",
									ByArith(
										inside,
										slope.At(t),
										positions,
										real_topology.ClosedIntervalMembership.At(t, L, R),
										real_trigonometry.PiBounds,
										real_order_ring.MulPos.At(A, A)))
							}))
						c.Show(
							"a path with a derivative has continuous parts",
							By(
								rates,
								path_integral.PathDerivativeContinuousOn.At(
									scaled, c.TermAs[Fun[Real, Complex]]("«slope»"), outer)))
					}))
				substitution := b.Have(
					"the substitution u = 2πt²",
					"complex_integral(λt:real. «scaled»(&2 * π * t ^ 2) * &(&4 * π * t), &1 / &suc(n), &suc(n)) = "+
						"complex_integral(«scaled», &2 * π * (&1 / &suc(n)) ^ 2, &2 * π * &suc(n) ^ 2)",
					By(
						positions,
						inRange,
						rateContinuous,
						continuous,
						path_integral.ComplexIntegralSubstitution.At(
							scaled,
							b.TermAs[Fun[Real, Real]]("λt:real. &2 * π * t ^ 2"),
							b.TermAs[Fun[Real, Real]]("λt:real. &4 * π * t"),
							A,
							B,
							L,
							R)))
				ends := b.Have(
					"0 < 2π/(n + 1)² ≤ 2π(n + 1)²",
					"&0 < &2 * π * (&1 / &suc(n)) ^ 2 ∧ &2 * π * (&1 / &suc(n)) ^ 2 ≤ &2 * π * &suc(n) ^ 2",
					ByArith(inRange.At(A), positions, real_trigonometry.PiBounds, real_order_ring.MulPos.At(A, A)))
				image := b.TermAs[Complex]("«image»(n)")
				pulled := b.Have(
					"F is the factor times the gamma integrand, so its integral is the factor times the gamma integral",
					"complex_integral(«scaled», &2 * π * (&1 / &suc(n)) ^ 2, &2 * π * &suc(n) ^ 2) = "+
						"«factor» * «image»(n)",
					By(
						ends,
						MellinIntegrable.At(s, lower, upper),
						path_integral.ComplexHasIntegralScale.At(
							b.TermAs[Fun[Real, Complex]]("«mellin»"), lower, upper, factor, image),
						path_integral.ComplexHasIntegralValue.At(
							b.TermAs[Fun[Real, Complex]]("λt:real. «factor» * «mellin»(t)"),
							lower,
							upper,
							b.TermAs[Complex]("«factor» * «image»(n)"))))
				b.Show(
					"chain the three equations",
					By(integrand, substitution, pulled))
			}))
		_, beyond := a.ObtainAs[Nat](
			"some N exceeds 1/π + 8",
			"∃N:num. real_inv(π) + &8 < &N",
			By(real_archimedean.ExistsNumStrictlyAbove.At(a.TermAs[Real]("real_inv(π) + &8"))),
			Named("N"))
		near := a.Have(
			"from N on, the gamma integral over ⟦2π/(n+1)², "+
				"2π(n+1)²⟧ is within the tail rate of the cut-off one",
			Statement{
				Binders:    "∀n:num.",
				Hypotheses: []string{"N ≤ n"},
				Conclusion: "|«image»(n) - gamma_cutoff(s, n)| ≤ " +
					"real_inv(re(s)) * real_rpow(&(n + 1), -re(s)) + &4 * «bound» * real_rpow(&(n + 1), -&1)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				past := b.Assume()
				large := b.Have(
					"π(n + 1) > 1 and n + 1 > 8",
					"&1 < π * &suc(n) ∧ &8 < &suc(n)",
					ByArith(past, beyond, real_trigonometry.PiBounds))
				nested := b.Have(
					"so ⟦1/(n + 1), n + 1⟧ lies inside ⟦2π/(n + 1)², 2π(n + 1)²⟧, which lies right of 0",
					"&0 < &2 * π * (&1 / &suc(n)) ^ 2 ∧ "+
						"&2 * π * (&1 / &suc(n)) ^ 2 ≤ &1 / &suc(n) ∧ "+
						"&suc(n) ≤ &2 * π * &suc(n) ^ 2",
					ByArith(large, real_trigonometry.PiBounds))
				b.Show(
					"the tail bound",
					By(
						nested,
						rePositive,
						MellinTailBound.At(
							s,
							n,
							b.TermAs[Real]("&2 * π * (&1 / &suc(n)) ^ 2"),
							b.TermAs[Real]("&2 * π * &suc(n) ^ 2"))))
			}))
		image := a.TermAs[Fun[Nat, Complex]]("«image»")
		converges := a.Have(
			"so these gamma integrals tend to Γ(s), as the cut-off ones do",
			"«image» ⟶ euler_gamma(s)",
			By(
				near,
				rePositive,
				real_rpow.PowerRateTendsToZero.At(a.TermAs[Real]("re(s)"), a.TermAs[Real]("&4 * «bound»")),
				EulerGammaMellin.At(s),
				complex_topology.LimitEventualSqueeze.At(
					image,
					a.TermAs[Fun[Nat, Complex]]("λn:num. gamma_cutoff(s, n)"),
					a.TermAs[Fun[Nat, Real]](
						"λn:num. real_inv(re(s)) * real_rpow(&(n + 1), -re(s)) + &4 * «bound» * real_rpow(&(n + 1), -&1)"),
					a.TermAs[Complex]("euler_gamma(s)"),
					a.TermAs[Nat]("N"))))
		a.Do(Simp(Fwd(substituted)))
		a.Show(
			"times the factor 2(2π)^(−s), they tend to the complex gamma factor",
			By(
				converges,
				GammaComplexPlaceDef.At(s),
				complex_topology.LimitConst.At(factor),
				complex_topology.LimitMul.At(
					a.TermAs[Fun[Nat, Complex]]("λn:num. «factor»"),
					image,
					factor,
					a.TermAs[Complex]("euler_gamma(s)"))))
	}),
})}

// GammaFactors — the properties of Γ the Dedekind zeta function uses: its
// reciprocal is entire, its zeros are the points 0, −1, −2, … where the
// continuation divides by zero, it is the gamma integral on the right
// half-plane, it satisfies Γ(s + 1) = sΓ(s) where it is not zero, and the
// complex gamma factor 2(2π)^(−s)Γ(s) is a Gaussian Mellin integral. Each is
// a member of the chapter, cited at s.
var GammaFactors = gammaFactorsThm{family.Add(registry.ProofEntry{
	Name: "GammaFactors",
	Key:  "prop_e844650570909889",
	Reading: "The gamma function has the Mellin integral, the recurrence " +
		"and an entire reciprocal; as a total function it is 0 exactly at 0, " +
		"−1, −2, …, its poles. The complex factor is 2(2π)^(−s)Γ(s).",
	Build: family.Theorem(
		"∀s:complex. "+
			"    holomorphic_on(𝕌, λz:complex. complex_inv(euler_gamma(z))) ∧ "+
			"    (euler_gamma(s) = &0 ⇔ ∃n:num. s = -complex_of_real(&n)) ∧ "+
			"    (&0 < re(s) ⇒ (λn:num. gamma_cutoff(s, n)) ⟶ euler_gamma(s)) ∧ "+
			"    (euler_gamma(s) ≠ &0 ⇒ euler_gamma(s + &1) = s * euler_gamma(s)) ∧ "+
			"    (&0 < re(s) ⇒ "+
			"        (λn:num. "+
			"            complex_integral(λt:real. "+
			"                    complex_of_real(&4 * exp(-(&2 * π * t ^ 2))) * "+
			"                    complex_cpow(complex_of_real(t), s + s - &1), "+
			"                real_of_num(1) / &suc(n), "+
			"                &suc(n))) ⟶ "+
			"        gamma_complex_place(s))",
		func(a *Argument, s *Expr[Complex]) {
			a.Show(
				"each property is a member of the chapter, read at s",
				By(
					ReciprocalGammaContinuation,
					EulerGammaZeros.At(s),
					EulerGammaMellin.At(s),
					EulerGammaRecurrence.At(s),
					GammaComplexPlaceMellin.At(s)))
		}),
})}
