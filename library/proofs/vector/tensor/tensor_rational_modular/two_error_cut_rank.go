package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// TwoErrorCutRank: rational two-error approximation does not raise the rank across a cut — when Y splits across
// the cut U into r separated terms and X is below Y in the rational modular preorder, X splits into r terms
// too. Were the rank a of X across the cut above r, an a × a minor of actual rows and columns, approximated
// at a high power from the powers of Y, would make bounded integer row measurements identify two binary words;
// their difference annihilates the rounded rows, and the scaled integral inverse forces it to vanish by parity.
var TwoErrorCutRank = twoErrorCutRankThm{family.Add(registry.ProofEntry{
	Name: "TwoErrorCutRank",
	Key:  "prop_9e65ba52c26d0b2e",
	Reading: "Every bipartite flattening rank is monotone " +
		"under entrywise two-error tests of bounded map height.",
	Build: family.Sections(Statement{
		Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B). ∀U:set(B). ∀r:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, X)",
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"U ⊆ S",
			"modular_rational(S, X, Y)",
			"modular_cut(S, U, Y, r)",
		},
		Conclusion: "modular_cut(S, U, X, r)",
		Abbrev: Abbrev{
			{
				Name: "mixture",
				Text: "λn m:num. " +
					"λw:(num → complex). " +
					"λL:(num → B → (num → num) → (num → num) → complex). " +
					"λx:(B → num → num). " +
					"    module_sum(complex_add, " +
					"        &0, " +
					"        {i:num | i < m}, " +
					"        λi:num. w(i) * modular_term(S, modular_power(Y, n), L(i), x))",
			},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// ℂ as a ring: the finite-sum laws of rings are read there.
			complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
			// A copy rate below the exponential gap between the candidate ranks: for every multiplier K, eventually
			// K · m · r^n < a^n whenever m ≤ exp(e · n).
			admissibleCopyRateLaw := ctx.Lemma(Statement{
				Binders: "∀a r:num.",
				Hypotheses: []string{
					"r < a",
				},
				Conclusion: "∃e:real. " +
					"    &0 < e ∧ " +
					"    (∀K:real. &0 < K ⇒ ∃N:num. ∀n m:num. N ≤ n ∧ &m ≤ exp(e * &n) ⇒ K * &m * &r ^ n < &a ^ n)",
			},
				func(arg *Argument, a, r *Expr[Nat], rankGap Fact) {
					q, qDef := arg.LetAs[Real]("q", "&2 * &a / (&2 * &r + &1)")
					arg.Take(arg.TermAs[Real]("log(q)"))
					qAboveOne := arg.Have(
						"q exceeds one, as r < a",
						"&1 < q",
						ByArith(rankGap, qDef),
					)
					ratePositive := arg.Have(
						"so the rate log(q) is positive",
						"&0 < log(q)",
						By(qAboveOne, real_exp_log.LogPos.At(q)),
					)
					expLog := arg.Have(
						"and exponentiates back to q",
						"exp(log(q)) = q",
						ByArith(qAboveOne, real_exp_log.ExpLog.At(q)),
					)
					s, sDef := arg.LetAs[Real]("s", "q * &r / &a")
					sRange := arg.Have(
						"the ratio s = q · r / a lies in [0, 1)",
						"&0 ≤ s ∧ s < &1",
						ByArith(rankGap, qDef, sDef),
					)
					sSmall := arg.Have(
						"so |s| < 1",
						"|s| < &1",
						ByArith(sRange),
					)
					powersVanish := arg.Have(
						"and the powers of s tend to zero",
						"(λn:num. s ^ n) ⟶ &0",
						By(sSmall, real_sequences.PowerTendsToZero.At(s)),
					)
					eventually := arg.Unfolded(powersVanish, real_sequences.RealConvergesToDef)
					arg.Show(
						"the rate is positive, and every multiplier is eventually beaten",
						SplitConj(
							Case(
								"the rate is positive",
								By(ratePositive),
							),
							Case(
								"a multiplier K is beaten once s^n < 1 / K",
								Derive(func(b *Argument) {
									b.FixAs[Real]("K")
									KPositive := b.Assume()
									reciprocal := b.Have(
										"1 / K is positive",
										"&0 < &1 / K",
										ByArith(KPositive),
									)
									_, threshold := b.Obtain(
										"from some N on, s^n < 1 / K",
										"∃N:num. ∀n:num. N ≤ n ⇒ |s ^ n - &0| < &1 / K",
										By(eventually.At(b.TermAs[Real]("&1 / K")), reciprocal),
										Named("N"),
									)
									b.Take(b.TermAs[Nat]("N"))
									n := b.FixAs[Nat]("n")
									b.FixAs[Nat]("m")
									bounds := b.Assume()
									small := b.Have(
										"s^n is within 1 / K of zero",
										"|s ^ n - &0| < &1 / K",
										By(threshold.At(n), bounds),
									)
									scaledSmall := b.Have(
										"so K · s^n < 1",
										"K * s ^ n < &1",
										ByArith(KPositive, small),
									)
									expPower := b.Have(
										"exp(log(q) · n) is q^n",
										"exp(log(q) * &n) = q ^ n",
										ByArith(Normalized, expLog, At(real_exp_log.ExpNatMul, n, b.TermAs[Real]("log(q)"))),
									)
									copies := b.Have(
										"so there are at most q^n copies",
										"&m ≤ q ^ n",
										By(Normalized, bounds, expPower),
									)
									aPower := b.Have(
										"a^n is positive",
										"&0 < &a ^ n",
										ByArith(rankGap, At(real_pow.PowPos, b.TermAs[Real]("&a"), n)),
									)
									rPower := b.Have(
										"r^n is nonnegative",
										"&0 ≤ &r ^ n",
										ByArith(At(real_pow.PowNonneg, b.TermAs[Real]("&r"), n)),
									)
									sPower := b.Have(
										"s^n is q^n · r^n / a^n",
										"s ^ n = q ^ n * &r ^ n / &a ^ n",
										By(
											sDef,
											At(real_pow.DivPow, b.TermAs[Real]("q * &r"), b.TermAs[Real]("&a"), n),
											At(real_pow.MulPowDistrib, q, b.TermAs[Real]("&r"), n)),
									)
									gap := b.Have(
										"so K · q^n · r^n < a^n",
										"K * q ^ n * &r ^ n < &a ^ n",
										Derive(func(c *Argument) {
											cleared := c.Have(
												"clear the denominator a^n",
												"q ^ n * &r ^ n = s ^ n * &a ^ n",
												ByArith(aPower, sPower),
											)
											scaled := c.Have(
												"K · s^n < 1 scaled by a^n",
												"K * s ^ n * &a ^ n < &a ^ n",
												ByArith(aPower, scaledSmall),
											)
											c.Show(
												"K · q^n · r^n is K · s^n · a^n",
												Simp(Rev(real_construction.MulAssoc)),
												cleared.Rw(),
												Simp(Fwd(real_construction.MulAssoc)),
												By(scaled),
											)
										}),
									)
									copyBound := b.Have(
										"K · m ≤ K · q^n",
										"K * &m ≤ K * q ^ n",
										ByArith(KPositive, copies),
									)
									scaledCopyBound := b.Have(
										"and K · m · r^n ≤ K · q^n · r^n",
										"K * &m * &r ^ n ≤ K * q ^ n * &r ^ n",
										By(
											copyBound,
											rPower,
											At(
												real_order_ring.LessEqMulRight,
												b.TermAs[Real]("K * &m"),
												b.TermAs[Real]("K * q ^ n"),
												b.TermAs[Real]("&r ^ n"))),
									)
									b.Show(
										"K · m · r^n < a^n",
										ByArith(scaledCopyBound, gap),
									)
								}),
							),
						),
					)
				})
			// Any positive rate eventually beats the identity: n ≤ exp(e · n) from some N on.
			eventualExponentialLaw := ctx.Lemma(Statement{
				Binders: "∀e:real.",
				Hypotheses: []string{
					"&0 < e",
				},
				Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ &n ≤ exp(e * &n)",
			},
				func(a *Argument, e *Expr[Real], ePositive Fact) {
					_, qDef := a.LetAs[Real]("q", "e / &2")
					qPositive := a.Have(
						"the half rate q is positive",
						"&0 < q",
						ByArith(qDef, ePositive),
					)
					qSquarePositive := a.Have(
						"and so is its square",
						"&0 < q * q",
						ByArith(qPositive),
					)
					_, threshold := a.Obtain(
						"past some T, T · q² exceeds one",
						"∃T:num. &1 < &T * (q * q)",
						By(
							qSquarePositive,
							At(real_archimedean.Archimedean, a.TermAs[Real]("q * q"), a.TermAs[Real]("&1"))),
						Named("T"),
					)
					a.Take(a.TermAs[Nat]("T"))
					a.FixAs[Nat]("n")
					beyond := a.Assume()
					square := a.Have(
						"from T on, n · q² is at least one",
						"&1 ≤ &n * (q * q)",
						ByArith(
							beyond,
							qSquarePositive,
							threshold,
							At(
								real_order_ring.LessEqMulRight,
								a.TermAs[Real]("&T"),
								a.TermAs[Real]("&n"),
								a.TermAs[Real]("q * q"))),
					)
					quadratic := a.Have(
						"so n is at most (q · n)²",
						"&n ≤ q * &n * (q * &n)",
						ByArith(
							square,
							At(
								real_order_ring.LessEqMulRight,
								a.TermAs[Real]("&1"),
								a.TermAs[Real]("&n * (q * q)"),
								a.TermAs[Real]("&n"))),
					)
					halves := a.Have(
						"the two half rates make the full rate",
						"q * &n + q * &n = e * &n",
						ByArith(qDef),
					)
					linear := a.Have(
						"q · n is at most exp(q · n)",
						"q * &n ≤ exp(q * &n)",
						ByArith(qPositive, At(real_exp_log.ExpLowerBound, a.TermAs[Real]("q * &n"))),
					)
					squared := a.Have(
						"so (q · n)² is at most exp(q · n)²",
						"q * &n * (q * &n) ≤ exp(q * &n) * exp(q * &n)",
						ByArith(qPositive, linear, real_order_ring.LessEqMul2),
					)
					fullRate := a.Have(
						"which is exp(e · n)",
						"exp(q * &n) * exp(q * &n) = exp(e * &n)",
						By(halves, At(real_exp_log.ExpAdd, a.TermAs[Real]("q * &n"), a.TermAs[Real]("q * &n"))),
					)
					a.Show(
						"chain the three bounds",
						ByArith(quadratic, squared, fullRate),
					)
				})
			// A power of two exceeds a · D at an exponent beyond t.
			highDigitMagnitudeLaw := ctx.Lemma("∀a D t:num. ∃c:num. t < c ∧ a * D < 2 ^ c",
				func(arg *Argument, a, D, t *Expr[Nat]) {
					arg.Take(arg.TermAs[Nat]("a * D + t + 1"))
					arg.Show(
						"a number lies below its power of two",
						ByArith(At(nat_order.LessThanPowTwoSelf, arg.TermAs[Nat]("a * D + t + 1"))),
					)
				})
			// The integers of absolute value at most a^n · H^n fit in a box of 2^((a + H + 2) · n) values.
			integerBoxCountLaw := ctx.Lemma(Statement{
				Binders: "∀a H n:num.",
				Hypotheses: []string{
					"0 < n",
				},
				Conclusion: "2 * a ^ n * H ^ n + 1 ≤ 2 ^ ((a + H + 2) * n)",
			},
				func(arg *Argument, a, H, n *Expr[Nat], nPositive Fact) {
					aBits := arg.Have(
						"a is below its power of two",
						"a ≤ 2 ^ a",
						ByArith(At(nat_order.LessThanPowTwoSelf, a)),
					)
					HBits := arg.Have(
						"and so is H",
						"H ≤ 2 ^ H",
						ByArith(At(nat_order.LessThanPowTwoSelf, H)),
					)
					aPower := arg.Have(
						"so a^n is at most 2^(a · n)",
						"a ^ n ≤ 2 ^ (a * n)",
						By(
							Normalized,
							aBits,
							At(nat_order.PowBaseMonotone, a, arg.TermAs[Nat]("2 ^ a"), n),
							At(nat_arith.PowPow, arg.TermAs[Nat]("2"), a, n)),
					)
					HPower := arg.Have(
						"and H^n at most 2^(H · n)",
						"H ^ n ≤ 2 ^ (H * n)",
						By(
							Normalized,
							HBits,
							At(nat_order.PowBaseMonotone, H, arg.TermAs[Nat]("2 ^ H"), n),
							At(nat_arith.PowPow, arg.TermAs[Nat]("2"), H, n)),
					)
					product := arg.Have(
						"so a^n · H^n is at most 2^(a · n + H · n)",
						"a ^ n * H ^ n ≤ 2 ^ (a * n + H * n)",
						By(
							HPower,
							aPower,
							At(
								nat_order.LessEqMul2,
								arg.TermAs[Nat]("a ^ n"),
								arg.TermAs[Nat]("2 ^ (a * n)"),
								arg.TermAs[Nat]("H ^ n"),
								arg.TermAs[Nat]("2 ^ (H * n)")),
							At(nat_arith.PowAdd, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("a * n"), arg.TermAs[Nat]("H * n"))),
					)
					twoMoreBits := arg.Have(
						"two more bits hold 2 · a^n · H^n + 1",
						"2 * a ^ n * H ^ n + 1 ≤ 4 * 2 ^ (a * n + H * n)",
						ByArith(product, At(nat_arith.PowTwoNonzero, arg.TermAs[Nat]("a * n + H * n"))),
					)
					lengthFits := arg.Have(
						"and a · n + H · n + 2 is at most (a + H + 2) · n, as n is positive",
						"a * n + H * n + 2 ≤ (a + H + 2) * n",
						ByArith(nPositive),
					)
					fourTimes := arg.Have(
						"four times a power of two is the power two places up",
						"4 * 2 ^ (a * n + H * n) = 2 ^ (a * n + H * n + 2)",
						ByArith(
							At(nat_arith.PowAdd, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("a * n + H * n"), arg.TermAs[Nat]("2"))),
					)
					arg.Show(
						"powers of two grow with the exponent",
						ByArith(
							twoMoreBits,
							lengthFits,
							fourTimes,
							At(
								nat_order.PowTwoMonotone,
								arg.TermAs[Nat]("a * n + H * n + 2"),
								arg.TermAs[Nat]("(a + H + 2) * n"))),
					)
				})
			// At a rate e below the gap between the ranks, the integer measurements of K ≤ m · r^n rows, each
			// bounded by a^n · H^n, take fewer than 2^(a^n) values once n is large.
			binaryCountDominatesLaw := ctx.Lemma(Statement{
				Binders: "∀a r:num.",
				Hypotheses: []string{
					"r < a",
				},
				Conclusion: "∃e:real. " +
					"    &0 < e ∧ " +
					"    (∀H:num. ∃N:num. ∀n m K:num. " +
					"        N ≤ n ∧ K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H ^ n + 1) ^ K < 2 ^ a ^ n)",
			},
				func(arg *Argument, a, r *Expr[Nat], rankGap Fact) {
					_, rate := arg.Obtain(
						"a copy rate q below the gap between the ranks",
						"∃q:real. "+
							"    &0 < q ∧ "+
							"    (∀C:real. &0 < C ⇒ ∃N:num. ∀n m:num. N ≤ n ∧ &m ≤ exp(q * &n) ⇒ C * &m * &r ^ n < &a ^ n)",
						By(rankGap, At(admissibleCopyRateLaw, a, r)),
						Named("q"),
					)
					arg.Take(arg.TermAs[Real]("q / &2"))
					arg.Show(
						"half the rate leaves room for the bits of the measurements",
						SplitConj(
							Case(
								"half the rate is positive",
								ByArith(rate),
							),
							Case(
								"for a height bound H, past the thresholds of the multiplier and of the slack",
								Derive(func(b *Argument) {
									H := b.FixAs[Nat]("H")
									rateParts := b.Conjuncts(
										rate,
										"q is positive",
										"q beats every multiplier")
									_, threshold := b.Obtain(
										"past some J the multiplier a + H + 2 is beaten",
										"∃J:num. ∀n m:num. J ≤ n ∧ &m ≤ exp(q * &n) ⇒ &(a + H + 2) * &m * &r ^ n < &a ^ n",
										ByArith(rateParts[1].At(b.TermAs[Real]("&(a + H + 2)"))),
										Named("J"),
									)
									_, slack := b.Obtain(
										"past some T the half rate beats the identity",
										"∃T:num. ∀n:num. T ≤ n ⇒ &n ≤ exp(q / &2 * &n)",
										ByArith(rateParts[0], At(eventualExponentialLaw, b.TermAs[Real]("q / &2"))),
										Named("T"),
									)
									b.Take(b.TermAs[Nat]("J + T + 1"))
									n := b.FixAs[Nat]("n")
									m := b.FixAs[Nat]("m")
									K := b.FixAs[Nat]("K")
									bounds := b.Conjuncts(
										b.Assume(),
										"n is past both thresholds",
										"there are at most m · r^n rows",
										"m is at most exp(q n / 2)")
									nSmall := b.Have(
										"n is at most exp(q n / 2)",
										"&n ≤ exp(q / &2 * &n)",
										ByArith(slack.At(n), bounds[0]),
									)
									halves := b.Have(
										"the two half rates make the rate",
										"q / &2 * &n + q / &2 * &n = q * &n",
										ByArith(),
									)
									mnSmall := b.Have(
										"so m · n is at most exp(q n)",
										"&(m * n) ≤ exp(q * &n)",
										ByArith(
											bounds[2],
											nSmall,
											halves,
											At(
												real_order_ring.LessEqMul2,
												b.TermAs[Real]("&m"),
												b.TermAs[Real]("exp(q / &2 * &n)"),
												b.TermAs[Real]("&n"),
												b.TermAs[Real]("exp(q / &2 * &n)")),
											At(
												real_exp_log.ExpAdd,
												b.TermAs[Real]("q / &2 * &n"),
												b.TermAs[Real]("q / &2 * &n")),
											At(real_construction.OfNumMul, m, n)),
									)
									beaten := b.Have(
										"so the multiplier a + H + 2 is beaten at m · n copies",
										"&(a + H + 2) * &(m * n) * &r ^ n < &a ^ n",
										ByArith(threshold.At(n, b.TermAs[Nat]("m * n")), mnSmall, bounds[0]),
									)
									beatenInN := b.Have(
										"read in ℕ",
										"(a + H + 2) * (m * n) * r ^ n < a ^ n",
										By(
											beaten,
											At(real_pow.OfNumPow, r, n),
											At(real_pow.OfNumPow, a, n),
											At(real_construction.OfNumMul, b.TermAs[Nat]("a + H + 2"), b.TermAs[Nat]("m * n")),
											At(
												real_construction.OfNumMul,
												b.TermAs[Nat]("(a + H + 2) * (m * n)"),
												b.TermAs[Nat]("r ^ n")),
											At(
												real_order_ring.OfNumLessThan,
												b.TermAs[Nat]("(a + H + 2) * (m * n) * r ^ n"),
												b.TermAs[Nat]("a ^ n"))),
									)
									rowsBound := b.Have(
										"the K rows need at most (a + H + 2) · n · m · r^n bits",
										"(a + H + 2) * n * K ≤ (a + H + 2) * n * (m * r ^ n)",
										ByArith(
											bounds[1],
											At(
												nat_order.LessEqMul2,
												b.TermAs[Nat]("(a + H + 2) * n"),
												b.TermAs[Nat]("(a + H + 2) * n"),
												K,
												b.TermAs[Nat]("m * r ^ n"))),
									)
									fewBits := b.Have(
										"so fewer than a^n bits",
										"(a + H + 2) * n * K < a ^ n",
										ByArith(rowsBound, beatenInN),
									)
									box := b.Have(
										"each measurement takes one of 2^((a + H + 2) · n) values",
										"2 * a ^ n * H ^ n + 1 ≤ 2 ^ ((a + H + 2) * n)",
										ByArith(bounds[0], At(integerBoxCountLaw, a, H, n)),
									)
									measurements := b.Have(
										"so the K measurements take at most 2^((a + H + 2) · n · K) values",
										"(2 * a ^ n * H ^ n + 1) ^ K ≤ 2 ^ ((a + H + 2) * n * K)",
										By(
											box,
											At(
												nat_order.PowBaseMonotone,
												b.TermAs[Nat]("2 * a ^ n * H ^ n + 1"),
												b.TermAs[Nat]("2 ^ ((a + H + 2) * n)"),
												K),
											At(nat_arith.PowPow, b.TermAs[Nat]("2"), b.TermAs[Nat]("(a + H + 2) * n"), K)),
									)
									b.Show(
										"fewer than the 2^(a^n) binary words",
										ByArith(
											measurements,
											fewBits,
											At(
												nat_order.LessThanPow,
												b.TermAs[Nat]("2"),
												b.TermAs[Nat]("(a + H + 2) * n * K"),
												b.TermAs[Nat]("a ^ n"))),
									)
								}),
							),
						),
					)
				})
			// a^n entries, each off by at most (D / 2^c)^n, add up to an error below one once a · D < 2^c.
			aggregateEntryToleranceLaw := ctx.Lemma(Statement{
				Binders: "∀a D c n:num.",
				Hypotheses: []string{
					"a * D < 2 ^ c",
					"0 < n",
				},
				Conclusion: "&(a ^ n) * (&D / &2 ^ c) ^ n < &1",
			},
				func(arg *Argument, a, D, c, n *Expr[Nat], precision, nPositive Fact) {
					denominator := arg.Have(
						"2^c is positive",
						"&0 < &2 ^ c",
						ByArith(real_pow.PowPos),
					)
					precisionInR := arg.Have(
						"a · D < 2^c, read in ℝ",
						"&a * &D < &2 ^ c",
						By(
							precision,
							At(real_order_ring.OfNumLessThan, arg.TermAs[Nat]("a * D"), arg.TermAs[Nat]("2 ^ c")),
							At(real_construction.OfNumMul, a, D),
							At(real_pow.OfNumPow, arg.TermAs[Nat]("2"), c)),
					)
					oneFactor := arg.Have(
						"so a · D / 2^c lies in [0, 1)",
						"&0 ≤ &a * (&D / &2 ^ c) ∧ &a * (&D / &2 ^ c) < &1",
						ByArith(denominator, precisionInR),
					)
					powered := arg.Have(
						"and so does its positive power",
						"(&a * (&D / &2 ^ c)) ^ n < &1",
						ByArith(
							nPositive,
							oneFactor,
							At(real_pow.PowMonoBaseStrict, arg.TermAs[Real]("&a * (&D / &2 ^ c)"), arg.TermAs[Real]("&1"), n),
							At(real_pow.OnePow, n)),
					)
					arg.Show(
						"which is a^n · (D / 2^c)^n",
						By(
							powered,
							At(real_pow.MulPowDistrib, arg.TermAs[Real]("&a"), arg.TermAs[Real]("&D / &2 ^ c"), n),
							At(real_pow.OfNumPow, a, n)),
					)
				})
			// Summands padded with zero from a on drop out of a sum below r.
			removePaddedSummandsLaw := ctx.Lemma(Statement{
				Binders: "∀a r:num. ∀F G:(num → complex).",
				Hypotheses: []string{
					"a ≤ r",
				},
				Conclusion: "module_sum(complex_add, " +
					"    &0, " +
					"    {i:num | i < r}, " +
					"    λi:num. COND(i < a, F(i), &0) * G(i)) = " +
					"module_sum(complex_add, &0, {i:num | i < a}, λi:num. F(i) * G(i))",
			},
				func(arg *Argument, a, r *Expr[Nat], F, G *Arrow[Nat, Complex], aBelowR Fact) {
					finiteR := arg.Have(
						"the numbers below r are finitely many",
						"finite({i:num | i < r})",
						By(At(num_segment.FiniteBelowStrict, r)),
					)
					within := arg.Have(
						"the numbers below a are among them",
						"{i:num | i < a} ⊆ {i:num | i < r}",
						BySets(Normalized, aBelowR, nat_order.LessThanLessEqTrans),
					)
					padded := arg.Have(
						"the terms from a to r are zero",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < r}",
								"i ∉ {i:num | i < a}",
							},
							Conclusion: "COND(i < a, F(i), complex_of_real(&0)) * G(i) = complex_of_real(&0)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							between := b.Assume()

							notBelow := b.Have(
								"i is not below a",
								"¬(i < a)",
								BySets(between),
							)
							b.Show(
								"so the padded factor is zero",
								BySets(
									Normalized,
									notBelow,
									At(comm_ring.MulLeftZeroOn.Read(complex_field.CommRingOn), G.Apply(i))),
							)
						}),
					)
					shortened := arg.Have(
						"so the sum stops at a",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λi:num. COND(i < a, F(i), complex_of_real(&0)) * G(i)) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < a}, "+
							"    λi:num. COND(i < a, F(i), complex_of_real(&0)) * G(i))",
						BySets(
							Normalized,
							padded,
							finiteR,
							within,
							At(
								finite_sum.ModuleSumSupport.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								arg.TermAs[Set[Nat]]("{i:num | i < r}"),
								arg.TermAs[Set[Nat]]("{i:num | i < a}"),
								arg.TermAs[Fun[Nat, Complex]]("λi:num. COND(i < a, F(i), complex_of_real(&0)) * G(i)"))),
					)
					unpadded := arg.Have(
						"so the terms below a are F(i) · G(i)",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < a}, "+
							"    λi:num. COND(i < a, F(i), complex_of_real(&0)) * G(i)) = "+
							"module_sum(complex_add, &0, {i:num | i < a}, λi:num. F(i) * G(i))",
						BySets(
							Normalized,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								arg.TermAs[Set[Nat]]("{i:num | i < a}"),
								arg.TermAs[Fun[Nat, Complex]]("λi:num. COND(i < a, F(i), complex_of_real(&0)) * G(i)"),
								arg.TermAs[Fun[Nat, Complex]]("λi:num. F(i) * G(i)"))),
					)
					arg.Show(
						"chain the two equations",
						By(unpadded, shortened),
					)
				})
			finiteUniformNaturalBoundLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀f:(A → real).",
				Hypotheses: []string{
					"finite(S)",
				},
				Conclusion: "∃H:num. 0 < H ∧ (∀x:A. x ∈ S ⇒ f(x) ≤ &H)",
			},
				func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Real], finiteS Fact) {
					a.Do(
						ByInduction(finite_set.FiniteInductFresh.Inst[A](), finiteS,
							Case(
								"over the empty set the bound 1 serves",
								Witness(a.TermAs[Nat]("1")),
								SplitConj(
									Case(
										"1 is positive",
										ByArith(),
									),
									Case(
										"and there is no term to bound",
										BySets(),
									),
								),
							),
							Case(
								"a new point x adds a natural bound N of f(x) to the bound H on the rest",
								Derive(func(b *Argument) {
									b.FixAs[A]("x")
									b.FixAs[Set[A]]("s")
									step := b.Assume()

									stepParts := b.Conjuncts(
										step,
										"f is bounded on s",
										"x is new",
										"s is finite")
									_, boundedOnS := b.UnpackAs[Nat](stepParts[0], "H")
									bound := b.Conjuncts(
										boundedOnS,
										"H is positive",
										"H bounds f on s")
									_, atX := b.ObtainAs[Nat](
										"f(x) lies below a natural number N",
										"∃N:num. f(x) ≤ &N",
										By(At(real_archimedean.ExistsNumAbove, b.TermAs[Real]("f(x)"))),
									)
									b.Take(b.TermAs[Nat]("H + N"))
									b.Show(
										"H + N bounds f on insert(x, s)",
										SplitConj(
											Case(
												"H + N is positive",
												ByArith(bound[0]),
											),
											Case(
												"a point of insert(x, s) is x or a point of s",
												Derive(func(c *Argument) {
													y := c.FixAs[A]("y")
													yIn := c.Assume()

													c.Cases(c.TermAs[Bool]("y = x"))
													c.When(
														"at x, N bounds the term",
														func(d *Argument, isX Fact) {
															d.Show(
																"f(x) ≤ N ≤ H + N",
																ByArith(Normalized, isX, atX))
														})
													c.Otherwise(
														"elsewhere, y lies in s, and H bounds the term",
														func(d *Argument, notX Fact) {
															inS := d.Have(
																"y lies in s",
																"y ∈ s",
																BySets(yIn, notX),
															)
															d.Show(
																"f(y) ≤ H ≤ H + N",
																ByArith(Normalized, inS, bound[1].At(y)))
														})
												}),
											),
										),
									)
								}),
							),
						),
					)
				})
			// A weighted double sum of products of integers of ℂ is an integer of ℂ, its absolute value bounded by
			// folding the bounds of the weights, the scalars and the factors.
			integralApproximationFoldLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(D). " +
					"∀J:set(B). " +
					"∀M:set(A). " +
					"∀a:(A → complex). " +
					"∀b:(B → complex). " +
					"∀L:(A → B → D → complex). " +
					"∀u v:real.",
				Hypotheses: []string{
					"finite(S)",
					"finite(J)",
					"finite(M)",
					"&0 ≤ u",
					"&0 ≤ v",
					"∀i:A. i ∈ M ⇒ a(i) ∈ integer_image(complex_ring) ∧ |a(i)| ≤ v",
					"∀j:B. j ∈ J ⇒ b(j) ∈ integer_image(complex_ring) ∧ |b(j)| ≤ u",
					"∀i:A. ∀j:B. ∀s:D. " +
						"    i ∈ M ∧ j ∈ J ∧ s ∈ S ⇒ L(i, j, s) ∈ integer_image(complex_ring) ∧ |L(i, j, s)| ≤ v",
				},
				Conclusion: "module_sum(complex_add, " +
					"    &0, " +
					"    M, " +
					"    λi:A. " +
					"        a(i) * " +
					"        module_sum(complex_add, " +
					"            &0, " +
					"            J, " +
					"            λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))) ∈ " +
					"integer_image(complex_ring) ∧ " +
					"|module_sum(complex_add, " +
					"        &0, " +
					"        M, " +
					"        λi:A. " +
					"            a(i) * " +
					"            module_sum(complex_add, " +
					"                &0, " +
					"                J, " +
					"                λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))))| ≤ " +
					"&card(M) * (v * (&card(J) * (u * v ^ card(S))))",
			},
				func(
					arg *Argument,
					S *Expr[Set[D]],
					J *Expr[Set[B]],
					M *Expr[Set[A]],
					a *Arrow[A, Complex],
					b *Arrow[B, Complex],
					L *Expr[Fun3[A, B, D, Complex]],
					u, v *Expr[Real],
					finiteS, finiteJ, finiteM, uNonnegative, vNonnegative, weights, scalars, maps Fact,
				) {
					productBound := arg.Have(
						"the product of the factors over S is an integer of absolute value at most v^card(S)",
						Statement{
							Binders: "∀i:A. ∀j:B.",
							Hypotheses: []string{
								"i ∈ M",
								"j ∈ J",
							},
							Conclusion: "module_sum(complex_mul, &1, S, λs:D. L(i, j, s)) ∈ integer_image(complex_ring) ∧ " +
								"|module_sum(complex_mul, &1, S, λs:D. L(i, j, s))| ≤ v ^ card(S)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							j := c.FixAs[B]("j")
							indices := c.Conjuncts(
								c.Assume(),
								"i lies in M",
								"j lies in J")
							c.Show(
								"a finite product of integers bounded by v",
								By(
									finiteS,
									vNonnegative,
									indices[0],
									indices[1],
									maps.At(i, j),
									IntegerFoldBounds.At(S, c.TermAs[Fun[D, Complex]]("λs:D. L(i, j, s)"), v)),
							)
						}),
					)
					scaledProductBound := arg.Have(
						"times b(j), it is an integer of absolute value at most u · v^card(S)",
						"∀i:A. "+
							"    i ∈ M ⇒ "+
							"    ∀j:B. "+
							"        j ∈ J ⇒ "+
							"        (λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j) ∈ "+
							"        integer_image(complex_ring) ∧ "+
							"        |(λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j)| ≤ u * v ^ card(S)",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							inM := c.Assume()
							j := c.FixAs[B]("j")
							inJ := c.Assume()
							c.Show(
								"a product of two bounded integers",
								By(
									inM,
									inJ,
									productBound.At(i, j),
									scalars.At(j),
									IntegerProductBound.At(
										c.TermAs[Complex]("b(j)"),
										c.TermAs[Complex]("module_sum(complex_mul, &1, S, λs:D. L(i, j, s))"),
										u,
										c.TermAs[Real]("v ^ card(S)"))),
							)
						}),
					)
					innerNonnegative := arg.Have(
						"that bound is nonnegative",
						"&0 ≤ u * v ^ card(S)",
						ByArith(Normalized, uNonnegative, vNonnegative, real_pow.PowNonneg),
					)
					innerSum := arg.Have(
						"so the sum over J is an integer of absolute value at most card(J) · u · v^card(S)",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ M",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    J, " +
								"    λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))) ∈ " +
								"integer_image(complex_ring) ∧ " +
								"|module_sum(complex_add, " +
								"        &0, " +
								"        J, " +
								"        λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))| ≤ " +
								"&card(J) * (u * v ^ card(S))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							inM := c.Assume()
							c.Show(
								"a finite sum of bounded integers",
								By(
									inM,
									finiteJ,
									innerNonnegative,
									scaledProductBound.At(i),
									IntegerFoldBounds.At(
										J,
										c.TermAs[Fun[B, Complex]]("λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))"),
										c.TermAs[Real]("u * v ^ card(S)"))),
							)
						}),
					)
					weighted := arg.Have(
						"times a(i), it is an integer of absolute value at most v · card(J) · u · v^card(S)",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ M",
							},
							Conclusion: "a(i) * " +
								"module_sum(complex_add, &0, J, λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))) ∈ " +
								"integer_image(complex_ring) ∧ " +
								"|a(i) * " +
								"    module_sum(complex_add, " +
								"        &0, " +
								"        J, " +
								"        λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))| ≤ " +
								"v * (&card(J) * (u * v ^ card(S)))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							inM := c.Assume()
							c.Show(
								"a product of two bounded integers",
								By(
									inM,
									weights.At(i),
									innerSum.At(i),
									IntegerProductBound.At(
										c.TermAs[Complex]("a(i)"),
										c.TermAs[Complex](
											"module_sum(complex_add, &0, J, λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))"),
										v,
										c.TermAs[Real]("&card(J) * (u * v ^ card(S))"))),
							)
						}),
					)
					weightedNonnegative := arg.Have(
						"that bound is nonnegative",
						"&0 ≤ v * (&card(J) * (u * v ^ card(S)))",
						ByArith(Normalized, vNonnegative, innerNonnegative),
					)
					arg.Show(
						"so the sum over M is an integer of absolute value at most card(M) times that bound",
						By(
							finiteM,
							weightedNonnegative,
							weighted,
							IntegerFoldBounds.At(
								M,
								arg.TermAs[Fun[A, Complex]](
									"λi:A. "+
										"    a(i) * "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        J, "+
										"        λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))"),
								arg.TermAs[Real]("v * (&card(J) * (u * v ^ card(S)))"))),
					)
				})
			// The scales w on the weights, d on the scalars and w on each factor come out of the double sum as
			// w · d · w^card(S).
			distributeCommonScaleLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(D). " +
					"∀J:set(B). " +
					"∀M:set(A). " +
					"∀a:(A → complex). " +
					"∀b:(B → complex). " +
					"∀L:(A → B → D → complex). " +
					"∀d w:complex.",
				Hypotheses: []string{
					"finite(S)",
					"finite(J)",
					"finite(M)",
				},
				Conclusion: "w * " +
					"(d * monoid_pow(complex_mul, &1, w, card(S))) * " +
					"module_sum(complex_add, " +
					"    &0, " +
					"    M, " +
					"    λi:A. " +
					"        a(i) * " +
					"        module_sum(complex_add, " +
					"            &0, " +
					"            J, " +
					"            λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))) = " +
					"module_sum(complex_add, " +
					"    &0, " +
					"    M, " +
					"    λi:A. " +
					"        (λi:A. w * a(i))(i) * " +
					"        module_sum(complex_add, " +
					"            &0, " +
					"            J, " +
					"            λj:B. " +
					"                (λj:B. d * b(j))(j) * " +
					"                module_sum(complex_mul, " +
					"                    &1, " +
					"                    S, " +
					"                    λs:D. (λi:A. λj:B. λs:D. w * L(i, j, s))(i, j, s))))",
			},
				func(
					arg *Argument,
					S *Expr[Set[D]],
					J *Expr[Set[B]],
					M *Expr[Set[A]],
					a *Arrow[A, Complex],
					b *Arrow[B, Complex],
					L *Expr[Fun3[A, B, D, Complex]],
					d, w *Expr[Complex],
					finiteS, finiteJ, finiteM Fact,
				) {
					scaleOut := arg.Have(
						"w comes out of the product over S as w^card(S)",
						"∀i:A. ∀j:B. "+
							"    module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s)) = "+
							"    monoid_pow(complex_mul, &1, w, card(S)) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))",
						By(finiteS, Where(ConstantFactorProduct, "d", w).Where("S", S)),
					)
					termScaled := arg.Have(
						"so each term of the inner sum is d · w^card(S) times the unscaled term",
						"∀i:A. ∀j:B. "+
							"    (λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s)))(j) = "+
							"    d * "+
							"    monoid_pow(complex_mul, &1, w, card(S)) * "+
							"    (λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j)",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							j := c.FixAs[B]("j")
							c.Show(
								"interchange the middle factors",
								By(
									scaleOut.At(i, j),
									At(
										comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)),
										d,
										c.TermAs[Complex]("b(j)"),
										c.TermAs[Complex]("monoid_pow(complex_mul, &1, w, card(S))"),
										c.TermAs[Complex]("module_sum(complex_mul, &1, S, λs:D. L(i, j, s))"))),
							)
						}),
					)
					innerScaled := arg.Have(
						"so d · w^card(S) comes out of the inner sum",
						"∀i:A. "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        J, "+
							"        λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s))) = "+
							"    d * "+
							"    monoid_pow(complex_mul, &1, w, card(S)) * "+
							"    module_sum(complex_add, &0, J, λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							distributed := c.Have(
								"d · w^card(S) distributes over the inner sum",
								"d * "+
									"monoid_pow(complex_mul, &1, w, card(S)) * "+
									"module_sum(complex_add, &0, J, λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. "+
									"        d * "+
									"        monoid_pow(complex_mul, &1, w, card(S)) * "+
									"        (λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j))",
								By(
									finiteJ,
									ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
										J,
										c.TermAs[Complex]("d * monoid_pow(complex_mul, &1, w, card(S))"),
										c.TermAs[Fun[B, Complex]]("λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))")),
									set_basic.InUniv),
							)
							termwise := c.Have(
								"and the scaled inner sum is that sum term by term",
								"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. "+
									"        d * "+
									"        monoid_pow(complex_mul, &1, w, card(S)) * "+
									"        (λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j))",
								By(
									termScaled.At(i),
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
										c.TermAs[Op[Complex]]("complex_add"),
										c.TermAs[Complex]("complex_of_real(&0)"),
										J,
										c.TermAs[Fun[B, Complex]](
											"λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s))"),
										c.TermAs[Fun[B, Complex]](
											"λj:B. "+
												"    d * "+
												"    monoid_pow(complex_mul, &1, w, card(S)) * "+
												"    (λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))(j)"))),
							)
							c.Show(
								"chain the two equations",
								By(distributed, termwise),
							)
						}),
					)
					outerDistributed := arg.Have(
						"the whole scale distributes over the outer sum",
						"w * "+
							"(d * monoid_pow(complex_mul, &1, w, card(S))) * "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:A. "+
							"        a(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:A. "+
							"        w * "+
							"        (d * monoid_pow(complex_mul, &1, w, card(S))) * "+
							"        (λi:A. "+
							"            a(i) * "+
							"            module_sum(complex_add, "+
							"                &0, "+
							"                J, "+
							"                λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))))(i))",
						By(
							finiteM,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								M,
								arg.TermAs[Complex]("w * (d * monoid_pow(complex_mul, &1, w, card(S)))"),
								arg.TermAs[Fun[A, Complex]](
									"λi:A. "+
										"    a(i) * "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        J, "+
										"        λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))")),
							set_basic.InUniv),
					)
					outerTerms := arg.Have(
						"in each outer term w joins a(i) and the rest goes inside",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ M",
							},
							Conclusion: "(λi:A. " +
								"    w * " +
								"    (d * monoid_pow(complex_mul, &1, w, card(S))) * " +
								"    (λi:A. " +
								"        a(i) * " +
								"        module_sum(complex_add, " +
								"            &0, " +
								"            J, " +
								"            λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))))(i))(i) = " +
								"(λi:A. " +
								"    w * " +
								"    a(i) * " +
								"    module_sum(complex_add, " +
								"        &0, " +
								"        J, " +
								"        λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s))))(i)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							c.Assume()
							c.Show(
								"interchange the middle factors and scale the inner sum",
								By(
									innerScaled.At(i),
									At(
										comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)),
										w,
										c.TermAs[Complex]("d * monoid_pow(complex_mul, &1, w, card(S))"),
										c.TermAs[Complex]("a(i)"),
										c.TermAs[Complex](
											"module_sum(complex_add, &0, J, λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s)))"))),
							)
						}),
					)
					termwise := arg.Have(
						"so the outer sum is the scaled double sum term by term",
						"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:A. "+
							"        w * "+
							"        (d * monoid_pow(complex_mul, &1, w, card(S))) * "+
							"        (λi:A. "+
							"            a(i) * "+
							"            module_sum(complex_add, "+
							"                &0, "+
							"                J, "+
							"                λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))))(i)) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:A. "+
							"        w * "+
							"        a(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s))))",
						By(
							outerTerms,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()).At(
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								M,
								arg.TermAs[Fun[A, Complex]](
									"λi:A. "+
										"    w * "+
										"    (d * monoid_pow(complex_mul, &1, w, card(S))) * "+
										"    (λi:A. "+
										"        a(i) * "+
										"        module_sum(complex_add, "+
										"            &0, "+
										"            J, "+
										"            λj:B. b(j) * module_sum(complex_mul, &1, S, λs:D. L(i, j, s))))(i)"),
								arg.TermAs[Fun[A, Complex]](
									"λi:A. "+
										"    w * "+
										"    a(i) * "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        J, "+
										"        λj:B. d * b(j) * module_sum(complex_mul, &1, S, λs:D. w * L(i, j, s)))"))),
					)
					arg.Show(
						"chain the distribution and the termwise scaling",
						By(outerDistributed, termwise),
					)
				})
			// m ≤ exp(e · n) copies number at most C^n once exp(e) ≤ C.
			copiesBoundedByNaturalPowerLaw := ctx.Lemma(Statement{
				Binders: "∀e:real. ∀C m n:num.",
				Hypotheses: []string{
					"exp(e) ≤ &C",
					"&m ≤ exp(e * &n)",
				},
				Conclusion: "&m ≤ &C ^ n",
			},
				func(arg *Argument, e *Expr[Real], C, m, n *Expr[Nat], rateBound, copies Fact) {
					power := arg.Have(
						"exp(e · n) is exp(e)^n",
						"exp(e * &n) = exp(e) ^ n",
						ByArith(Normalized, At(real_exp_log.ExpNatMul, n, e)),
					)
					powerBound := arg.Have(
						"which is at most C^n",
						"exp(e) ^ n ≤ &C ^ n",
						ByArith(Normalized, rateBound, real_pow.PowMonoBase, At(real_exp_log.ExpPositive, e)),
					)
					arg.Show(
						"chain the bounds",
						ByArith(Normalized, power, copies, powerBound),
					)
				})
			// Scaled by the window denominators, a mixture of modular terms with windowed weights and maps is an
			// integer of ℂ of bounded absolute value.
			integralApproximationEntriesLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(B). " +
					"∀Y:site_tensor(complex, B). " +
					"∀m h:num. " +
					"∀a:(num → complex). " +
					"∀L:(num → B → (num → num) → (num → num) → complex). " +
					"∀d:complex. " +
					"∀u:real. " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"finite(S)",
					"finite(modular_indices(S, Y))",
					"&0 ≤ u",
					"∀i:num. i < m ⇒ modular_window(modular_base, h, a(i)) ∧ modular_maps(modular_base, S, h, L(i))",
					"∀y:(B → num → num). " +
						"    y ∈ modular_indices(S, Y) ⇒ " +
						"    d * Y.coeff(y) ∈ integer_image(complex_ring) ∧ |d * Y.coeff(y)| ≤ u",
				},
				Conclusion: "&(&2 ^ h) * " +
					"(d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S))) * " +
					"module_sum(complex_add, &0, {i:num | i < m}, λi:num. a(i) * modular_term(S, Y, L(i), x)) ∈ " +
					"integer_image(complex_ring) ∧ " +
					"|&(&2 ^ h) * " +
					"    (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S))) * " +
					"    module_sum(complex_add, &0, {i:num | i < m}, λi:num. a(i) * modular_term(S, Y, L(i), x))| ≤ " +
					"&m * (&2 ^ h * &2 ^ h * (&card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S))))",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					Y *Expr[SiteTensor[Complex, B]],
					m, h *Expr[Nat],
					a *Arrow[Nat, Complex],
					L *Expr[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]],
					d *Expr[Complex],
					u *Expr[Real],
					x *Arrow2[B, Nat, Nat],
					finiteS, finiteIndices, uNonnegative, windows, cleared Fact,
				) {
					J, JDef := arg.LetAs[Set[Fun2[B, Nat, Nat]]]("J", "modular_indices(S, Y)")
					M, MDef := arg.LetAs[Set[Nat]]("M", "{i:num | i < m}")
					w, wDef := arg.LetAs[Complex]("w", "complex_of_real(&2 ^ h)")
					v, vDef := arg.LetAs[Real]("v", "&2 ^ h * &2 ^ h")
					copies := arg.Conjuncts(
						arg.Have(
							"there are m copies",
							"finite(M) ∧ card(M) = m",
							By(
								MDef,
								At(num_segment.HasSizeBelowStrict, m),
								cardinality.HasSizeDef.Inst[Nat]().At(arg.TermAs[Set[Nat]]("{i:num | i < m}"), m)),
						),
						"the copies are finitely many",
						"m of them")
					vNonnegative := arg.Have(
						"the bound v is nonnegative",
						"&0 ≤ v",
						ByArith(Normalized, vDef, real_pow.PowNonneg.At(arg.TermAs[Real]("&2"), h)),
					)
					weightsCleared := arg.Have(
						"w clears each weight to an integer of absolute value at most v",
						"∀i:num. i ∈ M ⇒ w * a(i) ∈ integer_image(complex_ring) ∧ |w * a(i)| ≤ v",
						BySets(Normalized, wDef, vDef, MDef, windows, At(ScaledWindow, h)),
					)
					mapsCleared := arg.Have(
						"w clears each local value to an integer of absolute value at most v",
						Statement{
							Binders: "∀i:num. ∀s:B. ∀y:(B → num → num).",
							Hypotheses: []string{
								"i ∈ M",
								"s ∈ S",
							},
							Conclusion: "w * L(i, s, x(s), y(s)) ∈ integer_image(complex_ring) ∧ |w * L(i, s, x(s), y(s))| ≤ v",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							s := b.FixAs[B]("s")
							b.FixAs[Fun2[B, Nat, Nat]]("y")
							place := b.Conjuncts(
								b.Assume(),
								"i is a copy",
								"s is a site")
							inWindow := b.Have(
								"the local value lies in the window of height h",
								"modular_window(modular_base, h, L(i, s, x(s), y(s)))",
								Derive(func(c *Argument) {
									below := c.Have(
										"i is below m",
										"i < m",
										BySets(place[0], MDef),
									)
									mapWindows := c.Have(
										"so the i-th local maps take values in windows of height h",
										"modular_maps(modular_base, S, h, L(i))",
										By(below, windows.At(i)),
									)
									c.Show(
										"at the site s",
										mapWindows.Simp(Fwd(ModularMapsDef)),
										By(place[1], mapWindows.At(s, c.TermAs[Fun[Nat, Nat]]("x(s)"), c.TermAs[Fun[Nat, Nat]]("y(s)"))),
									)
								}),
							)
							b.Show(
								"a scalar in a window of height h is cleared by 2^h",
								By(inWindow, wDef, vDef, ScaledWindow.At(h, b.TermAs[Complex]("L(i, s, x(s), y(s))"))),
							)
						}),
					)
					scaledBounded := arg.Have(
						"so the mixture with every weight, scalar and local value scaled is a bounded integer",
						"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:num. "+
							"        (λi:num. w * a(i))(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:(B → num → num). "+
							"                (λy:(B → num → num). d * Y.coeff(y))(j) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    S, "+
							"                    λs:B. "+
							"                        (λi:num. λy:(B → num → num). λs:B. w * L(i, s, x(s), y(s)))(i, "+
							"                            j, "+
							"                            s)))) ∈ "+
							"integer_image(complex_ring) ∧ "+
							"|module_sum(complex_add, "+
							"        &0, "+
							"        M, "+
							"        λi:num. "+
							"            (λi:num. w * a(i))(i) * "+
							"            module_sum(complex_add, "+
							"                &0, "+
							"                J, "+
							"                λj:(B → num → num). "+
							"                    (λy:(B → num → num). d * Y.coeff(y))(j) * "+
							"                    module_sum(complex_mul, "+
							"                        &1, "+
							"                        S, "+
							"                        λs:B. "+
							"                            (λi:num. λy:(B → num → num). λs:B. w * L(i, s, x(s), y(s)))(i, "+
							"                                j, "+
							"                                s))))| ≤ "+
							"&card(M) * (v * (&card(J) * (u * v ^ card(S))))",
						By(
							finiteS,
							finiteIndices,
							copies[0],
							cleared,
							mapsCleared,
							weightsCleared,
							uNonnegative,
							vNonnegative,
							At(
								ctx.AtTypeVars(
									integralApproximationFoldLaw,
									TypeBinder.BindA[Nat](),
									TypeBinder.BindB[Fun2[B, Nat, Nat]](),
									TypeBinder.BindD[B]()),
								S,
								J,
								M,
								arg.TermAs[Fun[Nat, Complex]]("λi:num. w * a(i)"),
								arg.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("λy:(B → num → num). d * Y.coeff(y)"),
								arg.TermAs[Fun3[Nat, Fun2[B, Nat, Nat], B, Complex]](
									"λi:num. λy:(B → num → num). λs:B. w * L(i, s, x(s), y(s))"),
								u,
								v)),
					)
					scalesOut := arg.Have(
						"the scales come out of the scaled mixture",
						"w * "+
							"(d * monoid_pow(complex_mul, &1, w, card(S))) * "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:num. "+
							"        (λi:num. a(i))(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:(B → num → num). "+
							"                (λy:(B → num → num). Y.coeff(y))(j) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    S, "+
							"                    λs:B. (λi:num. λy:(B → num → num). λs:B. L(i, s, x(s), y(s)))(i, j, s)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:num. "+
							"        (λi:num. w * a(i))(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:(B → num → num). "+
							"                (λy:(B → num → num). d * Y.coeff(y))(j) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    S, "+
							"                    λs:B. (λi:num. λy:(B → num → num). λs:B. w * L(i, s, x(s), y(s)))(i, j, s))))",
						By(
							finiteS,
							finiteIndices,
							copies[0],
							At(
								ctx.AtTypeVars(
									distributeCommonScaleLaw,
									TypeBinder.BindA[Nat](),
									TypeBinder.BindB[Fun2[B, Nat, Nat]](),
									TypeBinder.BindD[B]()),
								S,
								J,
								M,
								arg.TermAs[Fun[Nat, Complex]]("λi:num. a(i)"),
								arg.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("λy:(B → num → num). Y.coeff(y)"),
								arg.TermAs[Fun3[Nat, Fun2[B, Nat, Nat], B, Complex]](
									"λi:num. λy:(B → num → num). λs:B. L(i, s, x(s), y(s))"),
								d,
								w)),
					)
					expanded := arg.Have(
						"the mixture is the unscaled double sum",
						"module_sum(complex_add, &0, M, λi:num. a(i) * modular_term(S, Y, L(i), x)) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    M, "+
							"    λi:num. "+
							"        (λi:num. a(i))(i) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:(B → num → num). "+
							"                (λy:(B → num → num). Y.coeff(y))(j) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    S, "+
							"                    λs:B. (λi:num. λy:(B → num → num). λs:B. L(i, s, x(s), y(s)))(i, j, s))))",
						Simp(Fwd(ModularTermDef)),
						By(JDef),
					)
					arg.Show(
						"so the scaled mixture is that bounded integer",
						By(scalesOut, expanded, copies[1], vDef, scaledBounded),
					)
				})
			// The bound of the integral approximation, m copies of j words of factors bounded by H^n and windows
			// 2^(h n), is a natural power (C · B · H · 4^(h (s + 1)))^n.
			approximationExponentialBoundLaw := ctx.Lemma(Statement{
				Binders: "∀C B H h s n m j:num.",
				Hypotheses: []string{
					"&m ≤ &C ^ n",
					"j ≤ B ^ n",
				},
				Conclusion: "&m * " +
					"(&2 ^ (h * n) * &2 ^ (h * n) * (&j * (&H ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ s))) ≤ " +
					"&((C * B * H * (2 ^ (h + h)) ^ suc(s)) ^ n)",
			},
				func(arg *Argument, C, B, H, h, s, n, m, j *Expr[Nat], copies, words Fact) {
					window := arg.Have(
						"two window factors make one power of 2^(h + h)",
						"&2 ^ (h * n) * &2 ^ (h * n) = &(2 ^ (h + h)) ^ n",
						ByArith(
							Normalized,
							At(real_pow.OfNumPow, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("h + h")),
							At(real_pow.PowPow, arg.TermAs[Real]("&2"), arg.TermAs[Nat]("h + h"), n),
							At(real_pow.PowAdd, arg.TermAs[Real]("&2"), arg.TermAs[Nat]("h * n"), arg.TermAs[Nat]("h * n"))),
					)
					windows := arg.Have(
						"the windows at the s sites and at the weight make the power suc(s)",
						"(&(2 ^ (h + h)) ^ n) ^ s * &(2 ^ (h + h)) ^ n = (&(2 ^ (h + h)) ^ suc(s)) ^ n",
						ByArith(
							Normalized,
							At(real_pow.PowPow, arg.TermAs[Real]("&(2 ^ (h + h))"), n, s),
							At(real_pow.PowPow, arg.TermAs[Real]("&(2 ^ (h + h))"), arg.TermAs[Nat]("suc(s)"), n),
							At(real_pow.PowAdd, arg.TermAs[Real]("&(2 ^ (h + h))"), arg.TermAs[Nat]("n * s"), n)),
					)
					wordsInR := arg.Have(
						"there are at most B^n words, in ℝ",
						"&j ≤ &B ^ n",
						ByArith(Normalized, words, At(real_pow.OfNumPow, B, n)),
					)
					counted := arg.Have(
						"so the bound is at most C^n · B^n · H^n · (4^(h (s + 1)))^n",
						"&m * (&2 ^ (h * n) * &2 ^ (h * n) * (&j * (&H ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ s))) ≤ "+
							"&C ^ n * &B ^ n * &H ^ n * (&(2 ^ (h + h)) ^ suc(s)) ^ n",
						Derive(func(b *Argument) {
							_, WDef := b.LetAs[Real]("W", "(&(2 ^ (h + h)) ^ suc(s)) ^ n")
							counts := b.Have(
								"the copies and words number at most C^n · B^n",
								"&m * &j ≤ &C ^ n * &B ^ n",
								ByArith(
									Normalized,
									copies,
									wordsInR,
									At(real_pow.PowNonneg, b.TermAs[Real]("&C"), n),
									At(real_pow.PowNonneg, b.TermAs[Real]("&B"), n)),
							)
							termBound := b.Have(
								"the bound H^n · W of a term is nonnegative",
								"&0 ≤ &H ^ n * W",
								ByArith(
									Normalized,
									WDef,
									At(real_pow.PowNonneg, b.TermAs[Real]("&H"), n),
									At(real_pow.PowNonneg, b.TermAs[Real]("&(2 ^ (h + h))"), b.TermAs[Nat]("suc(s)")),
									At(real_pow.PowNonneg, b.TermAs[Real]("&(2 ^ (h + h)) ^ suc(s)"), n)),
							)
							scaled := b.Have(
								"multiply the count bound by it",
								"&m * &j * (&H ^ n * W) ≤ &C ^ n * &B ^ n * (&H ^ n * W)",
								ByArith(Normalized, counts, termBound),
							)
							collected := b.Have(
								"collect the window factors into W",
								"&m * (&2 ^ (h * n) * &2 ^ (h * n) * (&j * (&H ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ s))) = "+
									"&m * &j * (&H ^ n * W)",
								ByArith(Normalized, window, windows),
							)
							b.Show(
								"chain the regrouping and the bound",
								ByArith(Normalized, WDef, collected, counts, scaled),
							)
						}),
					)
					oneBase := arg.Have(
						"the product of the n-th powers is the n-th power of the natural base",
						"&C ^ n * &B ^ n * &H ^ n * (&(2 ^ (h + h)) ^ suc(s)) ^ n = "+
							"&((C * B * H * (2 ^ (h + h)) ^ suc(s)) ^ n)",
						Derive(func(b *Argument) {
							baseInR := b.Have(
								"the natural base read in ℝ",
								"&(C * B * H * (2 ^ (h + h)) ^ suc(s)) = &C * &B * &H * &(2 ^ (h + h)) ^ suc(s)",
								ByArith(
									Normalized,
									At(real_pow.OfNumPow, b.TermAs[Nat]("2 ^ (h + h)"), b.TermAs[Nat]("suc(s)")),
									real_construction.OfNumMul),
							)
							powers := b.Have(
								"the n-th power of a product is the product of the n-th powers",
								"&C ^ n * &B ^ n * &H ^ n * (&(2 ^ (h + h)) ^ suc(s)) ^ n = "+
									"(&C * &B * &H * &(2 ^ (h + h)) ^ suc(s)) ^ n",
								By(
									At(real_pow.MulPowDistrib, b.TermAs[Real]("&C"), b.TermAs[Real]("&B"), n),
									At(real_pow.MulPowDistrib, b.TermAs[Real]("&C * &B"), b.TermAs[Real]("&H"), n),
									At(
										real_pow.MulPowDistrib,
										b.TermAs[Real]("&C * &B * &H"),
										b.TermAs[Real]("&(2 ^ (h + h)) ^ suc(s)"),
										n)),
							)
							b.Show(
								"the coercion to ℝ commutes with the n-th power",
								By(
									baseInR,
									powers,
									windows,
									At(real_pow.OfNumPow, b.TermAs[Nat]("C * B * H * (2 ^ (h + h)) ^ suc(s)"), n)),
							)
						}),
					)
					arg.Show(
						"chain the count and the power",
						ByArith(Normalized, oneBase, windows, counted),
					)
				})
			// Pairs of words of left and right cut letters encode indices of the power, the restrictions of the code
			// to the two sides of the cut depending on one word each.
			pairedCutWordEncodingLaw := ctx.Lemma(Statement{
				Binders: "∀S U:set(B). " +
					"∀X:site_tensor(complex, B). " +
					"∀E:set(A). " +
					"∀K:set(D). " +
					"∀d:A. " +
					"∀e:D. " +
					"∀l:(A → B → num → num). " +
					"∀r:(D → B → num → num). " +
					"∀n:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, X)",
					"∀i:A. ∀j:D. i ∈ E ∧ j ∈ K ⇒ (λs:B. COND(s ∈ U, l(i, s), r(j, s))) ∈ modular_indices(S, X)",
				},
				Conclusion: "∃g:((num → A) → (num → D) → B → num → num). " +
					"∃L:((num → A) → B → num → num). " +
					"∃R:((num → D) → B → num → num). " +
					"∀x:(num → A). " +
					"∀y:(num → D). " +
					"    x ∈ indexed_functions({i:num | i < n}, λi:num. d, λi:num. E) ∧ " +
					"    y ∈ indexed_functions({i:num | i < n}, λi:num. e, λi:num. K) ⇒ " +
					"    g(x, y) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
					"    modular_power(X, n).coeff(g(x, y)) = " +
					"    module_sum(complex_mul, " +
					"        &1, " +
					"        {i:num | i < n}, " +
					"        λi:num. X.coeff(λs:B. COND(s ∈ U, l(x(i), s), r(y(i), s)))) ∧ " +
					"    normalize_on(U, λk:num. 0, g(x, y)) = L(x) ∧ " +
					"    normalize_on(S ∖ U, λk:num. 0, g(x, y)) = R(y)",
			},
				func(
					a *Argument,
					S, U *Expr[Set[B]],
					X *Expr[SiteTensor[Complex, B]],
					E *Expr[Set[A]],
					K *Expr[Set[D]],
					d *Expr[A],
					e *Expr[D],
					l *Expr[Fun3[A, B, Nat, Nat]],
					r *Expr[Fun3[D, B, Nat, Nat]],
					n *Expr[Nat],
					onX, concatenations Fact,
				) {
					_, encodes := a.Obtain(
						"n indices of X encode, site by site, an index of its n-th power",
						"∃F:((num → num → num) → num → num). ∀w:(num → B → num → num). "+
							"    (∀i:num. i < n ⇒ w(i) ∈ modular_indices(S, X)) ⇒ "+
							"    (λs:B. F(λk:num. w(k, s))) ∈ modular_indices(S, modular_power(X, n)) ∧ "+
							"    modular_power(X, n).coeff(λs:B. F(λk:num. w(k, s))) = "+
							"    module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))",
						By(onX, PowerWordEncoding.At(S, X, n)),
						Named("F"),
					)
					a.Take(a.Term(
						"λu:(num → A). λv:(num → D). λs:B. " +
							"    F(λk:num. (λk:num. λs:B. COND(s ∈ U, l(u(k), s), r(v(k), s)))(k, s))"))
					a.Take(a.TermAs[Fun3[Fun[Nat, A], B, Nat, Nat]](
						"λu:(num → A). normalize_on(U, λk:num. 0, λs:B. F(λk:num. l(u(k), s)))"))
					a.Take(a.TermAs[Fun3[Fun[Nat, D], B, Nat, Nat]](
						"λv:(num → D). normalize_on(S ∖ U, λk:num. 0, λs:B. F(λk:num. r(v(k), s)))"))
					x := a.FixAs[Fun[Nat, A]]("x")
					y := a.FixAs[Fun[Nat, D]]("y")
					words := a.Conjuncts(
						a.Assume(),
						"x is a word of n letters of E",
						"y is a word of n letters of K")
					joinedLetters := a.Have(
						"joining the i-th letters of the two words gives an index of X",
						"∀i:num. i < n ⇒ (λk:num. λs:B. COND(s ∈ U, l(x(k), s), r(y(k), s)))(i) ∈ modular_indices(S, X)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							below := b.Assume()
							left := b.Have(
								"the i-th letter of x lies in E",
								"x(i) ∈ E",
								BySets(
									Normalized,
									words[0],
									below,
									indexed_functions.IndexedFunctionsCoordinate.At(
										b.TermAs[Set[Nat]]("{i:num | i < n}"),
										b.TermAs[Fun[Nat, A]]("λi:num. d"),
										b.TermAs[Fun2[Nat, A, Bool]]("λi:num. E"),
										i,
										x)),
							)
							right := b.Have(
								"the i-th letter of y lies in K",
								"y(i) ∈ K",
								BySets(
									Normalized,
									words[1],
									below,
									indexed_functions.IndexedFunctionsCoordinate.At(
										b.TermAs[Set[Nat]]("{i:num | i < n}"),
										b.TermAs[Fun[Nat, D]]("λi:num. e"),
										b.TermAs[Fun2[Nat, D, Bool]]("λi:num. K"),
										i,
										y)),
							)
							b.Show(
								"letters of E and K join into an index of X",
								By(left, right, concatenations.At(b.TermAs[A]("x(i)"), b.TermAs[D]("y(i)"))),
							)
						}),
					)
					a.Show(
						"the code of the joined letters is an index of the "+
							"power, with the product coefficient and side restrictions",
						SplitConj(
							Case(
								"the joined code is an index of the power whose "+
									"coefficient is the product, read on U through x alone",
								SplitConj(
									Case(
										"the code of the joined letters is an index with the product coefficient",
										By(
											encodes.At(a.TermAs[Fun3[Nat, B, Nat, Nat]]("λk:num. λs:B. COND(s ∈ U, l(x(k), s), r(y(k), s))")),
											joinedLetters),
									),
									Case(
										"on U the joined letters are those of x",
										Derive(func(b *Argument) {
											onU := b.Have(
												"at a site of U every letter of the code comes from x",
												Statement{
													Binders:    "∀s:B.",
													Hypotheses: []string{"s ∈ U"},
													Conclusion: "(λs:B. F(λk:num. COND(s ∈ U, l(x(k), s), r(y(k), s))))(s) = " +
														"(λs:B. F(λk:num. l(x(k), s)))(s)",
												},
												Derive(func(c *Argument) {
													c.FixAs[B]("s")
													inU := c.Assume()
													c.Show(
														"the condition holds",
														By(inU),
													)
												}),
											)
											b.Show(
												"so the restriction to U is the code of x",
												By(
													onU,
													functions.NormalizeOnEqIff.At(
														U,
														b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
														b.TermAs[Fun2[B, Nat, Nat]]("λs:B. F(λk:num. COND(s ∈ U, l(x(k), s), r(y(k), s)))"),
														b.TermAs[Fun2[B, Nat, Nat]]("λs:B. F(λk:num. l(x(k), s))"))),
											)
										}),
									),
								),
							),
							Case(
								"off U the joined letters are those of y",
								Derive(func(b *Argument) {
									offU := b.Have(
										"at a site of S ∖ U every letter of the code comes from y",
										Statement{
											Binders:    "∀s:B.",
											Hypotheses: []string{"s ∈ S ∖ U"},
											Conclusion: "(λs:B. F(λk:num. COND(s ∈ U, l(x(k), s), r(y(k), s))))(s) = " +
												"(λs:B. F(λk:num. r(y(k), s)))(s)",
										},
										Derive(func(c *Argument) {
											c.FixAs[B]("s")
											offCut := c.Assume()
											outside := c.Have(
												"s is not in U",
												"s ∉ U",
												BySets(offCut),
											)
											c.Show(
												"the condition fails",
												By(outside),
											)
										}),
									)
									b.Show(
										"so the restriction off U is the code of y",
										By(
											offU,
											functions.NormalizeOnEqIff.At(
												b.TermAs[Set[B]]("S ∖ U"),
												b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
												b.TermAs[Fun2[B, Nat, Nat]]("λs:B. F(λk:num. COND(s ∈ U, l(x(k), s), r(y(k), s)))"),
												b.TermAs[Fun2[B, Nat, Nat]]("λs:B. F(λk:num. r(y(k), s))"))),
									)
								}),
							),
						),
					)
				})
			// A finite mixture of modular terms with windowed weights and maps is a modular scalar.
			rationalApproximationLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(B). " +
					"∀Y:site_tensor(complex, B). " +
					"∀M:set(num). " +
					"∀a:(num → complex). " +
					"∀L:(num → B → (num → num) → (num → num) → complex). " +
					"∀h:num. " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, Y)",
					"finite(M)",
					"∀i:num. i ∈ M ⇒ modular_window(modular_base, h, a(i)) ∧ modular_maps(modular_base, S, h, L(i))",
				},
				Conclusion: "module_sum(complex_add, &0, M, λi:num. a(i) * modular_term(S, Y, L(i), x)) ∈ " +
					"modular_base.carrier",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					Y *Expr[SiteTensor[Complex, B]],
					M *Expr[Set[Nat]],
					a *Arrow[Nat, Complex],
					L *Expr[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]],
					h *Expr[Nat],
					x *Arrow2[B, Nat, Nat],
					onY, finiteM, windows Fact,
				) {
					ring := arg.Conjuncts(
						arg.Have(
							"the modular scalars form a commutative ring on the carrier of the modular base",
							"comm_ring_on(field_ring(modular_base)) ∧ field_ring(modular_base).carrier = modular_base.carrier",
							By(ModularBaseField, field.RingOn),
						),
						"the modular scalars form a commutative ring",
						"on the carrier of the modular base")
					operations := arg.Conjuncts(
						arg.Have(
							"whose addition, zero and multiplication are those of ℂ",
							"field_ring(modular_base).add = complex_add ∧ "+
								"field_ring(modular_base).zero = &0 ∧ "+
								"field_ring(modular_base).mul = complex_mul",
							By(
								ModularBaseDef,
								field.RestrictFieldRing.Inst[Complex]().At(
									arg.TermAs[FieldOps[Complex]]("complex_field_ops"),
									arg.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
								complex_field.ComplexFieldRing,
								module_record.RestrictRingDef,
								complex_field.ComplexRingDef),
						),
						"its addition is that of ℂ",
						"its zero is that of ℂ",
						"its multiplication is that of ℂ")
					weightedTerms := arg.Have(
						"each weighted modular term is a modular scalar",
						"∀i:num. i ∈ M ⇒ (λi:num. a(i) * modular_term(S, Y, L(i), x))(i) ∈ modular_base.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inM := b.Assume()
							weight := b.Have(
								"the weight lies in a window, so it is a modular scalar",
								"a(i) ∈ modular_base.carrier",
								By(inM, windows.At(i), WindowBound.At(h, b.TermAs[Complex]("a(i)"))),
							)
							term := b.Have(
								"the modular term under windowed maps is a modular scalar",
								"modular_term(S, Y, L(i), x) ∈ modular_base.carrier",
								By(
									inM,
									windows.At(i),
									onY,
									ModularTermRational.At(
										S,
										Y,
										b.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]("L(i)"),
										x,
										h)),
							)
							b.Show(
								"so is their product",
								By(
									weight,
									term,
									ring[1],
									operations[2],
									At(
										comm_ring.MulIn.Read(ring[0]),
										b.TermAs[Complex]("a(i)"),
										b.TermAs[Complex]("modular_term(S, Y, L(i), x)"))),
							)
						}),
					)
					arg.Show(
						"and so is their finite sum",
						By(
							finiteM,
							weightedTerms,
							ring[1],
							operations[0],
							operations[1],
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring[0])),
								M,
								arg.TermAs[Fun[Nat, Complex]]("λi:num. a(i) * modular_term(S, Y, L(i), x)"))),
					)
				})
			// An integer x with |x| ≤ 1 vanishes when q^n · x is a multiple of 2^(c n) and the power of two in q
			// is 2^t with t < c: cancelling 2^(t n) leaves the odd o^n times x even, so x is even.
			signedDivisibilityLaw := ctx.Lemma(Statement{
				Binders: "∀q t o c n:num. ∀x z:int.",
				Hypotheses: []string{
					"q = 2 ^ t * o",
					"¬(2 ∣ o)",
					"t < c",
					"0 < n",
					"-1 ≤ x",
					"x ≤ 1",
					"complex_of_real(&(q ^ n)) * &real_of_int(x) = complex_of_real(&(2 ^ (c * n))) * &real_of_int(z)",
				},
				Conclusion: "x = 0",
			},
				func(
					a *Argument,
					q, t, o, c, n *Expr[Nat],
					x, z *Expr[Int],
					qSplit, oddO, tBelowC, nPositive, lower, upper, scaled Fact,
				) {
					inZ := a.Have(
						"the equation read in ℤ",
						"q ^ n * x = 2 ^ (c * n) * z",
						By(
							scaled,
							At(real_int.MulBridge, a.TermAs[Int]("q ^ n"), x),
							At(real_int.MulBridge, a.TermAs[Int]("2 ^ (c * n)"), z),
							At(real_int.OfNumBridge, a.TermAs[Nat]("q ^ n")),
							At(real_int.OfNumBridge, a.TermAs[Nat]("2 ^ (c * n)")),
							complex_field.OfRealInjective,
							complex_field.OfRealMul,
							real_int.RepresentativeInjective),
					)
					qPower := a.Have(
						"q^n is 2^(t n) times the odd o^n",
						"q ^ n = 2 ^ (t * n) * o ^ n",
						By(
							Normalized,
							qSplit,
							At(nat_arith.MulPowDistrib, a.TermAs[Nat]("2 ^ t"), o, n),
							At(nat_arith.PowPow, a.TermAs[Nat]("2"), t, n)),
					)
					k, excess := a.ObtainAs[Nat](
						"c n exceeds t n by the successor of some k",
						"∃k:num. c * n = t * n + suc(k)",
						Derive(func(b *Argument) {
							below := b.Have(
								"t n < c n, as n is positive",
								"t * n < c * n",
								ByArith(tBelowC, nPositive),
							)
							b.Take(b.TermAs[Nat]("c * n - t * n - 1"))
							b.Show(
								"the difference less one",
								ByArith(Normalized, below),
							)
						}),
						Named("k"),
					)
					twoPower := a.Have(
						"so 2^(c n) is 2^(t n) times the even 2 · 2^k",
						"2 ^ (c * n) = 2 ^ (t * n) * (2 * 2 ^ k)",
						Derive(func(b *Argument) {
							successor := b.Have(
								"2^(k + 1) is 2 · 2^k",
								"2 ^ suc(k) = 2 * 2 ^ k",
								ByArith(Normalized, At(nat_arith.PowTwoSuc, k)),
							)
							b.Show(
								"split the exponent",
								By(
									excess,
									successor,
									At(nat_arith.PowAdd, b.TermAs[Nat]("2"), b.TermAs[Nat]("t * n"), b.TermAs[Nat]("suc(k)"))),
							)
						}),
					)
					common := a.Have(
						"both sides carry the factor 2^(t n)",
						"2 ^ (t * n) * (o ^ n * x) = 2 ^ (t * n) * (2 * (2 ^ k * z))",
						inZ.Simp(Fwd(qPower), Fwd(twoPower), Fwd(int_embed.OfNumMul)),
						ByArith(Normalized, inZ),
					)
					nonzero := a.Have(
						"2^(t n) is a nonzero integer",
						"int_of_num(2 ^ (t * n)) ≠ 0",
						ByArith(Normalized, At(nat_arith.PowTwoNonzero, a.TermAs[Nat]("t * n")), int_embed.OfNumEq),
					)
					even := a.Have(
						"cancelling it, o^n · x is even",
						"o ^ n * x = 2 * (2 ^ k * z)",
						By(
							nonzero,
							common,
							At(
								int_ring.MulLeftCancel,
								a.TermAs[Int]("2 ^ (t * n)"),
								a.TermAs[Int]("o ^ n * x"),
								a.TermAs[Int]("2 * (2 ^ k * z)"))),
					)
					odd := a.Have(
						"while o^n is odd",
						"¬(int_of_num(2) ∣ o ^ n)",
						By(
							oddO,
							nat_prime.PrimeTwo,
							At(nat_prime.PrimeDividesPower, a.TermAs[Nat]("2"), o, n),
							At(int_divides.OfNumDivides, a.TermAs[Nat]("2"), a.TermAs[Nat]("o ^ n"))),
					)
					a.Show(
						"an odd multiple of x with |x| ≤ 1 is even only when x = 0",
						By(odd, even, upper, lower, At(SignParity, a.TermAs[Int]("o ^ n"), x, a.TermAs[Int]("2 ^ k * z"))),
					)
				})
			integerBilinearEmbeddingLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀f v:(A → int).",
				Hypotheses: []string{
					"finite(S)",
				},
				Conclusion: "&real_of_int(Σ_{j∈S} f(j) * v(j)) = " +
					"module_sum(complex_add, &0, S, λj:A. complex_of_real(real_of_int(f(j))) * &real_of_int(v(j)))",
			},
				func(a *Argument, S *Expr[Set[A]], f, v *Arrow[A, Int], finiteS Fact) {
					embedded := a.Have(
						"the embedding of ℤ into ℂ carries the sum to the sum of the embedded products",
						"&real_of_int(Σ_{j∈S} f(j) * v(j)) = "+
							"module_sum(complex_add, &0, S, λj:A. &real_of_int(f(j) * v(j)))",
						Derive(func(b *Argument) {
							integerMapSum := b.Have(
								"the integer map of ℂ is additive over finite sums",
								"integer_map(complex_ring, Σ_{j∈S} f(j) * v(j)) = "+
									"module_sum(complex_add, &0, S, λj:A. integer_map(complex_ring, f(j) * v(j)))",
								By(
									finiteS,
									At(
										characteristic_zero.IntegerMapSum.Read(complex_field.CommRingOn),
										S,
										b.TermAs[Fun[A, Int]]("λj:A. f(j) * v(j)"))),
							)
							integerMapTerms := b.Have(
								"and is the embedding k ↦ k",
								Statement{
									Binders: "∀j:A.",
									Hypotheses: []string{
										"j ∈ S",
									},
									Conclusion: "(λj:A. integer_map(complex_ring, f(j) * v(j)))(j) = " +
										"(λj:A. complex_of_real(real_of_int(f(j) * v(j))))(j)",
								},
								By(ComplexIntegerMap),
							)
							nativeTerms := b.Have(
								"so the sum of integer maps is the sum of embedded products",
								"module_sum(complex_add, &0, S, λj:A. integer_map(complex_ring, f(j) * v(j))) = "+
									"module_sum(complex_add, &0, S, λj:A. &real_of_int(f(j) * v(j)))",
								By(
									integerMapTerms,
									At(
										finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()),
										b.TermAs[Op[Complex]]("complex_add"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										S,
										b.TermAs[Fun[A, Complex]]("λj:A. integer_map(complex_ring, f(j) * v(j))"),
										b.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j) * v(j)))"))),
							)
							b.Show(
								"chain the equations",
								By(integerMapSum, nativeTerms, At(ComplexIntegerMap, b.TermAs[Int]("Σ_{j∈S} f(j) * v(j)"))),
							)
						}),
					)
					productTerms := a.Have(
						"the embedding is multiplicative",
						Statement{
							Binders: "∀j:A.",
							Hypotheses: []string{
								"j ∈ S",
							},
							Conclusion: "(λj:A. complex_of_real(real_of_int(f(j) * v(j))))(j) = " +
								"(λj:A. complex_of_real(real_of_int(f(j))) * &real_of_int(v(j)))(j)",
						},
						By(Normalized, real_int.MulBridge, complex_field.OfRealMul),
					)
					a.Show(
						"so the embedded sum is the sum of products of embedded integers",
						By(
							productTerms,
							embedded,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()),
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								S,
								a.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j) * v(j)))"),
								a.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j))) * &real_of_int(v(j))"))),
					)
				})
			// A row F that is the rounded row G plus d times the digit row H acts on a vector of G's kernel as d
			// times H does.
			highDigitRowActionLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀F G H v:(A → complex). ∀d:complex.",
				Hypotheses: []string{
					"finite(S)",
					"∀i:A. i ∈ S ⇒ F(i) = G(i) + d * H(i)",
					"module_sum(complex_add, &0, S, λj:A. G(j) * v(j)) = &0",
				},
				Conclusion: "module_sum(complex_add, &0, S, λj:A. F(j) * v(j)) = " +
					"d * module_sum(complex_add, &0, S, λj:A. H(j) * v(j))",
			},
				func(
					arg *Argument,
					S *Expr[Set[A]],
					F, G, H, v *Arrow[A, Complex],
					d *Expr[Complex],
					finiteS, split, kernel Fact,
				) {
					termwise := arg.Have(
						"each term splits into the rounded term and d times the digit term",
						Statement{
							Binders: "∀j:A.",
							Hypotheses: []string{
								"j ∈ S",
							},
							Conclusion: "(λj:A. F(j) * v(j))(j) = " +
								"(λj:A. (λj:A. G(j) * v(j))(j) + (λj:A. d * (H(j) * v(j)))(j))(j)",
						},
						Derive(func(b *Argument) {
							j := b.FixAs[A]("j")
							inS := b.Assume()
							entry := b.Have(
								"the entry at j splits",
								"F(j) = G(j) + d * H(j)",
								By(inS, split.At(j)),
							)
							b.Do(Simp(Fwd(entry)))
							b.Show(
								"v(j) distributes over the split",
								By(
									comm_ring.RightDistrib.Read(complex_field.CommRing).At(
										b.TermAs[Complex]("G(j)"),
										b.TermAs[Complex]("d * H(j)"),
										b.TermAs[Complex]("v(j)")),
									comm_monoid.Assoc.Read(complex_field.MulMonoid).At(
										b.TermAs[Complex]("d"),
										b.TermAs[Complex]("H(j)"),
										b.TermAs[Complex]("v(j)")),
								),
							)
						}),
					)
					splitSum := arg.Have(
						"so the action of F is the sum of the split terms",
						"module_sum(complex_add, &0, S, λj:A. F(j) * v(j)) = "+
							"module_sum(complex_add, &0, S, λj:A. (λj:A. G(j) * v(j))(j) + (λj:A. d * (H(j) * v(j)))(j))",
						By(
							termwise,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()).At(
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								S,
								arg.TermAs[Fun[A, Complex]]("λj:A. F(j) * v(j)"),
								arg.TermAs[Fun[A, Complex]]("λj:A. (λj:A. G(j) * v(j))(j) + (λj:A. d * (H(j) * v(j)))(j)"))),
					)
					twoSums := arg.Have(
						"which is the action of G plus the sum of the digit terms",
						"module_sum(complex_add, &0, S, λj:A. (λj:A. G(j) * v(j))(j) + (λj:A. d * (H(j) * v(j)))(j)) = "+
							"module_sum(complex_add, &0, S, λj:A. G(j) * v(j)) + "+
							"module_sum(complex_add, &0, S, λj:A. d * (H(j) * v(j)))",
						BySets(
							Normalized,
							finiteS,
							At(
								finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								S,
								arg.TermAs[Fun[A, Complex]]("λj:A. G(j) * v(j)"),
								arg.TermAs[Fun[A, Complex]]("λj:A. d * (H(j) * v(j))"))),
					)
					scaleOut := arg.Have(
						"d comes out of the digit sum",
						"module_sum(complex_add, &0, S, λj:A. d * (H(j) * v(j))) = "+
							"d * module_sum(complex_add, &0, S, λj:A. H(j) * v(j))",
						By(
							finiteS,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								S, d, arg.TermAs[Fun[A, Complex]]("λj:A. H(j) * v(j)")),
							set_basic.InUniv),
					)
					arg.Show(
						"and the action of G vanishes",
						By(
							twoSums,
							scaleOut,
							splitSum,
							kernel,
							comm_monoid.LeftIdentity.Read(comm_ring.AddMonoid.Read(complex_field.CommRing))),
					)
				})
			// A matrix F that is the rounded G plus d times an integral digit matrix H, with G annihilating an
			// integral vector v and an integral C inverse to F up to q, carries q · v into d times the integers:
			// q · v(k) = Σ_i C(k, i) (F v)(i) = d · Σ_i C(k, i) (H v)(i).
			inverseTransfersHighDigitLaw := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀F G H:(A → B → complex). " +
					"∀C:(B → A → complex). " +
					"∀v:(B → complex). " +
					"∀d q:complex. " +
					"∀k:B.",
				Hypotheses: []string{
					"finite(I)",
					"finite(J)",
					"∀i:A. ∀j:B. " +
						"    i ∈ I ∧ j ∈ J ⇒ " +
						"    F(i, j) = G(i, j) + d * H(i, j) ∧ " +
						"    H(i, j) ∈ integer_image(complex_ring) ∧ " +
						"    C(j, i) ∈ integer_image(complex_ring)",
					"∀j:B. j ∈ J ⇒ v(j) ∈ integer_image(complex_ring)",
					"∀i:A. i ∈ I ⇒ module_sum(complex_add, &0, J, λj:B. G(i, j) * v(j)) = &0",
					"∀l j:B. " +
						"    l ∈ J ∧ j ∈ J ⇒ module_sum(complex_add, &0, I, λi:A. C(l, i) * F(i, j)) = COND(j = l, q, &0)",
					"k ∈ J",
				},
				Conclusion: "∃r:int. q * v(k) = d * &real_of_int(r)",
			},
				func(
					arg *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					F, G, H *Arrow2[A, B, Complex],
					C *Arrow2[B, A, Complex],
					v *Arrow[B, Complex],
					d, q *Expr[Complex],
					k *Expr[B],
					finiteI, finiteJ, entries, integralV, kernel, inverse, kInJ Fact,
				) {
					diagonal := arg.Have(
						"C applied to F v picks out q · v(k)",
						"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j))) = "+
							"q * v(k)",
						Derive(func(b *Argument) {
							associated := b.Have(
								"pairing C with F v is pairing C F with v",
								"module_sum(complex_add, "+
									"    &0, "+
									"    I, "+
									"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. module_sum(complex_add, &0, I, λi:A. C(k, i) * F(i, j)) * v(j))",
								By(
									finiteI,
									finiteJ,
									set_basic.InUniv,
									comm_ring.ConvolutionInterchange.Read(complex_field.CommRingOn).At(
										I, J, b.TermAs[Fun[A, Complex]]("λi:A. C(k, i)"), F, v)),
							)
							diagonalized := b.Have(
								"the row k of C F is q at k and zero elsewhere",
								"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. module_sum(complex_add, &0, I, λi:A. C(k, i) * F(i, j)) * v(j)) = "+
									"module_sum(complex_add, &0, J, λj:B. COND(j = k, q, complex_of_real(&0)) * v(j))",
								BySets(
									Normalized,
									kInJ,
									inverse.At(k),
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
										b.TermAs[Op[Complex]]("complex_add"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										J,
										b.TermAs[Fun[B, Complex]](
											"λj:B. module_sum(complex_add, &0, I, λi:A. C(k, i) * F(i, j)) * v(j)"),
										b.TermAs[Fun[B, Complex]]("λj:B. COND(j = k, q, complex_of_real(&0)) * v(j)"))),
							)
							picked := b.Have(
								"so the sum keeps its term at k alone",
								"module_sum(complex_add, &0, J, λj:B. COND(j = k, q, complex_of_real(&0)) * v(j)) = q * v(k)",
								BySets(
									Normalized,
									finiteJ,
									kInJ,
									At(
										finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
										J,
										k,
										b.TermAs[Fun[B, Complex]]("λj:B. COND(j = k, q, complex_of_real(&0)) * v(j)")),
									comm_ring.MulLeftZeroOn.Read(complex_field.CommRingOn)),
							)
							b.Show(
								"chain the three equations",
								By(associated, picked, diagonalized),
							)
						}),
					)
					rowActions := arg.Have(
						"each row of F acts on v as d times the row of H, G killing v",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I",
							},
							Conclusion: "module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j)) = " +
								"d * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							inI := b.Assume()
							b.Show(
								"the row of F is the row of G plus d times the row of H",
								By(
									inI,
									entries.At(i),
									kernel.At(i),
									finiteJ,
									At(
										ctx.AtTypeVars(highDigitRowActionLaw, TypeBinder.BindA[B]()),
										J,
										b.TermAs[Fun[B, Complex]]("λj:B. F(i, j)"),
										b.TermAs[Fun[B, Complex]]("λj:B. G(i, j)"),
										b.TermAs[Fun[B, Complex]]("λj:B. H(i, j)"),
										v,
										d)),
							)
						}),
					)
					dInside := arg.Have(
						"so C applied to F v is the sum of d times C applied to H v",
						"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. d * (C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))))",
						BySets(
							Normalized,
							rowActions,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()).At(
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								I,
								arg.TermAs[Fun[A, Complex]]("λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j))"),
								arg.TermAs[Fun[A, Complex]](
									"λi:A. d * (C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)))")),
							comm_monoid.AssocOn.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
							comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
							complex_field.ComplexRingDef),
					)
					dOutside := arg.Have(
						"and d comes out of the sum",
						"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. F(i, j) * v(j))) = "+
							"d * "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)))",
						By(
							dInside,
							finiteI,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								I,
								d,
								arg.TermAs[Fun[A, Complex]](
									"λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))")),
							set_basic.InUniv),
					)
					integers := arg.Have(
						"the integers of ℂ form a commutative ring",
						"comm_ring_on(restrict_ring(complex_ring, integer_image(complex_ring)))",
						By(
							characteristic_zero.IntegerImageCommRing.At(arg.TermAs[RingOps[Complex]]("complex_ring")),
							complex_field.CommRingOn),
					)
					integral := arg.Have(
						"C applied to H v is an integer, all entries being integers",
						"module_sum(complex_add, "+
							"    &0, "+
							"    I, "+
							"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))) ∈ "+
							"integer_image(complex_ring)",
						Derive(func(b *Argument) {
							rowIntegral := b.Have(
								"each row of H v is an integer",
								"∀i:A. i ∈ I ⇒ module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)) ∈ integer_image(complex_ring)",
								Derive(func(c *Argument) {
									i := c.FixAs[A]("i")
									inI := c.Assume()
									products := c.Have(
										"each of its terms is a product of integers",
										"∀j:B. j ∈ J ⇒ H(i, j) * v(j) ∈ integer_image(complex_ring)",
										Derive(func(e *Argument) {
											j := e.FixAs[B]("j")
											inJ := e.Assume()
											digit := e.Have(
												"the digit H(i, j) is an integer",
												"H(i, j) ∈ integer_image(complex_ring)",
												By(inI, inJ, entries.At(i, j)),
											)
											coordinate := e.Have(
												"and so is v(j)",
												"v(j) ∈ integer_image(complex_ring)",
												By(inJ, integralV.At(j)),
											)
											e.Show(
												"so is their product",
												By(
													digit,
													coordinate,
													At(
														comm_ring.MulIn.Read(integers),
														e.TermAs[Complex]("H(i, j)"),
														e.TermAs[Complex]("v(j)")),
													module_record.RestrictRingDef.Inst[Complex]().At(
														e.Term("complex_ring"),
														e.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
											)
										}),
									)
									c.Show(
										"a finite sum of integers is an integer",
										By(finiteJ, products, IntegerImageFolds.At(J, c.TermAs[Fun[B, Complex]]("λj:B. H(i, j) * v(j)"))),
									)
								}),
							)
							weightedIntegral := b.Have(
								"so is each term C(k, i) (H v)(i)",
								Statement{
									Binders: "∀i:A.",
									Hypotheses: []string{
										"i ∈ I",
									},
									Conclusion: "C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)) ∈ " +
										"integer_image(complex_ring)",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[A]("i")
									inI := c.Assume()
									inverseEntry := c.Have(
										"the entry C(k, i) is an integer",
										"C(k, i) ∈ integer_image(complex_ring)",
										By(inI, kInJ, entries.At(i, k)),
									)
									row := c.Have(
										"the row of H v is an integer",
										"module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)) ∈ integer_image(complex_ring)",
										By(inI, rowIntegral.At(i)),
									)
									c.Show(
										"so is their product",
										By(
											inverseEntry,
											row,
											At(
												comm_ring.MulIn.Read(integers),
												c.TermAs[Complex]("C(k, i)"),
												c.TermAs[Complex]("module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))")),
											module_record.RestrictRingDef.Inst[Complex]().At(
												c.Term("complex_ring"),
												c.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
									)
								}),
							)
							b.Show(
								"a finite sum of integers is an integer",
								By(
									finiteI,
									weightedIntegral,
									IntegerImageFolds.At(
										I,
										b.TermAs[Fun[A, Complex]](
											"λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))"))),
							)
						}),
					)
					r, isInteger := arg.ObtainAs[Int](
						"it is the image of an integer r",
						"∃r:int. "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        I, "+
							"        λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j))) = "+
							"    &real_of_int(r)",
						By(
							integral,
							ComplexIntegerImage.At(arg.TermAs[Complex](
								"module_sum(complex_add, "+
									"    &0, "+
									"    I, "+
									"    λi:A. C(k, i) * module_sum(complex_add, &0, J, λj:B. H(i, j) * v(j)))"))),
						Named("r"),
					)
					arg.Take(r)
					arg.Show(
						"q · v(k) is d times that integer",
						By(dOutside, diagonal, dInside, isInteger),
					)
				})
			// Rounding the scaled entry d · X to the integer b = d (X − 2^l k), within 1 / 2^l of Y = p / s, puts b
			// within d / 2^l of (d / s) p.
			scaledEntryErrorLaw := ctx.Lemma(Statement{
				Binders: "∀X Y:complex. ∀s d:real. ∀l:num. ∀p b k:int.",
				Hypotheses: []string{
					"&0 < s",
					"&0 ≤ d",
					"&s * Y = &real_of_int(p)",
					"complex_of_real(real_of_int(b)) = &d * X - complex_of_real(&2 ^ l) * &d * &real_of_int(k)",
					"|X - Y - complex_of_real(&2 ^ l) * &real_of_int(k)| ≤ &1 / &2 ^ l",
				},
				Conclusion: "|real_of_int(b) - d / s * real_of_int(p)| ≤ d / &2 ^ l",
			},
				func(
					a *Argument,
					X, Y *Expr[Complex],
					s, d *Expr[Real],
					l *Expr[Nat],
					p, b, k *Expr[Int],
					sPositive, dNonnegative, YCleared, bDigits, XNearY Fact,
				) {
					cancel := a.Have(
						"s cancels from d / s · s",
						"d / s * s = d",
						By(sPositive, At(real_order_field.EqDivMulLeft, a.TermAs[Real]("d / s"), d, s)),
					)
					scaledY := a.Have(
						"so (d / s) p is d · Y",
						"complex_of_real(d / s) * &real_of_int(p) = complex_of_real(d) * Y",
						BySets(
							Normalized,
							cancel,
							YCleared,
							At(complex_field.OfRealMul, a.TermAs[Real]("d / s"), s),
							comm_monoid.Assoc.Read(complex_field.MulMonoid).At(
								a.TermAs[Complex]("complex_of_real(d / s)"),
								a.TermAs[Complex]("complex_of_real(s)"),
								Y)),
					)
					bExpanded := a.Have(
						"b is d · X less d times the high digit 2^l k",
						"complex_of_real(real_of_int(b)) = "+
							"complex_of_real(d) * X - complex_of_real(d) * (complex_of_real(&2 ^ l) * &real_of_int(k))",
						BySets(
							Normalized,
							bDigits,
							comm_monoid.Assoc.Read(complex_field.MulMonoid).At(
								a.TermAs[Complex]("complex_of_real(d)"),
								a.TermAs[Complex]("complex_of_real(&2 ^ l)"),
								a.TermAs[Complex]("complex_of_real(real_of_int(k))")),
							comm_monoid.Comm.Read(complex_field.MulMonoid).At(
								a.TermAs[Complex]("complex_of_real(&2 ^ l)"),
								a.TermAs[Complex]("complex_of_real(d)"))),
					)
					reordered := a.Have(
						"reorder the three terms of the difference",
						"complex_of_real(d) * X - "+
							"complex_of_real(d) * (complex_of_real(&2 ^ l) * &real_of_int(k)) - "+
							"complex_of_real(d) * Y = "+
							"complex_of_real(d) * X - "+
							"complex_of_real(d) * Y - "+
							"complex_of_real(d) * (complex_of_real(&2 ^ l) * &real_of_int(k))",
						Simp(Fwd(complex_field.ComplexSubDef)),
						By(
							comm_monoid.Assoc.Read(comm_ring.AddMonoid.Read(complex_field.CommRing)).At(
								a.TermAs[Complex]("complex_of_real(d) * X"),
								a.TermAs[Complex](
									"complex_neg(complex_of_real(d) * (complex_of_real(&2 ^ l) * complex_of_real(real_of_int(k))))"),
								a.TermAs[Complex]("complex_neg(complex_of_real(d) * Y)")),
							comm_monoid.Assoc.Read(comm_ring.AddMonoid.Read(complex_field.CommRing)).At(
								a.TermAs[Complex]("complex_of_real(d) * X"),
								a.TermAs[Complex]("complex_neg(complex_of_real(d) * Y)"),
								a.TermAs[Complex](
									"complex_neg(complex_of_real(d) * (complex_of_real(&2 ^ l) * complex_of_real(real_of_int(k))))")),
							comm_monoid.Comm.Read(comm_ring.AddMonoid.Read(complex_field.CommRing)).At(
								a.TermAs[Complex](
									"complex_neg(complex_of_real(d) * (complex_of_real(&2 ^ l) * complex_of_real(real_of_int(k))))"),
								a.TermAs[Complex]("complex_neg(complex_of_real(d) * Y)")),
						),
					)
					factored := a.Have(
						"and factor d out",
						"complex_of_real(d) * X - "+
							"complex_of_real(d) * Y - "+
							"complex_of_real(d) * (complex_of_real(&2 ^ l) * &real_of_int(k)) = "+
							"complex_of_real(d) * (X - Y - complex_of_real(&2 ^ l) * &real_of_int(k))",
						ByArith(),
					)
					residual := a.Have(
						"so b − (d / s) p is d times the residual of X",
						"complex_of_real(real_of_int(b) - d / s * real_of_int(p)) = "+
							"complex_of_real(d) * (X - Y - complex_of_real(&2 ^ l) * &real_of_int(k))",
						By(
							bExpanded,
							bDigits,
							scaledY,
							factored,
							reordered,
							At(complex_field.OfRealMul, a.TermAs[Real]("d / s"), a.TermAs[Real]("real_of_int(p)")),
							At(
								complex_field.OfRealSub,
								a.TermAs[Real]("real_of_int(b)"),
								a.TermAs[Real]("d / s * real_of_int(p)"))),
					)
					absolute := a.Have(
						"its absolute value is d times that of the residual",
						"|real_of_int(b) - d / s * real_of_int(p)| = "+
							"d * |X - Y - complex_of_real(&2 ^ l) * &real_of_int(k)|",
						By(
							residual,
							dNonnegative,
							At(complex_abs.AbsOfReal, a.TermAs[Real]("real_of_int(b) - d / s * real_of_int(p)")),
							At(
								complex_abs.AbsMul,
								a.TermAs[Complex]("complex_of_real(d)"),
								a.TermAs[Complex]("X - Y - complex_of_real(&2 ^ l) * &real_of_int(k)")),
							At(complex_abs.AbsOfNonnegReal, d)),
					)
					scaledBound := a.Have(
						"d times 1 / 2^l is d / 2^l",
						"d * (&1 / &2 ^ l) = d / &2 ^ l",
						ByArith(Normalized, real_field.RealDivDef, real_ring.MulAC),
					)
					a.Show(
						"the residual is at most 1 / 2^l",
						ByArith(Normalized, dNonnegative, XNearY, absolute, scaledBound),
					)
				})
			// A sign vector v killed by the rounded matrix G vanishes when F = G + 2^(c n) D H with H integral and
			// an integral C inverse to F up to q^n: each q^n v(j) is a multiple of 2^(c n), and the 2-part of q
			// is below 2^c.
			matrixParityLaw := ctx.Lemma(Statement{
				Binders: "∀S:set(A). ∀F G H C:(A → A → complex). ∀v:(A → int). ∀q t o c n D:num. ∀j:A.",
				Hypotheses: []string{
					"finite(S)",
					"q = 2 ^ t * o",
					"¬(2 ∣ o)",
					"t < c",
					"0 < n",
					"∀i l:A. " +
						"    i ∈ S ∧ l ∈ S ⇒ " +
						"    F(i, l) = G(i, l) + complex_of_real(&(2 ^ (c * n))) * &D * H(i, l) ∧ " +
						"    H(i, l) ∈ integer_image(complex_ring) ∧ " +
						"    C(l, i) ∈ integer_image(complex_ring)",
					"∀l:A. l ∈ S ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1",
					"∀i:A. i ∈ S ⇒ module_sum(complex_add, &0, S, λl:A. G(i, l) * &real_of_int(v(l))) = &0",
					"∀k l:A. " +
						"    k ∈ S ∧ l ∈ S ⇒ " +
						"    module_sum(complex_add, &0, S, λu:A. C(k, u) * F(u, l)) = " +
						"    COND(l = k, complex_of_real(&(q ^ n)), &0)",
					"j ∈ S",
				},
				Conclusion: "v(j) = 0",
			},
				func(
					arg *Argument,
					S *Expr[Set[A]],
					F, G, H, C *Arrow2[A, A, Complex],
					v *Arrow[A, Int],
					q, t, o, c, n, D *Expr[Nat],
					j *Expr[A],
					finiteS, qSplit, oddO, tBelowC, nPositive, entries, signs, kernel, inverse, jInS Fact,
				) {
					integralV := arg.Have(
						"the signs are integers of ℂ",
						"∀l:A. l ∈ S ⇒ complex_of_real(real_of_int(v(l))) ∈ integer_image(complex_ring)",
						By(ComplexIntegerImage),
					)
					k, transferred := arg.ObtainAs[Int](
						"q^n v(j) is 2^(c n) D times an integer k",
						"∃k:int. "+
							"    complex_of_real(&(q ^ n)) * &real_of_int(v(j)) = "+
							"    complex_of_real(&(2 ^ (c * n))) * &D * &real_of_int(k)",
						By(
							finiteS,
							jInS,
							entries,
							kernel,
							inverse,
							integralV,
							At(
								ctx.AtTypeVars(inverseTransfersHighDigitLaw, TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								S,
								S,
								F,
								G,
								H,
								C,
								arg.TermAs[Fun[A, Complex]]("λl:A. complex_of_real(real_of_int(v(l)))"),
								arg.TermAs[Complex]("complex_of_real(&(2 ^ (c * n))) * &D"),
								arg.TermAs[Complex]("complex_of_real(&(q ^ n))"),
								j)),
						Named("k"),
					)
					absorbed := arg.Have(
						"D k is an integer",
						"complex_of_real(&D) * &real_of_int(k) = &real_of_int(D * k)",
						By(
							Normalized,
							complex_field.OfRealMul,
							At(real_int.MulBridge, arg.TermAs[Int]("D"), k),
							At(real_int.OfNumBridge, D)),
					)
					multiple := arg.Have(
						"so q^n v(j) is 2^(c n) times the integer D k",
						"complex_of_real(&(q ^ n)) * &real_of_int(v(j)) = "+
							"complex_of_real(&(2 ^ (c * n))) * &real_of_int(D * k)",
						By(absorbed, transferred, comm_monoid.Assoc.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
					)
					arg.Show(
						"a sign whose q^n-th multiple is divisible by 2^(c n) is zero",
						By(
							qSplit,
							tBelowC,
							nPositive,
							oddO,
							jInS,
							signs.At(j),
							multiple,
							At(signedDivisibilityLaw, q, t, o, c, n, arg.TermAs[Int]("v(j)"), arg.TermAs[Int]("D * k"))),
					)
				})
			// Integer rows bounded by H that factor through a finite K kill a nonzero sign vector once
			// (2 M H + 1)^card(K) < 2^M: at most card(K) of the rows determine the common kernel, and on those few
			// rows two of the 2^M binary words have the same measurements.
			factoredKernelCollisionLaw := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀K:set(D). " +
					"∀M H:num. " +
					"∀P:(A → num → int). " +
					"∀F:(A → D → complex). " +
					"∀G:(num → D → complex).",
				Hypotheses: []string{
					"finite(K)",
					"∀i:A. ∀j:num. i ∈ I ∧ j < M ⇒ |real_of_int(P(i, j))| ≤ &H",
					"∀k:num. k ≤ card(K) ⇒ (2 * M * H + 1) ^ k < 2 ^ M",
					"∀i:A. ∀j:num. " +
						"    i ∈ I ∧ j < M ⇒ " +
						"    &real_of_int(P(i, j)) = module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k))",
				},
				Conclusion: "∃v:(num → int). " +
					"    (∀j:num. j < M ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1) ∧ " +
					"    (∃j:num. j < M ∧ v(j) ≠ 0) ∧ " +
					"    (∀i:A. i ∈ I ⇒ Σ_{j<M} P(i, j) * v(j) = 0)",
			},
				func(
					a *Argument,
					I *Expr[Set[A]],
					K *Expr[Set[D]],
					M, H *Expr[Nat],
					P *Arrow2[A, Nat, Int],
					F *Arrow2[A, D, Complex],
					G *Arrow2[Nat, D, Complex],
					finiteK, bounded, counting, factored Fact,
				) {
					finiteColumns := a.Have(
						"the columns are finitely many",
						"finite({j:num | j < M})",
						By(At(num_segment.HasSizeBelowStrict, M), cardinality.HasSizeDef),
					)
					I1, selection := a.ObtainAs[Set[A]](
						"at most card(K) of the rows determine the kernel of all of them",
						"∃I₁:set(A). "+
							"    I₁ ⊆ I ∧ "+
							"    finite(I₁) ∧ "+
							"    card(I₁) ≤ card(K) ∧ "+
							"    (∀v:(num → complex). "+
							"        (∀i:A. "+
							"            i ∈ I₁ ⇒ "+
							"            module_sum(complex_add, "+
							"                &0, "+
							"                {j:num | j < M}, "+
							"                λj:num. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * v(j)) = "+
							"            &0) ⇒ "+
							"        ∀i:A. "+
							"            i ∈ I ⇒ "+
							"            module_sum(complex_add, "+
							"                &0, "+
							"                {j:num | j < M}, "+
							"                λj:num. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * v(j)) = "+
							"            &0)",
						By(
							finiteColumns,
							finiteK,
							FactoredKernelRows.At(I, a.TermAs[Set[Nat]]("{j:num | j < M}"), K, F, G)),
						Named("I₁"),
					)
					selected := a.Conjuncts(
						selection,
						"the selected rows are rows of I",
						"they are finitely many",
						"at most card(K) of them",
						"their common kernel is the kernel of all the rows")
					few := a.Have(
						"few enough that their measurements take fewer than 2^M values",
						"(2 * M * H + 1) ^ card(I₁) < 2 ^ M",
						By(selected[2], counting.At(a.TermAs[Nat]("card(I₁)"))),
					)
					v, signs := a.ObtainAs[Fun[Nat, Int]](
						"so the selected rows kill a nonzero sign vector v",
						"∃v:(num → int). "+
							"    (∀j:num. j < M ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1) ∧ "+
							"    (∃j:num. j < M ∧ v(j) ≠ 0) ∧ "+
							"    (∀i:A. i ∈ I₁ ⇒ Σ_{j<M} P(i, j) * v(j) = 0)",
						Derive(func(b *Argument) {
							selectedBounded := b.Have(
								"their entries are bounded by H",
								"∀i:A. ∀j:num. i ∈ I₁ ∧ j < M ⇒ |real_of_int(P(i, j))| ≤ &H",
								BySets(Normalized, selected[0], bounded),
							)
							b.Show(
								"two binary words collide on the selected rows",
								By(selected[1], selectedBounded, few, SignedKernelVector.At(M, H, I1, P)),
							)
						}),
						Named("v"),
					)
					vector := a.Conjuncts(
						signs,
						"v has coordinates −1, 0 and 1",
						"v is nonzero",
						"the selected rows kill v")
					embedded := a.Have(
						"the action of a row on v, read in ℂ, factors through K",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I",
							},
							Conclusion: "&real_of_int(Σ_{j<M} P(i, j) * v(j)) = " +
								"module_sum(complex_add, " +
								"    &0, " +
								"    {j:num | j < M}, " +
								"    λj:num. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:num. complex_of_real(real_of_int(v(j))))(j))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							inI := b.Assume()
							termwise := b.Have(
								"each entry of the row factors through K",
								"module_sum(complex_add, "+
									"    &0, "+
									"    {j:num | j < M}, "+
									"    λj:num. complex_of_real(real_of_int(P(i, j))) * &real_of_int(v(j))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    {j:num | j < M}, "+
									"    λj:num. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * &real_of_int(v(j)))",
								BySets(
									Normalized,
									inI,
									factored.At(i),
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()).At(
										b.TermAs[Op[Complex]]("complex_add"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										b.TermAs[Set[Nat]]("{j:num | j < M}"),
										b.TermAs[Fun[Nat, Complex]](
											"λj:num. complex_of_real(real_of_int(P(i, j))) * complex_of_real(real_of_int(v(j)))"),
										b.TermAs[Fun[Nat, Complex]](
											"λj:num. "+
												"    module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * "+
												"    complex_of_real(real_of_int(v(j)))"))),
							)
							b.Show(
								"the embedding of ℤ carries the integer action to the complex one",
								By(
									finiteColumns,
									termwise,
									At(
										ctx.AtTypeVars(integerBilinearEmbeddingLaw, TypeBinder.BindA[Nat]()),
										b.TermAs[Set[Nat]]("{j:num | j < M}"),
										b.TermAs[Fun[Nat, Int]]("λj:num. P(i, j)"),
										v)),
							)
						}),
					)
					selectedKill := a.Have(
						"the selected rows kill v in ℂ",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I₁",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    {j:num | j < M}, " +
								"    λj:num. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:num. complex_of_real(real_of_int(v(j))))(j)) = " +
								"&0",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							inI1 := b.Assume()
							b.Show(
								"a selected row kills v in ℤ",
								BySets(
									Normalized,
									inI1,
									selected[0],
									embedded.At(i),
									vector[2].At(i),
									At(real_int.OfNumBridge, b.TermAs[Nat]("0"))),
							)
						}),
					)
					allKill := a.Have(
						"so every row kills v in ℂ",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    {j:num | j < M}, " +
								"    λj:num. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:num. complex_of_real(real_of_int(v(j))))(j)) = " +
								"&0",
						},
						By(
							selectedKill,
							selected[3].At(a.TermAs[Fun[Nat, Complex]]("λj:num. complex_of_real(real_of_int(v(j)))"))),
					)
					a.Take(v)
					inZ := a.Have(
						"and in ℤ",
						"∀i:A. i ∈ I ⇒ Σ_{j<M} P(i, j) * v(j) = 0",
						By(
							allKill,
							embedded,
							At(real_int.OfNumBridge, a.TermAs[Nat]("0")),
							complex_field.OfRealInjective,
							real_int.RepresentativeInjective),
					)
					a.Show(
						"v is a nonzero sign vector in the kernel of every row",
						By(inZ, vector[0], vector[1]),
					)
				})
			// A row R of integers rounding r times an integer row P, each entry within e, kills every sign vector
			// that P kills once M · e < 1, and so does the complex row C it reads as.
			roundedComplexRowLaw := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀M:num. " +
					"∀R P:(A → num → int). " +
					"∀C:(A → num → complex). " +
					"∀v:(num → int). " +
					"∀r e:real. " +
					"∀i:A.",
				Hypotheses: []string{
					"∀j:num. j < M ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1",
					"∀l:A. l ∈ I ⇒ Σ_{j<M} P(l, j) * v(j) = 0",
					"∀l:A. ∀j:num. l ∈ I ∧ j < M ⇒ |real_of_int(R(l, j)) - r * real_of_int(P(l, j))| ≤ e",
					"∀l:A. ∀j:num. l ∈ I ∧ j < M ⇒ C(l, j) = &real_of_int(R(l, j))",
					"&M * e < &1",
					"i ∈ I",
				},
				Conclusion: "module_sum(complex_add, " +
					"    &0, " +
					"    {j:num | j < M}, " +
					"    λj:num. C(i, j) * &real_of_int(v(j))) = " +
					"&0",
			},
				func(
					a *Argument,
					I *Expr[Set[A]],
					M *Expr[Nat],
					R, P *Arrow2[A, Nat, Int],
					C *Arrow2[A, Nat, Complex],
					v *Arrow[Nat, Int],
					r, e *Expr[Real],
					i *Expr[A],
					signs, kernel, rounding, reads, smallError, iInI Fact,
				) {
					columns := a.Conjuncts(
						a.Have(
							"there are M columns",
							"finite({j:num | j < M}) ∧ card({j:num | j < M}) = M",
							By(
								At(num_segment.HasSizeBelowStrict, M),
								cardinality.HasSizeDef.Inst[Nat]().At(a.TermAs[Set[Nat]]("{j:num | j < M}"), M)),
						),
						"the columns are finitely many",
						"M of them")
					entries := a.Have(
						"at each column the sign is −1, 0 or 1 and the rounding is within e",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < M}",
							},
							Conclusion: "-1 ≤ v(j) ∧ v(j) ≤ 1 ∧ |real_of_int(R(i, j)) - r * real_of_int(P(i, j))| ≤ e",
						},
						BySets(Normalized, iInI, signs, rounding.At(i)),
					)
					roundedKills := a.Have(
						"so the rounded row kills v, as P's row does",
						"Σ_{j<M} R(i, j) * v(j) = 0",
						By(
							Normalized,
							iInI,
							columns[0],
							columns[1],
							smallError,
							entries,
							kernel.At(i),
							RoundedRowKernel.At(
								a.TermAs[Set[Nat]]("{j:num | j < M}"),
								a.TermAs[Fun[Nat, Int]]("λj:num. P(i, j)"),
								a.TermAs[Fun[Nat, Int]]("λj:num. R(i, j)"),
								v,
								r,
								e)),
					)
					inC := a.Have(
						"read in ℂ",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {j:num | j < M}, "+
							"    λj:num. (λk:A. λj:num. complex_of_real(real_of_int(R(k, j))))(i, j) * &real_of_int(v(j))) = "+
							"&0",
						By(
							roundedKills,
							columns[0],
							At(
								ctx.AtTypeVars(integerBilinearEmbeddingLaw, TypeBinder.BindA[Nat]()),
								a.TermAs[Set[Nat]]("{j:num | j < M}"),
								a.TermAs[Fun[Nat, Int]]("λj:num. R(i, j)"),
								v),
							At(real_int.OfNumBridge, a.TermAs[Nat]("0"))),
					)
					a.Show(
						"C reads R at the row i",
						BySets(
							Normalized,
							iInI,
							reads.At(i),
							inC,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()).At(
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								a.TermAs[Set[Nat]]("{j:num | j < M}"),
								a.TermAs[Fun[Nat, Complex]]("λj:num. complex_of_real(real_of_int(R(i, j))) * &real_of_int(v(j))"),
								a.TermAs[Fun[Nat, Complex]]("λj:num. C(i, j) * complex_of_real(real_of_int(v(j)))"))),
					)
				})
			distributeCutScaleLaw := ctx.Lemma(Statement{
				Binders: "∀K:set(A). ∀f g:(A → complex). ∀d:complex.",
				Hypotheses: []string{
					"finite(K)",
				},
				Conclusion: "d * module_sum(complex_add, &0, K, λk:A. f(k) * g(k)) = " +
					"module_sum(complex_add, &0, K, λk:A. d * g(k) * f(k))",
			},
				func(a *Argument, K *Expr[Set[A]], f, g *Arrow[A, Complex], d *Expr[Complex], finiteK Fact) {
					rearranged := a.Have(
						"in each term the scale d meets g(k) first",
						"module_sum(complex_add, &0, K, λk:A. d * (f(k) * g(k))) = "+
							"module_sum(complex_add, &0, K, λk:A. d * g(k) * f(k))",
						BySets(
							Normalized,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[A]()),
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								K,
								a.TermAs[Fun[A, Complex]]("λk:A. d * (f(k) * g(k))"),
								a.TermAs[Fun[A, Complex]]("λk:A. d * g(k) * f(k)")),
							comm_monoid.AssocOn.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
							comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
							complex_field.ComplexRingDef),
					)
					a.Show(
						"d goes into the finite sum",
						By(
							finiteK,
							rearranged,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								K, d, a.TermAs[Fun[A, Complex]]("λk:A. f(k) * g(k)")),
							set_basic.InUniv),
					)
				})
			// A sign vector v killed by the integer approximation P vanishes: rounding D · (X − 2^(c n) H) to the
			// integers R puts R within D / 2^(c n) of (D / d) P, so the rounded rows kill v, and F = R + 2^(c n) D H
			// with its scaled inverse C forces v to vanish by parity.
			roundingParityContradictionLaw := ctx.Lemma(Statement{
				Binders: "∀M q t o c n D:num. " +
					"∀d:real. " +
					"∀F C X Y:(num → num → complex). " +
					"∀P H:(num → num → int). " +
					"∀v:(num → int). " +
					"∀j:num.",
				Hypotheses: []string{
					"&0 < d",
					"q = 2 ^ t * o",
					"¬(2 ∣ o)",
					"t < c",
					"0 < n",
					"&M * (&D / &2 ^ (c * n)) < &1",
					"∀i l:num. " +
						"    i < M ∧ l < M ⇒ " +
						"    F(i, l) ∈ integer_image(complex_ring) ∧ " +
						"    C(l, i) ∈ integer_image(complex_ring) ∧ " +
						"    F(i, l) = &D * X(i, l) ∧ " +
						"    &d * Y(i, l) = &real_of_int(P(i, l)) ∧ " +
						"    |X(i, l) - Y(i, l) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(H(i, l))| ≤ " +
						"    &1 / &2 ^ (c * n)",
					"∀k l:num. " +
						"    k < M ∧ l < M ⇒ " +
						"    module_sum(complex_add, &0, {i:num | i < M}, λi:num. C(k, i) * F(i, l)) = " +
						"    COND(l = k, complex_of_real(&(q ^ n)), &0)",
					"∀l:num. l < M ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1",
					"∀i:num. i < M ⇒ Σ_{l<M} P(i, l) * v(l) = 0",
					"j < M",
				},
				Conclusion: "v(j) = 0",
			},
				func(
					a *Argument,
					M, q, t, o, c, n, D *Expr[Nat],
					d *Expr[Real],
					F, C, X, Y *Arrow2[Nat, Nat, Complex],
					P, H *Arrow2[Nat, Nat, Int],
					v *Arrow[Nat, Int],
					j *Expr[Nat],
					dPositive, qSplit, oddO, tBelowC, nPositive, smallError, entries, inverse, signs, kernel, jBelowM Fact,
				) {
					seg, segDef := a.LetAs[Set[Nat]]("Seg", "{i:num | i < M}")
					scale, scaleDef := a.LetAs[Complex](
						"scale", "complex_of_real(&(2 ^ (c * n))) * complex_of_real(&D)")
					digits, digitsDef := a.LetAs[Fun2[Nat, Nat, Complex]](
						"Hc", "λi:num. λl:num. complex_of_real(real_of_int(H(i, l)))")
					rounded, roundedDef := a.LetAs[Fun2[Nat, Nat, Complex]](
						"G", "λi:num. λl:num. F(i, l) - scale * Hc(i, l)")
					integers := a.Have(
						"the integers of ℂ form a commutative ring",
						"comm_ring_on(restrict_ring(complex_ring, integer_image(complex_ring)))",
						By(
							characteristic_zero.IntegerImageCommRing.At(a.TermAs[RingOps[Complex]]("complex_ring")),
							complex_field.CommRingOn),
					)
					integral := a.Have(
						"every integer lies in the integer image",
						"∀i:int. complex_of_real(real_of_int(i)) ∈ integer_image(complex_ring)",
						By(ComplexIntegerImage),
					)
					scaleIntegral := a.Have(
						"the scale 2^(c n) D is an integer",
						"scale ∈ integer_image(complex_ring)",
						By(
							Normalized,
							scaleDef,
							integers,
							integral,
							At(
								comm_ring.MulIn.Inst[Complex](),
								a.Term("restrict_ring(complex_ring, integer_image(complex_ring))")),
							At(
								module_record.RestrictRingDef.Inst[Complex](),
								a.Term("complex_ring"),
								a.TermAs[Set[Complex]]("integer_image(complex_ring)")),
							real_int.OfNumBridge),
					)
					digitsIntegral := a.Have(
						"the digits are integers",
						"∀i l:num. Hc(i, l) ∈ integer_image(complex_ring)",
						By(digitsDef, integral),
					)
					roundedIntegral := a.Have(
						"the rounded entries of the minor are integers",
						"∀i l:num. i ∈ Seg ∧ l ∈ Seg ⇒ G(i, l) ∈ integer_image(complex_ring)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							inSeg := b.Assume()
							correction := b.Have(
								"the correction scale · Hc(i, l) is an integer",
								"scale * Hc(i, l) ∈ integer_image(complex_ring)",
								By(
									integers,
									scaleIntegral,
									digitsIntegral.At(i, l),
									At(
										comm_ring.MulIn.Inst[Complex](),
										b.Term("restrict_ring(complex_ring, integer_image(complex_ring))"),
										scale,
										b.TermAs[Complex]("Hc(i, l)")),
									At(
										module_record.RestrictRingDef.Inst[Complex](),
										b.Term("complex_ring"),
										b.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
							)
							below := b.Have(
								"i and l lie below M",
								"i < M ∧ l < M",
								BySets(Normalized, segDef, inSeg),
							)
							b.Show(
								"G(i, l) is the integer F(i, l) less an integer",
								By(
									Normalized,
									below,
									roundedDef,
									integers,
									entries.At(i, l),
									correction,
									At(
										comm_ring.SubIn.Inst[Complex](),
										b.Term("restrict_ring(complex_ring, integer_image(complex_ring))"),
										b.TermAs[Complex]("F(i, l)"),
										b.TermAs[Complex]("scale * Hc(i, l)")),
									At(
										module_record.RestrictRingDef.Inst[Complex](),
										b.Term("complex_ring"),
										b.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
							)
						}),
					)
					representative := a.Have(
						"each rounded entry of the minor has an integer representative",
						"∀i l:num. ∃b:int. i ∈ Seg ∧ l ∈ Seg ⇒ G(i, l) = complex_of_real(real_of_int(b))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							b.Cases(b.TermAs[Bool]("i ∈ Seg ∧ l ∈ Seg"))
							b.When(
								"inside the minor the rounded entry is an integer",
								func(e *Argument, inside Fact) {
									e.Show(
										"it is the image of an integer",
										By(inside, roundedIntegral.At(i, l), ComplexIntegerImage.At(e.TermAs[Complex]("G(i, l)"))),
									)
								})
							b.Otherwise(
								"outside the minor any integer represents it",
								func(e *Argument, outside Fact) {
									e.Take(e.TermAs[Int]("0"))
									e.Show(
										"the implication holds vacuously",
										By(outside))
								})
						}),
					)
					rowRepresentatives := a.Have(
						"so each row of the minor has a row of integer representatives",
						"∀i:num. ∃f:(num → int). ∀l:num. i ∈ Seg ∧ l ∈ Seg ⇒ G(i, l) = complex_of_real(real_of_int(f(l)))",
						a.ForEach(func(i *Expr[Nat]) Action { return By(representative.At(i)) }),
					)
					R, representatives := a.ObtainAs[Fun2[Nat, Nat, Int]](
						"and the minor a matrix R of integer representatives",
						"∃R:(num → num → int). ∀i l:num. "+
							"    i ∈ Seg ∧ l ∈ Seg ⇒ G(i, l) = complex_of_real(real_of_int(R(i, l)))",
						By(rowRepresentatives),
						Named("R"),
					)
					roundingError := a.Have(
						"R rounds (D / d) P to within D / 2^(c n)",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i < M",
								"l < M",
							},
							Conclusion: "|real_of_int(R(i, l)) - &D / d * real_of_int(P(i, l))| ≤ &D / &2 ^ (c * n)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							below := b.Assume()
							inSeg := b.Have(
								"so i and l index the minor",
								"i ∈ Seg ∧ l ∈ Seg",
								BySets(Normalized, segDef, below),
							)
							roundedEntry := b.Have(
								"R(i, l) is D X(i, l) less its high digit",
								"complex_of_real(real_of_int(R(i, l))) = "+
									"complex_of_real(&D) * X(i, l) - complex_of_real(&(2 ^ (c * n))) * &D * &real_of_int(H(i, l))",
								By(inSeg, below, representatives.At(i, l), entries.At(i, l), digitsDef, roundedDef, scaleDef),
							)
							nonnegative := b.Have(
								"D is nonnegative",
								"&0 ≤ &D",
								ByArith(Normalized),
							)
							b.Show(
								"the scaled entry error bounds the rounding",
								By(
									below,
									dPositive,
									nonnegative,
									entries.At(i, l),
									digitsDef,
									roundedEntry,
									At(
										scaledEntryErrorLaw,
										b.TermAs[Complex]("X(i, l)"),
										b.TermAs[Complex]("Y(i, l)"),
										d,
										b.TermAs[Real]("&D"),
										b.TermAs[Nat]("c * n"),
										b.TermAs[Int]("P(i, l)"),
										b.TermAs[Int]("R(i, l)"),
										b.TermAs[Int]("H(i, l)")),
									At(real_pow.OfNumPow, b.TermAs[Nat]("2"), b.TermAs[Nat]("c * n"))),
							)
						}),
					)
					roundedReads := a.Have(
						"on the rows of the minor G reads R",
						"∀i l:num. i ∈ Seg ∧ l < M ⇒ G(i, l) = complex_of_real(real_of_int(R(i, l)))",
						BySets(Normalized, representatives, segDef),
					)
					rowsKernel := a.Have(
						"the rows of the minor of P kill v",
						"∀i:num. i ∈ Seg ⇒ Σ_{l<M} P(i, l) * v(l) = 0",
						BySets(Normalized, segDef, kernel),
					)
					rowsRounding := a.Have(
						"and R rounds them",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i ∈ Seg",
								"l < M",
							},
							Conclusion: "|real_of_int(R(i, l)) - &D / d * real_of_int(P(i, l))| ≤ &D / &2 ^ (c * n)",
						},
						BySets(Normalized, segDef, roundingError),
					)
					roundedKills := a.Have(
						"so the rounded rows kill v, the total error being below one",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ Seg",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    {l:num | l < M}, " +
								"    λl:num. G(i, l) * complex_of_real(real_of_int(v(l)))) = " +
								"&0",
						},
						By(
							smallError,
							signs,
							rowsKernel,
							rowsRounding,
							roundedReads,
							At(
								ctx.AtTypeVars(roundedComplexRowLaw, TypeBinder.BindA[Nat]()),
								seg,
								M,
								R,
								P,
								rounded,
								v,
								a.TermAs[Real]("&D / d"),
								a.TermAs[Real]("&D / &2 ^ (c * n)"))),
					)
					roundedKernel := a.Have(
						"the rounded minor kills v",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ Seg",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    Seg, " +
								"    λl:num. G(i, l) * complex_of_real(real_of_int(v(l)))) = " +
								"&0",
						},
						By(Normalized, segDef, roundedKills),
					)
					decomposition := a.Have(
						"F is the rounded minor plus 2^(c n) D times the integral digits",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i ∈ Seg",
								"l ∈ Seg",
							},
							Conclusion: "F(i, l) = G(i, l) + complex_of_real(&(2 ^ (c * n))) * &D * Hc(i, l) ∧ " +
								"Hc(i, l) ∈ integer_image(complex_ring) ∧ " +
								"C(l, i) ∈ integer_image(complex_ring)",
						},
						BySets(
							Normalized,
							segDef,
							roundedDef,
							scaleDef,
							entries,
							digitsIntegral,
							comm_ring.SubAddCancelOn.Read(complex_field.CommRingOn),
							complex_field.ComplexRingDef),
					)
					finiteSeg := a.Have(
						"the minor has finitely many indices",
						"finite(Seg)",
						By(segDef, At(num_segment.HasSizeBelowStrict, M), cardinality.HasSizeDef),
					)
					a.Show(
						"parity forces the sign v(j) to vanish",
						BySets(
							Normalized,
							segDef,
							finiteSeg,
							qSplit,
							oddO,
							tBelowC,
							nPositive,
							decomposition,
							signs,
							roundedKernel,
							inverse,
							jBelowM,
							At(
								ctx.AtTypeVars(matrixParityLaw, TypeBinder.BindA[Nat]()),
								seg,
								F,
								rounded,
								digits,
								C,
								v,
								q,
								t,
								o,
								c,
								n,
								D,
								j)),
					)
				})
			// A flattening whose rows expand through a ≤ r rows splits X across the cut into r separated terms: pad
			// the coefficients with zero from a on.
			rowExpansionCut := ctx.Lemma(Statement{
				Binders: "∀S:set(B). " +
					"∀X:site_tensor(complex, B). " +
					"∀U:set(B). " +
					"∀a r:num. " +
					"∀α β:(num → (B → num → num) → complex).",
				Hypotheses: []string{
					"U ⊆ S",
					"a ≤ r",
					"∀u v:(B → num → num). " +
						"    u ∈ indexed_functions(U, λs:B. λk:num. 0, X.labels) ∧ " +
						"    v ∈ indexed_functions(S ∖ U, λs:B. λk:num. 0, X.labels) ⇒ " +
						"    X.coeff(λs:B. COND(s ∈ U, u(s), v(s))) = " +
						"    module_sum(complex_add, &0, {i:num | i < a}, λi:num. α(i, u) * β(i, v))",
				},
				Conclusion: "modular_cut(S, U, X, r)",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					X *Expr[SiteTensor[Complex, B]],
					U *Expr[Set[B]],
					a, r *Expr[Nat],
					α, β *Arrow2[Nat, Fun2[B, Nat, Nat], Complex],
					UInS, small, expansion Fact,
				) {
					zero := arg.TermAs[Fun[Nat, Nat]]("λk:num. 0")
					labels := arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("X.labels")
					arg.Show(
						"pad the coefficients α with zero from a on",
						Simp(Fwd(ModularCutDef)),
						Witness(arg.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
							"λi:num. λu:(B → num → num). COND(i < a, α(i, u), &0)")),
						Witness(β),
						Derive(func(b *Argument) {
							x := b.FixAs[Fun2[B, Nat, Nat]]("x")
							admissible := b.Simplified(b.Assume(), Fwd(tensor_local_price.ModularIndicesDef))
							leftHalf := b.Have(
								"the restriction of x to U is a left cut word",
								"normalize_on(U, λk:num. 0, x) ∈ indexed_functions(U, λs:B. λk:num. 0, X.labels)",
								By(
									admissible,
									UInS,
									At(
										CutRestriction.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[B]()),
										S,
										U,
										zero,
										labels,
										x)),
							)
							rightSides := b.Have(
								"the sites off U are sites",
								"S ∖ U ⊆ S",
								BySets(),
							)
							rightHalf := b.Have(
								"and its restriction to S ∖ U a right cut word",
								"normalize_on(S ∖ U, λk:num. 0, x) ∈ indexed_functions(S ∖ U, λs:B. λk:num. 0, X.labels)",
								By(
									admissible,
									rightSides,
									At(
										CutRestriction.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[B]()),
										S,
										b.TermAs[Set[B]]("S ∖ U"),
										zero,
										labels,
										x)),
							)
							joined := b.Have(
								"the two restrictions join to x",
								"(λs:B. COND(s ∈ U, normalize_on(U, λk:num. 0, x, s), normalize_on(S ∖ U, λk:num. 0, x, s))) = x",
								By(
									UInS,
									admissible,
									At(
										CutRecombine.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[B]()),
										S,
										U,
										zero,
										labels,
										x)),
							)
							coefficient := b.Have(
								"so the coefficient at x expands through the a rows",
								"X.coeff(x) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    {i:num | i < a}, "+
									"    λi:num. α(i, normalize_on(U, λk:num. 0, x)) * β(i, normalize_on(S ∖ U, λk:num. 0, x)))",
								By(
									leftHalf,
									rightHalf,
									joined,
									expansion.At(
										b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(U, λk:num. 0, x)"),
										b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(S ∖ U, λk:num. 0, x)"))),
							)
							rightPadded := b.Have(
								"x padded with zero on U is its restriction to S ∖ U",
								"(λi:B. COND(i ∈ U, λk:num. 0, x(i))) = normalize_on(S ∖ U, λk:num. 0, x)",
								By(
									admissible,
									At(
										CutComplement.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[B]()),
										S,
										U,
										zero,
										labels,
										x)),
							)
							leftPadded := b.Have(
								"and x padded with zero off U its restriction to U",
								"(λi:B. COND(i ∈ U, x(i), λk:num. 0)) = normalize_on(U, λk:num. 0, x)",
								By(
									At(
										functions.NormalizeOnDef.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[Fun[Nat, Nat]]()),
										U,
										zero,
										x)),
							)
							b.Show(
								"the padded summands from a on drop out",
								Simp(Fwd(leftPadded), Fwd(rightPadded)),
								By(
									coefficient,
									small,
									At(
										removePaddedSummandsLaw,
										a,
										r,
										b.TermAs[Fun[Nat, Complex]]("λi:num. α(i, normalize_on(U, λk:num. 0, x))"),
										b.TermAs[Fun[Nat, Complex]]("λi:num. β(i, normalize_on(S ∖ U, λk:num. 0, x))"))),
							)
						}),
					)
				})
			// The minor: were X not split across the cut U into r terms, the rank a of its flattening would exceed r.
			// A basis E of actual rows and a basis K of actual columns give an a × a minor, its entries the
			// coefficients of X at the words joining the row labels left and the column labels right; d clears it
			// to the integer matrix B₀, and B₁ is its integral inverse up to the scalar q.
			minorStage := ctx.Lemma(Statement{
				Binders: "∀S:set(B). ∀X:site_tensor(complex, B). ∀U:set(B). ∀r:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, X)",
					"U ⊆ S",
					"¬modular_cut(S, U, X, r)",
				},
				Conclusion: "∃E:set((B → num → num) → complex). " +
					"∃K:set(((B → num → num) → complex) → complex). " +
					"∃left:(((B → num → num) → complex) → B → num → num). " +
					"∃right:((((B → num → num) → complex) → complex) → B → num → num). " +
					"    finite(E) ∧ " +
					"    finite(K) ∧ " +
					"    card(K) = card(E) ∧ " +
					"    r < card(E) ∧ " +
					"    (∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex). " +
					"        u ∈ E ∧ v ∈ K ⇒ (λs:B. COND(s ∈ U, left(u, s), right(v, s))) ∈ modular_indices(S, X)) ∧ " +
					"    (∃d q:num. " +
					"    ∃B₀:(((B → num → num) → complex) → (((B → num → num) → complex) → complex) → int). " +
					"    ∃B₁:((((B → num → num) → complex) → complex) → ((B → num → num) → complex) → int). " +
					"        0 < d ∧ " +
					"        0 < q ∧ " +
					"        (∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex). " +
					"            u ∈ E ∧ v ∈ K ⇒ " +
					"            &d * X.coeff(λs:B. COND(s ∈ U, left(u, s), right(v, s))) = " +
					"            &real_of_int(B₀(u, v))) ∧ " +
					"        (∀u w:((B → num → num) → complex). " +
					"            u ∈ E ∧ w ∈ E ⇒ " +
					"            module_sum(complex_add, " +
					"                &0, " +
					"                K, " +
					"                λv:(((B → num → num) → complex) → complex). " +
					"                    complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = " +
					"            COND(u = w, complex_of_real(&q), &0)))",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					X *Expr[SiteTensor[Complex, B]],
					U *Expr[Set[B]],
					r *Expr[Nat],
					onX, UInS, noCut Fact,
				) {
					modularRing := arg.Term("field_ring(modular_base)")
					baseField := arg.Have(
						"the modular base is a field",
						"field_on(modular_base)",
						By(ModularBaseField),
					)
					scalarRing := arg.Have(
						"so its ring is a commutative ring",
						"comm_ring_on(field_ring(modular_base))",
						By(baseField, field.RingOn),
					)
					finiteSites := arg.Have(
						"the sites are finitely many",
						"finite(S)",
						By(
							onX,
							At(
								site_tensor.SiteTensorOnDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								modularRing,
								S,
								X)),
					)
					finiteLabels := arg.Have(
						"the labels of X are finitely many at every site",
						"∀s:B. finite(X.labels(s))",
						By(
							onX,
							At(
								site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								modularRing,
								S,
								X)),
					)
					finiteSides := arg.Have(
						"both sides of the cut have finitely many sites",
						"finite(U) ∧ finite(S ∖ U)",
						By(finiteSites, UInS, finite_set.FiniteSubset, finite_set.FiniteDiff),
					)
					rightWords, JDef := arg.LetAs[Set[Fun2[B, Nat, Nat]]](
						"J", "indexed_functions(S ∖ U, λs:B. λk:num. 0, X.labels)")
					leftWords, IDef := arg.LetAs[Set[Fun2[B, Nat, Nat]]](
						"I", "indexed_functions(U, λs:B. λk:num. 0, X.labels)")
					finiteJ := arg.Have(
						"the right cut words J are finitely many",
						"finite(J)",
						By(
							Normalized,
							JDef,
							finiteSides,
							finiteLabels,
							At(
								indexed_functions.IndexedFunctionsFinite.Inst(
									TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindI[B]()),
								arg.TermAs[Set[B]]("S ∖ U"),
								arg.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
								arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("X.labels"))),
					)
					padded, PDef := arg.LetAs[Fun2[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat], Complex]](
						"P",
						"λu:(B → num → num). λv:(B → num → num). "+
							"    COND(v ∈ J, X.coeff(λs:B. COND(s ∈ U, u(s), v(s))), field_ring(modular_base).zero)")
					rationalCoefficients := arg.Have(
						"the coefficients of X are modular scalars",
						"∀x:(B → num → num). X.coeff(x) ∈ field_ring(modular_base).carrier",
						By(
							scalarRing,
							onX,
							At(
								site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								modularRing,
								S,
								X)),
					)
					paddedRows := arg.Have(
						"each row P(u) of the flattening, padded with zero off J, lies in the free module over J",
						"∀u:(B → num → num). P(u) ∈ free_module_record(field_ring(modular_base), J).carrier",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[B, Nat, Nat]]("u")
							offJ := b.Have(
								"the row vanishes off J",
								"∀v:(B → num → num). v ∉ J ⇒ P(u, v) = complex_of_real(&0)",
								By(PDef),
							)
							entries := b.Have(
								"its entries are modular scalars",
								"∀v:(B → num → num). P(u, v) ∈ field_ring(modular_base).carrier",
								Derive(func(c *Argument) {
									v := c.FixAs[Fun2[B, Nat, Nat]]("v")
									c.Cases(c.TermAs[Bool]("v ∈ J"))
									c.When(
										"on J the entry is a coefficient of X",
										func(e *Argument, inJ Fact) {
											e.Show(
												"at the word joining u and v",
												By(
													PDef,
													inJ,
													rationalCoefficients.At(e.TermAs[Fun2[B, Nat, Nat]]("λs:B. COND(s ∈ U, u(s), v(s))"))),
											)
										})
									c.Otherwise(
										"off J it is zero",
										func(e *Argument, outside Fact) {
											e.Show(
												"zero is a modular scalar",
												By(Normalized, offJ.At(v), outside, scalarRing, At(comm_ring.ZeroIn.Inst[Complex](), modularRing)),
											)
										})
								}),
							)
							b.Show(
								"a modular function on the finite J vanishing off it is in the free module",
								By(
									finiteJ,
									entries,
									offJ,
									At(
										free_module.FiniteFreeModuleMember.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun2[B, Nat, Nat]]()),
										modularRing,
										rightWords,
										b.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("P(u)"))),
							)
						}),
					)
					rows, DDef := arg.LetAs[Set[Fun[Fun2[B, Nat, Nat], Complex]]]("D", "image(P, I)")
					rowsInModule := arg.Have(
						"so the rows D lie in the free module over J",
						"D ⊆ free_module_record(field_ring(modular_base), J).carrier",
						BySets(DDef, paddedRows),
					)
					rowBasisSet, rowBasis := arg.ObtainAs[Set[Fun[Fun2[B, Nat, Nat], Complex]]](
						"choose actual rows E forming a basis of the row span",
						"∃E:set((B → num → num) → complex). "+
							"    E ⊆ D ∧ "+
							"    finite(E) ∧ "+
							"    card(E) ≤ card(J) ∧ "+
							"    module_independent(field_ring(modular_base), "+
							"        free_module_record(field_ring(modular_base), J), "+
							"        E) ∧ "+
							"    module_span(field_ring(modular_base), free_module_record(field_ring(modular_base), J), E) = "+
							"    module_span(field_ring(modular_base), free_module_record(field_ring(modular_base), J), D)",
						By(
							baseField,
							finiteJ,
							rowsInModule,
							At(
								module_dimension.IndependentSpanningSubset.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
								arg.TermAs[FieldOps[Complex]]("modular_base"),
								rightWords,
								rows)),
						Named("E"),
					)
					rowBasisParts := arg.Conjuncts(
						rowBasis,
						"the basis rows are rows of the flattening",
						"they are finitely many",
						"at most card(J) of them",
						"they are independent",
						"they span the row space")
					coordinateSpace, WDef := arg.LetAs[module_record.ModuleOps[Complex, Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]](
						"W", "free_module_record(field_ring(modular_base), E)")
					columnVectors, CDef := arg.LetAs[Fun2[Fun2[B, Nat, Nat], Fun[Fun2[B, Nat, Nat], Complex], Complex]](
						"C", "λv:(B → num → num). λu:((B → num → num) → complex). COND(u ∈ E, u(v), modular_base.zero)")
					columnsSpan := arg.Have(
						"the actual columns C(v), read on the basis rows, span W",
						"module_span(field_ring(modular_base), W, image(C, J)) = W.carrier",
						WDef.Rw(),
						By(
							baseField,
							finiteJ,
							rowBasisParts[1],
							rowBasisParts[3],
							CDef,
							At(
								module_dimension.ColumnsSpan.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
								arg.TermAs[FieldOps[Complex]]("modular_base"),
								rightWords,
								rowBasisSet)),
					)
					columnModule := arg.Have(
						"W is a module",
						"module_on(field_ring(modular_base), W)",
						By(
							Normalized,
							scalarRing,
							WDef,
							At(
								free_module.FreeModuleOn.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun[Fun2[B, Nat, Nat], Complex]]()),
								modularRing,
								rowBasisSet)),
					)
					scalarField := arg.Have(
						"the scalars form a field on their carrier",
						"ring_subfield(field_ring(modular_base), modular_base.inv, field_ring(modular_base).carrier)",
						By(
							baseField,
							At(field.FieldRingSubfield.Inst[Complex](), arg.TermAs[FieldOps[Complex]]("modular_base"))),
					)
					columnBasisSet, columnBasis := arg.ObtainAs[Set[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]](
						"choose a basis K of W consisting of actual columns",
						"∃K:set(((B → num → num) → complex) → complex). "+
							"    K ⊆ image(C, J) ∧ module_basis(field_ring(modular_base), W, K)",
						By(
							columnModule,
							scalarField,
							columnsSpan,
							At(
								linear_independence.BasisWithinSpanning.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]()),
								modularRing,
								coordinateSpace,
								arg.TermAs[Fun[Complex, Complex]]("modular_base.inv"),
								arg.TermAs[Set[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]]("image(C, J)"))),
						Named("K"),
					)
					columnBasisParts := arg.Conjuncts(
						columnBasis,
						"the basis columns are actual columns",
						"they form a basis of W")
					rowDimension := arg.Have(
						"W has dimension card(E)",
						"finite_dimensional(field_ring(modular_base), W) ∧ "+
							"module_dim(field_ring(modular_base), W) = card(E)",
						By(
							Normalized,
							rowBasisParts[1],
							WDef,
							scalarField,
							At(
								module_dimension.FreeModuleFiniteDim.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun[Fun2[B, Nat, Nat], Complex]]()),
								modularRing,
								arg.TermAs[Fun[Complex, Complex]]("modular_base.inv"),
								rowBasisSet)),
					)
					square := arg.Have(
						"so as many columns as rows are selected",
						"finite(K) ∧ card(K) = card(E)",
						By(
							Normalized,
							columnModule,
							scalarField,
							columnBasisParts[1],
							rowDimension,
							At(
								module_dimension.FiniteDimensionalBasis.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]()),
								modularRing,
								coordinateSpace,
								arg.TermAs[Fun[Complex, Complex]]("modular_base.inv"),
								columnBasisSet)),
					)
					rowLabel, leftDef := arg.LetAs[Fun2[Fun[Fun2[B, Nat, Nat], Complex], B, Fun[Nat, Nat]]](
						"left", "inverse_on(I, P)")
					columnLabel, rightDef := arg.LetAs[Fun2[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], B, Fun[Nat, Nat]]](
						"right", "inverse_on(J, C)")
					rowLabels := arg.Have(
						"each basis row u is the row of its label left(u)",
						"∀u:((B → num → num) → complex). u ∈ E ⇒ left(u) ∈ I ∧ P(left(u)) = u",
						BySets(
							Normalized,
							rowBasisParts[0],
							DDef,
							leftDef,
							At(
								functions.InverseOnIn.Inst(
									TypeBinder.BindA[Fun2[B, Nat, Nat]](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
								leftWords,
								padded),
							At(
								functions.InverseOnRight.Inst(
									TypeBinder.BindA[Fun2[B, Nat, Nat]](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
								leftWords,
								padded)),
					)
					columnLabels := arg.Have(
						"each basis column v is the column of its label right(v)",
						"∀v:(((B → num → num) → complex) → complex). v ∈ K ⇒ right(v) ∈ J ∧ C(right(v)) = v",
						BySets(
							Normalized,
							columnBasisParts[0],
							rightDef,
							At(
								functions.InverseOnIn.Inst(
									TypeBinder.BindA[Fun2[B, Nat, Nat]](),
									TypeBinder.BindB[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]()),
								rightWords,
								columnVectors),
							At(
								functions.InverseOnRight.Inst(
									TypeBinder.BindA[Fun2[B, Nat, Nat]](),
									TypeBinder.BindB[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]()),
								rightWords,
								columnVectors)),
					)
					inversePairing := arg.Have(
						"the coordinates of the delta at j in the basis K pair with the rows to the delta at j",
						Statement{
							Binders: "∀i j:((B → num → num) → complex).",
							Hypotheses: []string{
								"i ∈ E",
								"j ∈ E",
							},
							Conclusion: "module_sum(modular_base.add, " +
								"    modular_base.zero, " +
								"    K, " +
								"    λv:(((B → num → num) → complex) → complex). " +
								"        modular_base.mul(module_basis_coordinates(field_ring(modular_base), " +
								"                W, " +
								"                K, " +
								"                delta_at(modular_base.zero, modular_base.one, j), " +
								"                v), " +
								"            v(i))) = " +
								"delta_at(modular_base.zero, modular_base.one, j, i)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("i")
							j := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("j")
							inE := b.Assume()
							b.Show(
								"expand the delta at j in the basis K",
								WDef.Rw(),
								By(
									baseField,
									rowBasisParts[1],
									square,
									inE,
									WDef,
									columnBasisParts[1],
									At(
										module_dimension.DeltaBasisExpansionEntry.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
										b.TermAs[FieldOps[Complex]]("modular_base"),
										rowBasisSet,
										columnBasisSet,
										i,
										j)),
							)
						}),
					)
					entryWords := arg.Have(
						"the minor entry v(u) is the coefficient of X at the word joining left(u) and right(v)",
						Statement{
							Binders: "∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex).",
							Hypotheses: []string{
								"u ∈ E",
								"v ∈ K",
							},
							Conclusion: "v(u) = X.coeff(λs:B. COND(s ∈ U, left(u, s), right(v, s)))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("u")
							v := b.FixAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]("v")
							inside := b.Conjuncts(
								b.Assume(),
								"u is a basis row",
								"v is a basis column")
							row := b.Have(
								"u is the row of left(u)",
								"P(left(u)) = u",
								By(rowLabels.At(u), inside[0]),
							)
							column := b.Have(
								"v is the column of right(v)",
								"right(v) ∈ J ∧ C(right(v)) = v",
								By(columnLabels.At(v), inside[1]),
							)
							evaluation := b.Have(
								"so v(u) is the entry of u at right(v)",
								"v(u) = u(right(v))",
								By(inside[0], CDef, column),
							)
							b.Show(
								"which is the coefficient of X at the joined word",
								By(evaluation, PDef, row, column),
							)
						}),
					)
					rowSpace, VDef := arg.LetAs[module_record.ModuleOps[Complex, Fun[Fun2[B, Nat, Nat], Complex]]](
						"V", "free_module_record(field_ring(modular_base), J)")
					rowSpan, NDef := arg.LetAs[Set[Fun[Fun2[B, Nat, Nat], Complex]]](
						"N", "module_span(field_ring(modular_base), V, D)")
					rowSpanModule, MDef := arg.LetAs[module_record.ModuleOps[Complex, Fun[Fun2[B, Nat, Nat], Complex]]](
						"M", "restrict_module(V, N)")
					rowModule := arg.Have(
						"V is a module",
						"module_on(field_ring(modular_base), V)",
						By(
							Normalized,
							scalarRing,
							VDef,
							At(
								free_module.FreeModuleOn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun2[B, Nat, Nat]]()),
								modularRing,
								rightWords)),
					)
					rowSpanSubmodule := arg.Have(
						"the row span N is a submodule of V",
						"submodule(field_ring(modular_base), V, N)",
						By(
							Normalized,
							rowModule,
							rowsInModule,
							NDef,
							At(
								submodule.SpanSubmodule.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
								modularRing,
								rowSpace,
								rows)),
					)
					rowSpanOperations := arg.Have(
						"so M, the row span with the operations of V, is a module",
						"module_on(field_ring(modular_base), M)",
						By(
							Normalized,
							rowModule,
							rowSpanSubmodule,
							MDef,
							At(
								submodule.SubmoduleModuleOn.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
								modularRing,
								rowSpace,
								rowSpan)),
					)
					rowSpanBasis := arg.Have(
						"and E is a basis of M",
						"module_basis(field_ring(modular_base), M, E)",
						By(
							Normalized,
							rowModule,
							rowSpanSubmodule,
							MDef,
							NDef,
							rowBasisParts[3],
							rowBasisParts[4],
							At(
								linear_independence.BasisRestrict.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
								modularRing,
								rowSpace,
								rowSpan,
								rowBasisSet)),
					)
					rowsInSpan := arg.Have(
						"every row of the flattening lies in M",
						"∀u:(B → num → num). u ∈ I ⇒ P(u) ∈ M.carrier",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[B, Nat, Nat]]("u")
							inI := b.Assume()
							inRows := b.Have(
								"P(u) is a row",
								"P(u) ∈ D",
								BySets(inI, DDef),
							)
							inSpan := b.Have(
								"so it lies in the row span",
								"P(u) ∈ N",
								BySets(
									inRows,
									NDef,
									At(
										submodule.SubsetSpan.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
										modularRing,
										rowSpace,
										rows)),
							)
							b.Show(
								"the carrier of M is the row span",
								MDef.Rw(),
								Simp(Fwd(module_record.RestrictModuleFields)),
								By(inSpan),
							)
						}),
					)
					rowEntriesRational := arg.Have(
						"the entries of a basis row are modular scalars",
						Statement{
							Binders: "∀e:((B → num → num) → complex).",
							Hypotheses: []string{
								"e ∈ E",
							},
							Conclusion: "∀v:(B → num → num). e(v) ∈ field_ring(modular_base).carrier",
						},
						Derive(func(b *Argument) {
							e := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("e")
							inE := b.Assume()
							inV := b.Have(
								"a basis row lies in V",
								"e ∈ V.carrier",
								BySets(rowBasisParts[0], rowsInModule, inE),
							)
							b.Show(
								"the values of a vector of the free module are scalars",
								VDef.Rw(),
								By(
									VDef,
									inV,
									At(
										free_module.FreeModuleValueIn.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
										modularRing,
										rightWords,
										e)),
							)
						}),
					)
					rowCoordinates := arg.Have(
						"each row of the flattening is recovered from its coordinates in the basis E",
						Statement{
							Binders: "∀u v:(B → num → num).",
							Hypotheses: []string{
								"u ∈ I",
							},
							Conclusion: "P(u, v) = " +
								"module_sum(field_ring(modular_base).add, " +
								"    field_ring(modular_base).zero, " +
								"    E, " +
								"    λe:((B → num → num) → complex). " +
								"        field_ring(modular_base).mul( " +
								"            module_basis_coordinates(field_ring(modular_base), M, E, P(u), e), e(v)))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun2[B, Nat, Nat]]("u")
							v := b.FixAs[Fun2[B, Nat, Nat]]("v")
							inI := b.Assume()
							coordinates := b.Conjuncts(
								b.Have(
									"the coordinates of P(u) in the basis E are modular scalars, and expand it",
									"(∀e:((B → num → num) → complex). "+
										"    e ∈ E ⇒ "+
										"    module_basis_coordinates(field_ring(modular_base), M, E, P(u), e) ∈ "+
										"    field_ring(modular_base).carrier) ∧ "+
										"module_sum(M.add, "+
										"    M.zero, "+
										"    E, "+
										"    λe:((B → num → num) → complex). "+
										"        M.smul(module_basis_coordinates(field_ring(modular_base), M, E, P(u), e), e)) = "+
										"P(u)",
									By(
										rowSpanOperations,
										rowSpanBasis,
										rowBasisParts[1],
										rowsInSpan.At(u),
										inI,
										At(
											module_dimension.BasisCoordinatesSpec.Inst(
												TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Fun2[B, Nat, Nat], Complex]]()),
											modularRing,
											rowSpanModule,
											rowBasisSet,
											b.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("P(u)"))),
								),
								"the coordinates are modular scalars",
								"they expand P(u)")
							expansion := b.Have(
								"the expansion read in V",
								"module_sum(V.add, "+
									"    V.zero, "+
									"    E, "+
									"    λe:((B → num → num) → complex). "+
									"        V.smul(module_basis_coordinates(field_ring(modular_base), M, E, P(u), e), e)) = "+
									"P(u)",
								coordinates[1].Simp(Fwd(MDef), Fwd(module_record.RestrictModuleFields)),
								MDef.Rw(),
								By(coordinates[1]),
							)
							evaluated := b.Have(
								"evaluated at v",
								"module_sum(V.add, "+
									"    V.zero, "+
									"    E, "+
									"    λe:((B → num → num) → complex). "+
									"        V.smul(module_basis_coordinates(field_ring(modular_base), M, E, P(u), e), e), "+
									"    v) = "+
									"module_sum(field_ring(modular_base).add, "+
									"    field_ring(modular_base).zero, "+
									"    E, "+
									"    λe:((B → num → num) → complex). "+
									"        field_ring(modular_base).mul( "+
									"            module_basis_coordinates(field_ring(modular_base), M, E, P(u), e), e(v)))",
								VDef.Rw(),
								By(
									scalarRing,
									rowBasisParts[1],
									coordinates[0],
									rowEntriesRational,
									At(
										free_module.FreeModuleSumApply.Inst(
											TypeBinder.BindA[Complex](),
											TypeBinder.BindB[Fun2[B, Nat, Nat]](),
											TypeBinder.BindC[Fun[Fun2[B, Nat, Nat], Complex]]()),
										modularRing,
										rightWords,
										rowBasisSet,
										b.TermAs[Fun2[Fun[Fun2[B, Nat, Nat], Complex], Fun2[B, Nat, Nat], Complex]](
											"λe:((B → num → num) → complex). e"),
										b.TermAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]](
											"module_basis_coordinates(field_ring(modular_base), M, E, P(u))"),
										v)),
							)
							b.Show(
								"so P(u, v) is the sum of the coordinates times the entries at v",
								By(expansion, evaluated),
							)
						}),
					)
					rank, aDef := arg.LetAs[Nat]("a", "card(E)")
					rowNumbers, rowNumbering := arg.ObtainAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"number the basis rows f(i), i < a, one-to-one",
						"∃f:(num → (B → num → num) → complex). "+
							"    (∀i:num. i < a ⇒ f(i) ∈ E) ∧ "+
							"    (∀u:((B → num → num) → complex). u ∈ E ⇒ ∃i:num. i < a ∧ f(i) = u) ∧ "+
							"    injective_on({i:num | i < a}, f)",
						By(Normalized, rowBasisParts[1], aDef, num_segment.FiniteEnumeration.At(rowBasisSet)),
						Named("f"),
					)
					rowEnumeration := arg.Have(
						"so f lists the basis rows",
						"injective_on({i:num | i < a}, f) ∧ image(f, {i:num | i < a}) = E",
						BySets(rowNumbering),
					)
					rationalArithmetic := arg.Have(
						"the arithmetic of the modular scalars is that of ℂ",
						"field_ring(modular_base).add = complex_add ∧ "+
							"field_ring(modular_base).zero = &0 ∧ "+
							"field_ring(modular_base).mul = complex_mul",
						By(
							ModularBaseDef,
							At(
								field.RestrictFieldRing.Inst[Complex](),
								arg.TermAs[FieldOps[Complex]]("complex_field_ops"),
								arg.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
							complex_field.ComplexFieldRing,
							module_record.RestrictRingDef,
							complex_field.ComplexRingDef),
					)
					cutExpansion := arg.Have(
						"so each row expands over the basis rows in ℂ",
						Statement{
							Binders: "∀u v:(B → num → num).",
							Hypotheses: []string{
								"u ∈ I",
							},
							Conclusion: "P(u, v) = " +
								"module_sum(complex_add, " +
								"    &0, " +
								"    E, " +
								"    λe:((B → num → num) → complex). " +
								"        module_basis_coordinates(field_ring(modular_base), M, E, P(u), e) * e(v))",
						},
						By(rowCoordinates, rationalArithmetic),
					)
					finiteRowNumbers := arg.Have(
						"the numbers below a are finitely many",
						"finite({i:num | i < a})",
						By(At(num_segment.FiniteBelowStrict, rank)),
					)
					expansion := arg.Have(
						"so each coefficient of X at a pair of cut words expands through the a basis rows",
						Statement{
							Binders: "∀u v:(B → num → num).",
							Hypotheses: []string{
								"u ∈ I",
								"v ∈ J",
							},
							Conclusion: "X.coeff(λs:B. COND(s ∈ U, u(s), v(s))) = " +
								"module_sum(complex_add, " +
								"    &0, " +
								"    {i:num | i < a}, " +
								"    λi:num. module_basis_coordinates(field_ring(modular_base), M, E, P(u), f(i)) * f(i, v))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun2[B, Nat, Nat]]("u")
							v := b.FixAs[Fun2[B, Nat, Nat]]("v")
							inside := b.Conjuncts(
								b.Assume(),
								"u is a left cut word",
								"v is a right cut word")
							b.Show(
								"P(u, v) is that coefficient on J, and the basis rows are the f(i)",
								BySets(
									Normalized,
									PDef,
									inside[1],
									cutExpansion.At(u, v),
									inside[0],
									finiteRowNumbers,
									rowEnumeration,
									At(
										finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
										b.TermAs[Set[Nat]]("{i:num | i < a}"),
										rowNumbers,
										b.TermAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]](
											"λe:((B → num → num) → complex). "+
												"    module_basis_coordinates(field_ring(modular_base), M, E, P(u), e) * e(v)"))),
							)
						}),
					)
					notSmall := arg.Have(
						"a ≤ r would split X across the cut into r terms",
						"¬(a ≤ r)",
						By(
							noCut,
							UInS,
							IDef,
							JDef,
							expansion,
							At(
								rowExpansionCut,
								S,
								X,
								U,
								rank,
								r,
								arg.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
									"λi:num. λu:(B → num → num). module_basis_coordinates(field_ring(modular_base), M, E, P(u), f(i))"),
								arg.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]]("λi:num. λv:(B → num → num). f(i, v)"))),
					)
					rankGap := arg.Have(
						"so the rank a exceeds r",
						"r < a",
						ByArith(notSmall),
					)
					sameScalars := arg.Have(
						"the modular field and its ring have the same scalars",
						"field_ring(modular_base).carrier = modular_base.carrier",
						By(baseField, field.FieldRingDef),
					)
					inverseRational := arg.Have(
						"the coordinates of a delta in the basis K are modular scalars",
						Statement{
							Binders: "∀v:(((B → num → num) → complex) → complex). ∀j:((B → num → num) → complex).",
							Hypotheses: []string{
								"v ∈ K",
								"j ∈ E",
							},
							Conclusion: "module_basis_coordinates(field_ring(modular_base), " +
								"    W, " +
								"    K, " +
								"    delta_at(modular_base.zero, modular_base.one, j), " +
								"    v) ∈ " +
								"modular_base.carrier",
						},
						Derive(func(b *Argument) {
							b.FixAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]("v")
							j := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("j")
							inside := b.Conjuncts(
								b.Assume(),
								"v is a basis column",
								"j is a basis row")
							delta := b.Have(
								"the delta at j lies in W",
								"delta_at(modular_base.zero, modular_base.one, j) ∈ W.carrier",
								WDef.Rw(),
								Simp(Fwd(field.FieldRingDef)),
								By(
									inside[1],
									scalarRing,
									At(
										free_module.DeltaAtIn.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun[Fun2[B, Nat, Nat], Complex]]()),
										modularRing,
										rowBasisSet,
										j),
									At(field.FieldRingDef.Inst[Complex](), b.TermAs[FieldOps[Complex]]("modular_base"))),
							)
							b.Show(
								"the coordinates of a vector of W in a basis are scalars",
								By(
									delta,
									square,
									columnBasisParts[1],
									inside[0],
									sameScalars,
									At(
										module_dimension.BasisCoordinatesSpec.Read(columnModule),
										columnBasisSet,
										b.TermAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]](
											"delta_at(modular_base.zero, modular_base.one, j)"))),
							)
						}),
					)
					minorRational := arg.Have(
						"the entries of the minor are modular scalars",
						Statement{
							Binders: "∀j:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex).",
							Hypotheses: []string{
								"j ∈ E",
								"v ∈ K",
							},
							Conclusion: "v(j) ∈ modular_base.carrier",
						},
						By(Normalized, rationalCoefficients, entryWords, sameScalars),
					)
					complexOperations := arg.Conjuncts(
						arg.Have(
							"the operations of the modular base are those of ℂ",
							"modular_base.add = complex_add ∧ "+
								"modular_base.mul = complex_mul ∧ "+
								"modular_base.zero = complex_of_real(&0) ∧ "+
								"modular_base.one = complex_of_real(&1)",
							By(ModularBaseDef, field.RestrictFieldDef, complex_field.ComplexFieldOpsDef),
						),
						"its addition is that of ℂ",
						"its multiplication is that of ℂ",
						"its zero is 0",
						"its one is 1")
					inverseComplex := arg.Have(
						"read in ℂ, the coordinates of the deltas invert the minor",
						Statement{
							Binders: "∀u w:((B → num → num) → complex).",
							Hypotheses: []string{
								"u ∈ E",
								"w ∈ E",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    K, " +
								"    λv:(((B → num → num) → complex) → complex). " +
								"        module_basis_coordinates(field_ring(modular_base), " +
								"            W, " +
								"            K, " +
								"            delta_at(modular_base.zero, modular_base.one, u), " +
								"            v) * " +
								"        v(w)) = " +
								"COND(u = w, complex_of_real(&1), &0)",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("u")
							w := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("w")
							inE := b.Assume()
							b.Show(
								"the delta at u takes 1 at u and 0 elsewhere",
								By(
									inE,
									inversePairing.At(w, u),
									complexOperations[0],
									complexOperations[1],
									complexOperations[2],
									complexOperations[3],
									At(
										free_module.DeltaAtDef.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun[Fun2[B, Nat, Nat], Complex]]()),
										b.TermAs[Complex]("complex_of_real(&0)"),
										b.TermAs[Complex]("complex_of_real(&1)"),
										u,
										w)),
							)
						}),
					)
					denominator, scale, minorInteger, inverseInteger, cleared := arg.Unpack4As[
						Nat,
						Nat,
						Fun2[Fun[Fun2[B, Nat, Nat], Complex], Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Int],
						Fun2[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Fun[Fun2[B, Nat, Nat], Complex], Int]](
						GroupPremises(
							rowBasisParts[1],
							square,
							minorRational,
							inverseRational,
							inverseComplex,
							ClearedMatrixInverse.At(
								rowBasisSet,
								columnBasisSet,
								arg.TermAs[Fun2[Fun[Fun2[B, Nat, Nat], Complex], Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Complex]](
									"λu:((B → num → num) → complex). λv:(((B → num → num) → complex) → complex). v(u)"),
								arg.TermAs[Fun2[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Fun[Fun2[B, Nat, Nat], Complex], Complex]](
									"λv:(((B → num → num) → complex) → complex). λj:((B → num → num) → complex). "+
										"    module_basis_coordinates(field_ring(modular_base), "+
										"        W, "+
										"        K, "+
										"        delta_at(modular_base.zero, modular_base.one, j), "+
										"        v)"))),
						"d₀", "q", "B₀", "B₁")
					clearedParts := arg.Conjuncts(
						cleared,
						"d₀ is positive",
						"q is positive",
						"d₀ clears the minor to B₀",
						"B₁ inverts B₀ up to q")
					joinedWords := arg.Have(
						"the words joining the labels of a basis row and a basis column are indices of X",
						Statement{
							Binders: "∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex).",
							Hypotheses: []string{
								"u ∈ E",
								"v ∈ K",
							},
							Conclusion: "(λs:B. COND(s ∈ U, left(u, s), right(v, s))) ∈ modular_indices(S, X)",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("u")
							v := b.FixAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]("v")
							inside := b.Conjuncts(
								b.Assume(),
								"u is a basis row",
								"v is a basis column")
							labels := b.Have(
								"left(u) is a left cut word and right(v) a right one",
								"left(u) ∈ I ∧ right(v) ∈ J",
								By(inside[0], inside[1], rowLabels.At(u), columnLabels.At(v)),
							)
							b.Show(
								"two cut words join to an index",
								Simp(Fwd(tensor_local_price.ModularIndicesDef)),
								By(
									UInS,
									IDef,
									JDef,
									labels,
									At(
										CutJoin.Inst(TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[B]()),
										S,
										U,
										b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
										b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("X.labels"),
										b.TermAs[Fun2[B, Nat, Nat]]("left(u)"),
										b.TermAs[Fun2[B, Nat, Nat]]("right(v)"))),
							)
						}),
					)
					clearedMinor := arg.Have(
						"d₀ clears each coefficient of the minor to the integer B₀",
						Statement{
							Binders: "∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex).",
							Hypotheses: []string{
								"u ∈ E",
								"v ∈ K",
							},
							Conclusion: "&d₀ * X.coeff(λs:B. COND(s ∈ U, left(u, s), right(v, s))) = &real_of_int(B₀(u, v))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Fun2[B, Nat, Nat], Complex]]("u")
							v := b.FixAs[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]]("v")
							inside := b.Assume()
							b.Show(
								"the entry v(u) is the coefficient at the joined word",
								By(inside, entryWords.At(u, v), clearedParts[2].At(u, v)),
							)
						}),
					)
					integral := arg.Have(
						"the cleared minor and its integral inverse",
						"∃d q:num. "+
							"∃B₀:(((B → num → num) → complex) → (((B → num → num) → complex) → complex) → int). "+
							"∃B₁:((((B → num → num) → complex) → complex) → ((B → num → num) → complex) → int). "+
							"    0 < d ∧ "+
							"    0 < q ∧ "+
							"    (∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex). "+
							"        u ∈ E ∧ v ∈ K ⇒ "+
							"        &d * X.coeff(λs:B. COND(s ∈ U, left(u, s), right(v, s))) = &real_of_int(B₀(u, v))) ∧ "+
							"    (∀u w:((B → num → num) → complex). "+
							"        u ∈ E ∧ w ∈ E ⇒ "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            K, "+
							"            λv:(((B → num → num) → complex) → complex). "+
							"                complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = "+
							"        COND(u = w, complex_of_real(&q), &0))",
						Derive(func(b *Argument) {
							b.Take(denominator)
							b.Take(scale)
							b.Take(minorInteger)
							b.Take(inverseInteger)
							b.Show(
								"take d₀, q, B₀ and B₁",
								By(clearedParts[0], clearedParts[1], clearedMinor, clearedParts[3]),
							)
						}),
					)
					arg.Take(rowBasisSet)
					arg.Take(columnBasisSet)
					arg.Take(rowLabel)
					arg.Take(columnLabel)
					arg.Show(
						"take the basis rows E, the basis columns K and their labels",
						By(rowBasisParts[1], square, aDef, rankGap, joinedWords, integral),
					)
				})
			// The parameters: q = 2^t · o with o odd, a precision c above t with a · d below 2^c, a copy rate e below
			// the gap between r and a, and a power n past every threshold they impose. At n, X^n is approximated at
			// a window h; σ clears every admissible mixture of copies to integers of absolute value at most H; and
			// m ≤ exp(e n) copies of r^n terms leave fewer measurements than binary words.
			parametersStage := ctx.Lemma(Statement{
				Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B). ∀a r d q:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, Y)",
					"modular_rational(S, X, Y)",
					"r < a",
					"0 < q",
				},
				Conclusion: "∃t o c n:num. " +
					"    q = 2 ^ t * o ∧ " +
					"    ¬(2 ∣ o) ∧ " +
					"    t < c ∧ " +
					"    0 < n ∧ " +
					"    &(a ^ n) * (&(d ^ n) / &2 ^ (c * n)) < &1 ∧ " +
					"    (∃h:num. ∃e σ:real. ∃H:num. " +
					"        modular_approx(modular_base, " +
					"            S, " +
					"            X, " +
					"            Y, " +
					"            n, " +
					"            c, " +
					"            h, " +
					"            e, " +
					"            λL:(B → (num → num) → (num → num) → complex). ⊤) ∧ " +
					"        &0 < σ ∧ " +
					"        (∀m K:num. K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H + 1) ^ K < 2 ^ a ^ n) ∧ " +
					"        (∀m:num. " +
					"        ∀w:(num → complex). " +
					"        ∀L:(num → B → (num → num) → (num → num) → complex). " +
					"        ∀x:(B → num → num). " +
					"            &m ≤ exp(e * &n) ∧ " +
					"            (∀i:num. " +
					"                i < m ⇒ " +
					"                modular_window(modular_base, h * n, w(i)) ∧ " +
					"                modular_maps(modular_base, S, h * n, L(i))) ⇒ " +
					"            ∃z:int. " +
					"                complex_of_real(σ) * «mixture»(n, m, w, L, x) = &real_of_int(z) ∧ " +
					"                |real_of_int(z)| ≤ &H))",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					X, Y *Expr[SiteTensor[Complex, B]],
					a, r, d, q *Expr[Nat],
					onY, rational, rankGap, qPositive Fact,
				) {
					t, tDef := arg.LetAs[Nat]("t", "nat_multiplicity(2, q)")
					o, dyadic := arg.ObtainAs[Nat](
						"q is 2^t times an odd o, 2^t the largest power of two dividing it",
						"∃o:num. q = 2 ^ t * o ∧ ¬(2 ∣ o)",
						ByArith(
							Normalized,
							qPositive,
							tDef,
							At(nat_multiplicity.MultiplicityCofactor, arg.TermAs[Nat]("2"), q)),
						Named("o"),
					)
					c, precision := arg.ObtainAs[Nat](
						"choose a precision c above t with a · d below 2^c",
						"∃c:num. t < c ∧ a * d < 2 ^ c",
						By(At(highDigitMagnitudeLaw, a, d, t)),
						Named("c"),
					)
					precisionParts := arg.Conjuncts(
						precision,
						"the precision exceeds t",
						"a · d is below 2^c")
					e, rate := arg.ObtainAs[Real](
						"choose a copy rate e below the gap between r and a",
						"∃e:real. "+
							"    &0 < e ∧ "+
							"    (∀H:num. ∃N:num. ∀n m K:num. "+
							"        N ≤ n ∧ K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H ^ n + 1) ^ K < 2 ^ a ^ n)",
						By(rankGap, At(binaryCountDominatesLaw, a, r)),
						Named("e"),
					)
					rateParts := arg.Conjuncts(
						rate,
						"the rate is positive",
						"from some power on few copies leave fewer measurements than binary words")
					cPositive := arg.Have(
						"the precision is positive",
						"0 < c",
						ByArith(precisionParts[0]),
					)
					h, _, window := arg.Obtain2As[Nat, Nat](
						"the rational approximation at precision c and rate e has a window h from some power N₀ on",
						"∃h N:num. ∀n:num. "+
							"    N ≤ n ⇒ "+
							"    modular_approx(modular_base, "+
							"        S, "+
							"        X, "+
							"        Y, "+
							"        n, "+
							"        c, "+
							"        h, "+
							"        e, "+
							"        λL:(B → (num → num) → (num → num) → complex). ⊤)",
						By(rational, cPositive, rateParts[0], At(ModularRationalDef.Inst[B](), S, X, Y)),
						Named("h", "N₀"),
					)
					copyBase, copyConstant := arg.ObtainAs[Nat](
						"a natural number C dominates exp(e)",
						"∃C:num. exp(e) ≤ &C",
						By(At(real_archimedean.ExistsNumAbove, arg.TermAs[Real]("exp(e)"))),
						Named("C"),
					)
					finiteSites := arg.Have(
						"the sites are finitely many",
						"finite(S)",
						By(
							onY,
							At(
								site_tensor.SiteTensorOnDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								arg.Term("field_ring(modular_base)"),
								S,
								Y)),
					)
					finiteLabels := arg.Have(
						"the labels of Y are finitely many at every site",
						"∀s:B. finite(Y.labels(s))",
						By(
							onY,
							At(
								site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								arg.Term("field_ring(modular_base)"),
								S,
								Y)),
					)
					finiteWords := arg.Have(
						"so Y has finitely many indices",
						"finite(modular_indices(S, Y))",
						By(
							Normalized,
							finiteSites,
							finiteLabels,
							At(tensor_local_price.ModularIndicesDef.Inst[B](), S, Y),
							At(
								indexed_functions.IndexedFunctionsFinite.Inst(
									TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindI[B]()),
								S,
								arg.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
								arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("Y.labels"))),
					)
					values, valuesDef := arg.LetAs[Set[Complex]]("Yvals", "image(Y.coeff, modular_indices(S, Y))")
					finiteValues := arg.Have(
						"and finitely many coefficients",
						"finite(Yvals)",
						By(
							Normalized,
							valuesDef,
							finiteWords,
							At(
								finite_set.FiniteImage.Inst(TypeBinder.BindA[Fun2[B, Nat, Nat]](), TypeBinder.BindB[Complex]()),
								arg.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("Y.coeff"),
								arg.TermAs[Set[Fun2[B, Nat, Nat]]]("modular_indices(S, Y)"))),
					)
					scalarRing := arg.Have(
						"the modular base has a commutative scalar ring",
						"comm_ring_on(field_ring(modular_base))",
						By(ModularBaseField, field.RingOn),
					)
					rationalValues := arg.Have(
						"all of them modular scalars",
						"Yvals ⊆ modular_base.carrier",
						BySets(
							Normalized,
							valuesDef,
							scalarRing,
							onY,
							At(
								site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								arg.Term("field_ring(modular_base)"),
								S,
								Y),
							At(
								set_basic.InImage.Inst(TypeBinder.BindA[Fun2[B, Nat, Nat]](), TypeBinder.BindB[Complex]()),
								arg.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("Y.coeff"),
								arg.TermAs[Set[Fun2[B, Nat, Nat]]]("modular_indices(S, Y)"))),
					)
					_, denominator := arg.ObtainAs[Nat](
						"a common denominator b of the coefficients of Y",
						"∃b:num. 0 < b ∧ (∀x:complex. x ∈ Yvals ⇒ ∃z:int. &b * x = &real_of_int(z))",
						By(finiteValues, rationalValues, At(CommonDenominator, values)),
						Named("b"),
					)
					denominatorParts := arg.Conjuncts(
						denominator,
						"b is positive",
						"b clears every coefficient of Y")
					M, bound := arg.ObtainAs[Nat](
						"a bound M on the cleared coefficients",
						"∃M:num. 0 < M ∧ (∀x:complex. x ∈ Yvals ⇒ |&b * x| ≤ &M)",
						By(
							finiteValues,
							At(
								ctx.AtTypeVars(finiteUniformNaturalBoundLaw, TypeBinder.BindA[Complex]()),
								values,
								arg.TermAs[Fun[Complex, Real]]("λx:complex. |&b * x|"))),
						Named("M"),
					)
					boundParts := arg.Conjuncts(
						bound,
						"M is positive",
						"M bounds every cleared coefficient")
					sourceCleared := arg.Have(
						"b clears every coefficient of Y to an integer of absolute value at most M",
						Statement{
							Binders: "∀y:(B → num → num).",
							Hypotheses: []string{
								"y ∈ modular_indices(S, Y)",
							},
							Conclusion: "complex_of_real(&b) * Y.coeff(y) ∈ integer_image(complex_ring) ∧ " +
								"|complex_of_real(&b) * Y.coeff(y)| ≤ &M",
						},
						Derive(func(inner *Argument) {
							inner.FixAs[Fun2[B, Nat, Nat]]("y")
							index := inner.Assume()
							coefficient := inner.TermAs[Complex]("Y.coeff(y)")
							value := inner.Have(
								"its coefficient is among the coefficients of Y",
								"Y.coeff(y) ∈ Yvals",
								BySets(valuesDef, index),
							)
							inner.Show(
								"b clears it and M bounds it",
								By(
									value,
									denominatorParts[1].At(coefficient),
									boundParts[1].At(coefficient),
									At(ComplexIntegerImage, inner.TermAs[Complex]("complex_of_real(&b) * Y.coeff(y)"))),
							)
						}),
					)
					G, GDef := arg.LetAs[Nat]("G", "C * card(modular_indices(S, Y)) * M * (2 ^ (h + h)) ^ suc(card(S))")
					_, threshold := arg.ObtainAs[Nat](
						"from a power N₁ on, few copies leave fewer measurements of height G^n than binary words",
						"∃N:num. ∀n m K:num. "+
							"    N ≤ n ∧ K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * G ^ n + 1) ^ K < 2 ^ a ^ n",
						By(rateParts[1].At(G)),
						Named("N₁"),
					)
					n, nDef := arg.LetAs[Nat]("n", "suc(N₀ + N₁)")
					power := arg.Conjuncts(
						arg.Have(
							"the power n is positive and past both thresholds",
							"0 < n ∧ N₀ ≤ n ∧ N₁ ≤ n",
							ByArith(nDef),
						),
						"n is positive",
						"n is past N₀",
						"n is past N₁")
					approximationAtN := arg.Have(
						"so X^n is approximated at precision c, window h and rate e",
						"modular_approx(modular_base, "+
							"    S, "+
							"    X, "+
							"    Y, "+
							"    n, "+
							"    c, "+
							"    h, "+
							"    e, "+
							"    λL:(B → (num → num) → (num → num) → complex). ⊤)",
						By(window.At(n), power[1]),
					)
					counting := arg.Have(
						"and m ≤ exp(e n) copies of r^n terms leave fewer measurements of height G^n than binary words",
						"∀m K:num. K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * G ^ n + 1) ^ K < 2 ^ a ^ n",
						By(power[2], threshold.At(n)),
					)
					entryError := arg.Have(
						"the error d^n / 2^(c n) of one entry is a power",
						"&(d ^ n) / &2 ^ (c * n) = (&d / &2 ^ c) ^ n",
						ByArith(
							Normalized,
							At(real_pow.DivPow, arg.TermAs[Real]("&d"), arg.TermAs[Real]("&2 ^ c"), n),
							At(real_pow.PowPow, arg.TermAs[Real]("&2"), c, n)),
					)
					rowError := arg.Have(
						"so a^n of them add up to less than one",
						"&(a ^ n) * (&(d ^ n) / &2 ^ (c * n)) < &1",
						By(entryError, precisionParts[1], power[0], At(aggregateEntryToleranceLaw, a, d, c, n)),
					)
					_, windowDef := arg.LetAs[Complex]("ω", "complex_of_real(&2 ^ (h * n))")
					β, βDef := arg.LetAs[Complex]("β", "monoid_pow(complex_mul, &1, complex_of_real(&b), n)")
					σ, σDef := arg.LetAs[Real]("σ", "&2 ^ (h * n) * (&b ^ n * (&2 ^ (h * n)) ^ card(S))")
					scaleReal := arg.Have(
						"the scale ω β ω^card(S) is the real number σ",
						"ω * (β * monoid_pow(complex_mul, &1, ω, card(S))) = complex_of_real(σ)",
						By(σDef, βDef, windowDef, complex_field.OfRealPow, complex_field.OfRealMul),
					)
					σPositive := arg.Have(
						"σ is positive",
						"&0 < σ",
						ByArith(
							Normalized,
							σDef,
							denominatorParts[0],
							At(real_pow.PowPos, arg.TermAs[Real]("&2"), arg.TermAs[Nat]("h * n")),
							At(real_pow.PowPos, arg.TermAs[Real]("&b"), n),
							At(real_pow.PowPos, arg.TermAs[Real]("&2 ^ (h * n)"), arg.TermAs[Nat]("card(S)"))),
					)
					powerWords := arg.Conjuncts(
						arg.Have(
							"Y^n has at most card(modular_indices(S, Y))^n indices",
							"finite(modular_indices(S, modular_power(Y, n))) ∧ "+
								"card(modular_indices(S, modular_power(Y, n))) ≤ card(modular_indices(S, Y)) ^ n",
							By(onY, At(PowerIndexCount.Inst[B](), S, Y, n)),
						),
						"Y^n has finitely many indices",
						"at most card(modular_indices(S, Y))^n of them")
					powerCleared := arg.Have(
						"β clears the coefficients of Y^n to integers of absolute value at most M^n",
						Statement{
							Binders: "∀y:(B → num → num).",
							Hypotheses: []string{
								"y ∈ modular_indices(S, modular_power(Y, n))",
							},
							Conclusion: "β * modular_power(Y, n).coeff(y) ∈ integer_image(complex_ring) ∧ " +
								"|β * modular_power(Y, n).coeff(y)| ≤ &M ^ n",
						},
						Derive(func(inner *Argument) {
							y := inner.FixAs[Fun2[B, Nat, Nat]]("y")
							index := inner.Assume()
							nonnegative := inner.Have(
								"M is nonnegative",
								"&0 ≤ &M",
								ByArith(Normalized),
							)
							inner.Show(
								"the cleared coefficients of a power are products of cleared coefficients",
								By(
									index,
									nonnegative,
									onY,
									sourceCleared,
									βDef,
									At(
										ScaledPowerCoefficients.Inst[B](),
										S,
										Y,
										inner.TermAs[Complex]("complex_of_real(&b)"),
										inner.TermAs[Real]("&M"),
										n,
										y)),
							)
						}),
					)
					powerHeightNonnegative := arg.Have(
						"M^n is nonnegative",
						"&0 ≤ &M ^ n",
						ByArith(Normalized),
					)
					height := arg.Have(
						"σ clears every admissible mixture of copies to an integer of absolute value at most G^n",
						Statement{
							Binders: "∀m:num. " +
								"∀w:(num → complex). " +
								"∀L:(num → B → (num → num) → (num → num) → complex). " +
								"∀x:(B → num → num).",
							Hypotheses: []string{
								"&m ≤ exp(e * &n)",
								"∀i:num. " +
									"    i < m ⇒ " +
									"    modular_window(modular_base, h * n, w(i)) ∧ modular_maps(modular_base, S, h * n, L(i))",
							},
							Conclusion: "∃z:int. " +
								"    complex_of_real(σ) * «mixture»(n, m, w, L, x) = &real_of_int(z) ∧ |real_of_int(z)| ≤ &(G ^ n)",
						},
						Derive(func(inner *Argument) {
							m := inner.FixAs[Nat]("m")
							w := inner.FixAs[Fun[Nat, Complex]]("w")
							L := inner.FixAs[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]]("L")
							x := inner.FixAs[Fun2[B, Nat, Nat]]("x")
							given := inner.Conjuncts(
								inner.Assume(),
								"there are at most exp(e n) copies",
								"their weights and maps lie in the window")
							copies := inner.Have(
								"at most C^n copies",
								"&m ≤ &C ^ n",
								By(given[0], copyConstant, At(copiesBoundedByNaturalPowerLaw, e, copyBase, m, n)),
							)
							folded := inner.Have(
								"the window denominators clear the mixture to an integer bounded by the folded heights",
								"complex_of_real(σ) * «mixture»(n, m, w, L, x) ∈ integer_image(complex_ring) ∧ "+
									"|complex_of_real(σ) * «mixture»(n, m, w, L, x)| ≤ "+
									"&m * "+
									"(&2 ^ (h * n) * "+
									"    &2 ^ (h * n) * "+
									"    (&card(modular_indices(S, modular_power(Y, n))) * "+
									"        (&M ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ card(S))))",
								By(
									finiteSites,
									powerWords[0],
									powerHeightNonnegative,
									windowDef,
									scaleReal,
									given[1],
									powerCleared,
									At(
										ctx.AtTypeVars(integralApproximationEntriesLaw, TypeBinder.BindB[B]()),
										S,
										inner.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
										m,
										inner.TermAs[Nat]("h * n"),
										w,
										L,
										β,
										inner.TermAs[Real]("&M ^ n"),
										x)),
							)
							total := inner.Have(
								"which is at most G^n",
								"&m * "+
									"(&2 ^ (h * n) * "+
									"    &2 ^ (h * n) * "+
									"    (&card(modular_indices(S, modular_power(Y, n))) * "+
									"        (&M ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ card(S)))) ≤ "+
									"&(G ^ n)",
								By(
									copies,
									powerWords[1],
									GDef,
									At(
										approximationExponentialBoundLaw,
										copyBase,
										inner.TermAs[Nat]("card(modular_indices(S, Y))"),
										M,
										h,
										inner.TermAs[Nat]("card(S)"),
										n,
										m,
										inner.TermAs[Nat]("card(modular_indices(S, modular_power(Y, n)))"))),
							)
							bounded := inner.Have(
								"so σ times the mixture is an integer of ℂ of absolute value at most G^n",
								"complex_of_real(σ) * «mixture»(n, m, w, L, x) ∈ integer_image(complex_ring) ∧ "+
									"|complex_of_real(σ) * «mixture»(n, m, w, L, x)| ≤ &(G ^ n)",
								By(
									folded,
									total,
									At(
										real_construction.LessEqTrans,
										inner.TermAs[Real]("|complex_of_real(σ) * «mixture»(n, m, w, L, x)|"),
										inner.TermAs[Real](
											"&m * "+
												"(&2 ^ (h * n) * "+
												"    &2 ^ (h * n) * "+
												"    (&card(modular_indices(S, modular_power(Y, n))) * "+
												"        (&M ^ n * (&2 ^ (h * n) * &2 ^ (h * n)) ^ card(S))))"),
										inner.TermAs[Real]("&(G ^ n)"))),
							)
							inner.Show(
								"it is the image of an integer z",
								By(
									bounded,
									At(ComplexIntegerImage, inner.TermAs[Complex]("complex_of_real(σ) * «mixture»(n, m, w, L, x)")),
									complex_abs.AbsOfReal),
							)
						}),
					)
					approximationData := arg.Have(
						"at the power n: the approximation, the scale σ, the counting and the height G^n",
						"∃h:num. ∃e σ:real. ∃H:num. "+
							"    modular_approx(modular_base, "+
							"        S, "+
							"        X, "+
							"        Y, "+
							"        n, "+
							"        c, "+
							"        h, "+
							"        e, "+
							"        λL:(B → (num → num) → (num → num) → complex). ⊤) ∧ "+
							"    &0 < σ ∧ "+
							"    (∀m K:num. K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H + 1) ^ K < 2 ^ a ^ n) ∧ "+
							"    (∀m:num. "+
							"    ∀w:(num → complex). "+
							"    ∀L:(num → B → (num → num) → (num → num) → complex). "+
							"    ∀x:(B → num → num). "+
							"        &m ≤ exp(e * &n) ∧ "+
							"        (∀i:num. "+
							"            i < m ⇒ "+
							"            modular_window(modular_base, h * n, w(i)) ∧ "+
							"            modular_maps(modular_base, S, h * n, L(i))) ⇒ "+
							"        ∃z:int. "+
							"            complex_of_real(σ) * «mixture»(n, m, w, L, x) = &real_of_int(z) ∧ "+
							"            |real_of_int(z)| ≤ &H)",
						Derive(func(inner *Argument) {
							inner.Take(h)
							inner.Take(e)
							inner.Take(σ)
							inner.Take(inner.TermAs[Nat]("G ^ n"))
							inner.Show(
								"take the window h, the rate e, the scale σ and the height G^n",
								By(approximationAtN, σPositive, counting, height),
							)
						}),
					)
					arg.Take(t)
					arg.Take(o)
					arg.Take(c)
					arg.Take(n)
					arg.Show(
						"the parameters t, o, c and n",
						By(dyadic, precisionParts[0], power[0], rowError, approximationData),
					)
				})
			// The approximation at the power n: a mixture P of m ≤ exp(e n) local terms of Y^n approximates X^n
			// within the two errors at precision c n; σ clears it to integers p of absolute value at most H, and it
			// factors across the cut through the m · r^n pairs of a copy and a term of Y^n.
			approximationStage := ctx.Lemma(Statement{
				Binders: "∀S:set(B). " +
					"∀X Y:site_tensor(complex, B). " +
					"∀U:set(B). " +
					"∀a r n c h:num. " +
					"∀e σ:real. " +
					"∀H:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, X)",
					"site_tensor_on(field_ring(modular_base), S, Y)",
					"U ⊆ S",
					"modular_cut(S, U, Y, r)",
					"modular_approx(modular_base, " +
						"    S, " +
						"    X, " +
						"    Y, " +
						"    n, " +
						"    c, " +
						"    h, " +
						"    e, " +
						"    λL:(B → (num → num) → (num → num) → complex). ⊤)",
					"∀m K:num. K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H + 1) ^ K < 2 ^ a ^ n",
					"∀m:num. " +
						"∀w:(num → complex). " +
						"∀L:(num → B → (num → num) → (num → num) → complex). " +
						"∀x:(B → num → num). " +
						"    &m ≤ exp(e * &n) ∧ " +
						"    (∀i:num. " +
						"        i < m ⇒ " +
						"        modular_window(modular_base, h * n, w(i)) ∧ " +
						"        modular_maps(modular_base, S, h * n, L(i))) ⇒ " +
						"    ∃z:int. " +
						"        complex_of_real(σ) * " +
						"        module_sum(complex_add, " +
						"            &0, " +
						"            {i:num | i < m}, " +
						"            λi:num. w(i) * modular_term(S, modular_power(Y, n), L(i), x)) = " +
						"        &real_of_int(z) ∧ " +
						"        |real_of_int(z)| ≤ &H",
				},
				Conclusion: "∃P:((B → num → num) → complex). " +
					"∃p:((B → num → num) → int). " +
					"∃K:set(prod(num, num)). " +
					"∃F G:(prod(num, num) → (B → num → num) → complex). " +
					"    (∀y:(B → num → num). " +
					"        complex_of_real(σ) * P(y) = &real_of_int(p(y)) ∧ |real_of_int(p(y))| ≤ &H) ∧ " +
					"    (∀y:(B → num → num). " +
					"        y ∈ modular_indices(S, modular_power(X, n)) ⇒ " +
					"        ∃k:int. " +
					"            |modular_power(X, n).coeff(y) - " +
					"                P(y) - " +
					"                complex_of_real(&(2 ^ (c * n))) * &real_of_int(k)| ≤ " +
					"            &1 / &2 ^ (c * n)) ∧ " +
					"    finite(K) ∧ " +
					"    (∀k:num. k ≤ card(K) ⇒ (2 * a ^ n * H + 1) ^ k < 2 ^ a ^ n) ∧ " +
					"    (∀y:(B → num → num). " +
					"        P(y) = " +
					"        module_sum(complex_add, " +
					"            &0, " +
					"            K, " +
					"            λz:prod(num, num). " +
					"                F(z, normalize_on(U, λk:num. 0, y)) * G(z, normalize_on(S ∖ U, λk:num. 0, y))))",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					X, Y *Expr[SiteTensor[Complex, B]],
					U *Expr[Set[B]],
					a, r, n, c, h *Expr[Nat],
					e, σ *Expr[Real],
					H *Expr[Nat],
					onX, onY, UInS, cutY, approximated, counting, height Fact,
				) {
					m, w, L, approximation := arg.Unpack3As[
						Nat, Fun[Nat, Complex], Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]](
						arg.Simplified(approximated, Fwd(ModularApproxDef)), "m", "w", "L")
					approximationParts := arg.Conjuncts(
						approximation,
						"there are at most exp(e n) copies",
						"the weights lie in the window",
						"the local maps lie in the window",
						"the maps meet the trivial side condition",
						"the power of X is within the error of the mixture")
					mixture, mixtureDef := arg.LetAs[Fun[Fun2[B, Nat, Nat], Complex]](
						"P",
						"λx:(B → num → num). "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        {i:num | i < m}, "+
							"        λi:num. w(i) * modular_term(S, modular_power(Y, n), L(i), x))")
					windows := arg.Have(
						"each copy has its weight and its maps in the window",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < m",
							},
							Conclusion: "modular_window(modular_base, h * n, w(i)) ∧ " +
								"modular_maps(modular_base, S, h * n, L(i))",
						},
						By(approximationParts[1], approximationParts[2]),
					)
					cleared := arg.Have(
						"σ clears each value of P to an integer of absolute value at most H",
						"∀y:(B → num → num). ∃z:int. complex_of_real(σ) * P(y) = &real_of_int(z) ∧ |real_of_int(z)| ≤ &H",
						arg.ForEach(func(y *Expr[Fun2[B, Nat, Nat]]) Action {
							return By(mixtureDef, approximationParts[0], windows, height.At(m, w, L, y))
						}),
					)
					p, digits := arg.ObtainAs[Fun[Fun2[B, Nat, Nat], Int]](
						"choose the integers p(y)",
						"∃p:((B → num → num) → int). ∀y:(B → num → num). "+
							"    complex_of_real(σ) * P(y) = &real_of_int(p(y)) ∧ |real_of_int(p(y))| ≤ &H",
						By(cleared),
						Named("p"),
					)
					scalarRing := arg.Have(
						"the modular base has a commutative scalar ring",
						"comm_ring_on(field_ring(modular_base))",
						By(ModularBaseField, field.RingOn),
					)
					poweredSourceOn := arg.Have(
						"the power of Y is a tensor over the modular base",
						"site_tensor_on(field_ring(modular_base), S, modular_power(Y, n))",
						By(onY, At(ModularPowerOn, S, Y, n)),
					)
					poweredTargetOn := arg.Have(
						"and so is the power of X",
						"site_tensor_on(field_ring(modular_base), S, modular_power(X, n))",
						By(onX, At(ModularPowerOn, S, X, n)),
					)
					copies := arg.Have(
						"the copies are finitely many",
						"finite({i:num | i < m})",
						By(At(num_segment.FiniteBelowStrict, m)),
					)
					rational := arg.Have(
						"the values of P are modular scalars",
						"∀x:(B → num → num). P(x) ∈ modular_base.carrier",
						By(
							mixtureDef,
							poweredSourceOn,
							copies,
							windows,
							At(
								ctx.AtTypeVars(rationalApproximationLaw, TypeBinder.BindB[B]()),
								S,
								arg.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
								arg.TermAs[Set[Nat]]("{i:num | i < m}"),
								w,
								L,
								arg.TermAs[Nat]("h * n"))),
					)
					differenceRational := arg.Have(
						"so are the differences between X^n and P",
						"∀x:(B → num → num). modular_power(X, n).coeff(x) - P(x) ∈ modular_base.carrier",
						By(
							rational,
							poweredTargetOn,
							scalarRing,
							At(
								site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								arg.Term("field_ring(modular_base)"),
								S,
								arg.TermAs[SiteTensor[Complex, B]]("modular_power(X, n)")),
							At(field.FieldRingDef.Inst[Complex](), arg.TermAs[FieldOps[Complex]]("modular_base")),
							At(comm_ring.SubIn.Inst[Complex](), arg.Term("field_ring(modular_base)")),
							ModularBaseDef,
							field.RestrictFieldDef,
							complex_field.ComplexFieldOpsDef),
					)
					twoErrors := arg.Have(
						"the two errors: X^n is P plus 2^(c n) times an integer plus a residual of at most 1 / 2^(c n)",
						Statement{
							Binders: "∀y:(B → num → num).",
							Hypotheses: []string{
								"y ∈ modular_indices(S, modular_power(X, n))",
							},
							Conclusion: "∃k:int. " +
								"    |modular_power(X, n).coeff(y) - P(y) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(k)| ≤ " +
								"    &1 / &2 ^ (c * n)",
						},
						Derive(func(b *Argument) {
							y := b.FixAs[Fun2[B, Nat, Nat]]("y")
							index := b.Assume()
							b.Show(
								"a modular scalar within the error test has a dyadic digit",
								By(
									index,
									mixtureDef,
									differenceRational.At(y),
									approximationParts[4].At(y),
									At(
										ErrorDigit,
										b.TermAs[Nat]("c * n"),
										b.TermAs[Complex]("modular_power(X, n).coeff(y) - P(y)")),
									At(real_pow.OfNumPow, b.TermAs[Nat]("2"), b.TermAs[Nat]("c * n"))),
							)
						}),
					)
					poweredSourceCut := arg.Have(
						"the power of Y splits across the cut into r^n terms",
						"modular_cut(S, U, modular_power(Y, n), r ^ n)",
						By(onY, cutY, At(PowerCutRank.Inst[B](), S, U, Y, r, n)),
					)
					pairs, pairsDef := arg.LetAs[Set[Prod[Nat, Nat]]](
						"Pairs", "set_cross({i:num | i < m}, {j:num | j < r ^ n})")
					pairCount := arg.Conjuncts(
						arg.Have(
							"there are m · r^n pairs of a copy and a term",
							"finite(Pairs) ∧ card(Pairs) = m * r ^ n",
							By(
								Normalized,
								pairsDef,
								At(num_segment.HasSizeBelowStrict, m),
								At(num_segment.HasSizeBelowStrict, arg.TermAs[Nat]("r ^ n")),
								At(
									cardinality.HasSizeProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
									arg.TermAs[Set[Nat]]("{i:num | i < m}"),
									arg.TermAs[Set[Nat]]("{j:num | j < r ^ n}")),
								cardinality.HasSizeDef),
						),
						"the pairs are finitely many",
						"m · r^n of them")
					fewer := arg.Have(
						"so few that their measurements take fewer values than there are binary words",
						"∀k:num. k ≤ card(Pairs) ⇒ (2 * a ^ n * H + 1) ^ k < 2 ^ a ^ n",
						By(pairCount[1], approximationParts[0], counting),
					)
					F, G, factored := arg.Obtain2As[
						Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex], Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex]](
						"each term of the mixture splits across the cut, so P splits over the pairs",
						"∃F G:(prod(num, num) → (B → num → num) → complex). ∀y:(B → num → num). "+
							"    P(y) = "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        Pairs, "+
							"        λz:prod(num, num). "+
							"            F(z, normalize_on(U, λk:num. 0, y)) * G(z, normalize_on(S ∖ U, λk:num. 0, y)))",
						By(
							poweredSourceOn,
							UInS,
							poweredSourceCut,
							mixtureDef,
							pairsDef,
							At(
								MixtureCutFactors.Inst[B](),
								S,
								U,
								arg.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
								m,
								arg.TermAs[Nat]("r ^ n"),
								w,
								L)),
						Named("F", "G"),
					)
					arg.Take(mixture)
					arg.Take(p)
					arg.Take(pairs)
					arg.Take(F)
					arg.Take(G)
					arg.Show(
						"P, its integers, its two errors and its splitting across the cut",
						By(digits, twoErrors, pairCount[0], fewer, factored),
					)
				})
			// Numbering the words: pairs of words of length n over the selected rows E and columns K, numbered
			// below N = card(E)^n, index entries x(i, l) of the power X^n whose halves across the cut depend on one
			// word each; there the powered minor, cleared by d^n, and its powered inverse multiply to q^n.
			numberingStage := ctx.Lemma(Statement{
				Binders: "∀S U:set(B). " +
					"∀X:site_tensor(complex, B). " +
					"∀E:set(A). " +
					"∀K:set(D). " +
					"∀left:(A → B → num → num). " +
					"∀right:(D → B → num → num). " +
					"∀d q n:num. " +
					"∀B₀:(A → D → int). " +
					"∀B₁:(D → A → int).",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, X)",
					"finite(E)",
					"finite(K)",
					"card(K) = card(E)",
					"∀u:A. ∀v:D. u ∈ E ∧ v ∈ K ⇒ (λs:B. COND(s ∈ U, left(u, s), right(v, s))) ∈ modular_indices(S, X)",
					"∀u:A. ∀v:D. " +
						"    u ∈ E ∧ v ∈ K ⇒ " +
						"    &d * X.coeff(λs:B. COND(s ∈ U, left(u, s), right(v, s))) = &real_of_int(B₀(u, v))",
					"∀u w:A. " +
						"    u ∈ E ∧ w ∈ E ⇒ " +
						"    module_sum(complex_add, " +
						"        &0, " +
						"        K, " +
						"        λv:D. complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = " +
						"    COND(u = w, complex_of_real(&q), &0)",
				},
				Conclusion: "∃x:(num → num → B → num → num). " +
					"∃L R:(num → B → num → num). " +
					"∃F C:(num → num → complex). " +
					"    (∀i l:num. " +
					"        i < card(E) ^ n ∧ l < card(E) ^ n ⇒ " +
					"        x(i, l) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
					"        F(i, l) = &(d ^ n) * modular_power(X, n).coeff(x(i, l)) ∧ " +
					"        F(i, l) ∈ integer_image(complex_ring) ∧ " +
					"        C(l, i) ∈ integer_image(complex_ring) ∧ " +
					"        normalize_on(U, λk:num. 0, x(i, l)) = L(l) ∧ " +
					"        normalize_on(S ∖ U, λk:num. 0, x(i, l)) = R(i)) ∧ " +
					"    (∀k l:num. " +
					"        k < card(E) ^ n ∧ l < card(E) ^ n ⇒ " +
					"        module_sum(complex_add, &0, {i:num | i < card(E) ^ n}, λi:num. C(k, i) * F(i, l)) = " +
					"        COND(l = k, complex_of_real(&(q ^ n)), &0))",
			},
				func(
					arg *Argument,
					S, U *Expr[Set[B]],
					X *Expr[SiteTensor[Complex, B]],
					E *Expr[Set[A]],
					K *Expr[Set[D]],
					left *Arrow[A, Fun2[B, Nat, Nat]],
					right *Arrow[D, Fun2[B, Nat, Nat]],
					d, q, n *Expr[Nat],
					B0 *Arrow2[A, D, Int],
					B1 *Arrow2[D, A, Int],
					onX, finiteE, finiteK, square, joined, cleared, inverse Fact,
				) {
					positions, positionsDef := arg.LetAs[Set[Nat]]("Tn", "{i:num | i < n}")
					rowLetter := arg.TermAs[A]("εu:A. ⊤")
					columnLetter := arg.TermAs[D]("εv:D. ⊤")
					rowWords, rowWordsDef := arg.LetAs[Set[Fun[Nat, A]]](
						"rowWords", "indexed_functions(Tn, λi:num. εu:A. ⊤, λi:num. E)")
					_, columnWordsDef := arg.LetAs[Set[Fun[Nat, D]]](
						"columnWords", "indexed_functions(Tn, λi:num. εv:D. ⊤, λi:num. K)")
					N, NDef := arg.LetAs[Nat]("N", "card(E) ^ n")
					positionCount := arg.Conjuncts(
						arg.Have(
							"there are n positions",
							"finite(Tn) ∧ card(Tn) = n",
							By(
								positionsDef,
								At(num_segment.HasSizeBelowStrict, n),
								At(cardinality.HasSizeDef.Inst[Nat](), arg.TermAs[Set[Nat]]("{i:num | i < n}"), n)),
						),
						"the positions are finitely many",
						"n of them")
					rowWordCount := arg.Conjuncts(
						arg.Have(
							"there are N row words",
							"finite(rowWords) ∧ card(rowWords) = N",
							By(
								Normalized,
								rowWordsDef,
								positionCount[0],
								positionCount[1],
								NDef,
								finiteE,
								indexed_functions.WordCount.At(positions, E, rowLetter)),
						),
						"the row words are finitely many",
						"N of them")
					columnWordCount := arg.Conjuncts(
						arg.Have(
							"and as many column words",
							"finite(columnWords) ∧ card(columnWords) = N",
							By(
								Normalized,
								columnWordsDef,
								positionCount[0],
								positionCount[1],
								NDef,
								finiteK,
								square,
								indexed_functions.WordCount.At(positions, K, columnLetter)),
						),
						"the column words are finitely many",
						"N of them")
					_, rowListing := arg.ObtainAs[Fun2[Nat, Nat, A]](
						"number the row words w₀(l) for l < N, one-to-one",
						"∃w₀:(num → num → A). "+
							"    (∀i:num. i < N ⇒ w₀(i) ∈ rowWords) ∧ "+
							"    (∀w:(num → A). w ∈ rowWords ⇒ ∃i:num. i < N ∧ w₀(i) = w) ∧ "+
							"    injective_on({i:num | i < N}, w₀)",
						By(Normalized, rowWordCount[0], rowWordCount[1], num_segment.FiniteEnumeration.At(rowWords)),
						Named("w₀"),
					)
					columnNumbers, columnNumbering := arg.ObtainAs[Fun2[Nat, Nat, D]](
						"and the column words w₁(i) for i < N",
						"∃w₁:(num → num → D). "+
							"    (∀i:num. i < N ⇒ w₁(i) ∈ columnWords) ∧ "+
							"    (∀v:(num → D). v ∈ columnWords ⇒ ∃i:num. i < N ∧ w₁(i) = v) ∧ "+
							"    injective_on({i:num | i < N}, w₁)",
						By(
							Normalized,
							columnWordCount[0],
							columnWordCount[1],
							num_segment.FiniteEnumeration.At(arg.TermAs[Set[Fun[Nat, D]]]("columnWords"))),
						Named("w₁"),
					)
					columnListing := arg.Have(
						"so w₁ lists the column words",
						"injective_on({i:num | i < N}, w₁) ∧ image(w₁, {i:num | i < N}) = columnWords",
						BySets(columnNumbering),
					)
					_, _, _, encoding := arg.Obtain3(
						"a pair of words encodes an index g of the power, its halves across the cut L and R one word each",
						"∃g:((num → A) → (num → D) → B → num → num). "+
							"∃L:((num → A) → B → num → num). "+
							"∃R:((num → D) → B → num → num). "+
							"∀x:(num → A). "+
							"∀y:(num → D). "+
							"    x ∈ rowWords ∧ y ∈ columnWords ⇒ "+
							"    g(x, y) ∈ modular_indices(S, modular_power(X, n)) ∧ "+
							"    modular_power(X, n).coeff(g(x, y)) = "+
							"    module_sum(complex_mul, "+
							"        &1, "+
							"        Tn, "+
							"        λi:num. X.coeff(λs:B. COND(s ∈ U, left(x(i), s), right(y(i), s)))) ∧ "+
							"    normalize_on(U, λk:num. 0, g(x, y)) = L(x) ∧ "+
							"    normalize_on(S ∖ U, λk:num. 0, g(x, y)) = R(y)",
						By(
							onX,
							joined,
							positionsDef,
							rowWordsDef,
							columnWordsDef,
							At(
								ctx.AtTypeVars(
									pairedCutWordEncodingLaw,
									TypeBinder.BindA[A](),
									TypeBinder.BindB[B](),
									TypeBinder.BindD[D]()),
								S,
								U,
								X,
								E,
								K,
								rowLetter,
								columnLetter,
								left,
								right,
								n)),
					)
					seg, segDef := arg.LetAs[Set[Nat]]("Seg", "{i:num | i < N}")
					finiteSeg := arg.Have(
						"the numbers below N are finitely many",
						"finite(Seg)",
						By(segDef, At(num_segment.FiniteBelowStrict, N)),
					)
					_, minorDef := arg.LetAs[Fun2[Nat, Nat, Complex]](
						"Ac",
						"λi:num. λl:num. "+
							"    module_sum(complex_mul, &1, Tn, λk:num. complex_of_real(real_of_int(B₀(w₀(l, k), w₁(i, k)))))")
					_, inverseDef := arg.LetAs[Fun2[Nat, Nat, Complex]](
						"Cc",
						"λl:num. λi:num. "+
							"    module_sum(complex_mul, &1, Tn, λk:num. complex_of_real(real_of_int(B₁(w₁(i, k), w₀(l, k)))))")
					integersInImage := arg.Have(
						"every integer lies in the integer image of ℂ",
						"∀k:int. complex_of_real(real_of_int(k)) ∈ integer_image(complex_ring)",
						By(ComplexIntegerImage),
					)
					integral := arg.Have(
						"the powered minor and its powered inverse are products of integers",
						"∀i l:num. Ac(i, l) ∈ integer_image(complex_ring) ∧ Cc(l, i) ∈ integer_image(complex_ring)",
						By(minorDef, inverseDef, positionCount[0], integersInImage, IntegerImageFolds),
					)
					numbered := arg.Have(
						"the numbers below N number row words and column words",
						"∀i:num. i ∈ Seg ⇒ w₀(i) ∈ rowWords ∧ w₁(i) ∈ columnWords",
						BySets(Normalized, segDef, rowListing, columnListing),
					)
					poweredInverse := arg.Have(
						"on words the inverse pairing of B₁ and B₀ is the power q^n on the diagonal",
						Statement{
							Binders: "∀x y:(num → A).",
							Hypotheses: []string{
								"x ∈ rowWords",
								"y ∈ rowWords",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    columnWords, " +
								"    λv:(num → D). " +
								"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₁(v(i), x(i)))) * " +
								"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₀(y(i), v(i))))) = " +
								"COND(x = y, complex_of_real(&(q ^ n)), &0)",
						},
						By(
							Normalized,
							rowWordsDef,
							columnWordsDef,
							positionCount[0],
							finiteK,
							positionCount[1],
							inverse,
							At(
								PoweredInverse.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D](), TypeBinder.BindI[Nat]()),
								positions,
								E,
								K,
								arg.TermAs[Fun[Nat, A]]("λi:num. εu:A. ⊤"),
								arg.TermAs[Fun[Nat, D]]("λi:num. εv:D. ⊤"),
								arg.TermAs[Fun2[A, D, Complex]]("λu:A. λv:D. complex_of_real(real_of_int(B₁(v, u)))"),
								arg.TermAs[Fun2[D, A, Complex]]("λv:D. λw:A. complex_of_real(real_of_int(B₀(w, v)))"),
								arg.TermAs[Complex]("complex_of_real(&q)")),
							At(ComplexNaturalPower, q, n)),
					)
					rowNumbersInjective := arg.Have(
						"distinct numbers number distinct row words",
						"∀k l:num. k ∈ Seg ∧ l ∈ Seg ⇒ (w₀(k) = w₀(l) ⇔ k = l)",
						By(
							Normalized,
							rowListing,
							functions.InjectiveOnDef.At(seg, arg.TermAs[Fun[Nat, Fun[Nat, A]]]("w₀"))),
					)
					poweredScaledInverse := arg.Have(
						"so the powered inverse times the powered minor is q^n times the identity",
						Statement{
							Binders: "∀k l:num.",
							Hypotheses: []string{
								"k ∈ Seg",
								"l ∈ Seg",
							},
							Conclusion: "module_sum(complex_add, &0, Seg, λi:num. Cc(k, i) * Ac(i, l)) = " +
								"COND(l = k, complex_of_real(&(q ^ n)), &0)",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							l := b.FixAs[Nat]("l")
							inSeg := b.Assume()
							words := b.Have(
								"k and l number row words",
								"w₀(k) ∈ rowWords ∧ w₀(l) ∈ rowWords",
								By(inSeg, numbered.At(k), numbered.At(l)),
							)
							pairing := b.Have(
								"the powered pairing of the k-th and l-th row words",
								"module_sum(complex_add, "+
									"    &0, "+
									"    columnWords, "+
									"    λv:(num → D). "+
									"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₁(v(i), w₀(k, i)))) * "+
									"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₀(w₀(l, i), v(i))))) = "+
									"COND(w₀(k) = w₀(l), complex_of_real(&(q ^ n)), &0)",
								By(words, poweredInverse.At(b.TermAs[Fun[Nat, A]]("w₀(k)"), b.TermAs[Fun[Nat, A]]("w₀(l)"))),
							)
							reindexed := b.Have(
								"numbering the column words reindexes the sum",
								"module_sum(complex_add, "+
									"    &0, "+
									"    columnWords, "+
									"    λv:(num → D). "+
									"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₁(v(i), w₀(k, i)))) * "+
									"        module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₀(w₀(l, i), v(i))))) = "+
									"module_sum(complex_add, &0, Seg, λi:num. Cc(k, i) * Ac(i, l))",
								BySets(
									Normalized,
									finiteSeg,
									columnListing,
									minorDef,
									inverseDef,
									At(
										finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
										seg,
										columnNumbers,
										b.TermAs[Fun[Fun[Nat, D], Complex]](
											"λv:(num → D). "+
												"    module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₁(v(i), w₀(k, i)))) * "+
												"    module_sum(complex_mul, &1, Tn, λi:num. &real_of_int(B₀(w₀(l, i), v(i))))")),
									complex_field.ComplexRingDef),
							)
							b.Show(
								"the row words agree exactly when their numbers do",
								By(inSeg, rowNumbersInjective.At(k, l), pairing, reindexed),
							)
						}),
					)
					rowLetters := arg.Have(
						"each letter of a numbered row word is a selected row",
						"∀i k:num. i ∈ Seg ∧ k ∈ Tn ⇒ w₀(i, k) ∈ E",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							k := b.FixAs[Nat]("k")
							inRange := b.Assume()
							b.Show(
								"read the letter off the word",
								By(
									Normalized,
									inRange,
									rowWordsDef,
									numbered.At(i),
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindI[Nat]()),
										positions,
										b.TermAs[Fun[Nat, A]]("λi:num. εu:A. ⊤"),
										b.TermAs[Fun2[Nat, A, Bool]]("λi:num. E"),
										k,
										b.TermAs[Fun[Nat, A]]("w₀(i)"))),
							)
						}),
					)
					columnLetters := arg.Have(
						"each letter of a numbered column word is a selected column",
						"∀i k:num. i ∈ Seg ∧ k ∈ Tn ⇒ w₁(i, k) ∈ K",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							k := b.FixAs[Nat]("k")
							inRange := b.Assume()
							b.Show(
								"read the letter off the word",
								By(
									Normalized,
									inRange,
									columnWordsDef,
									numbered.At(i),
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(
											TypeBinder.BindA[D](), TypeBinder.BindI[Nat]()),
										positions,
										b.TermAs[Fun[Nat, D]]("λi:num. εv:D. ⊤"),
										b.TermAs[Fun2[Nat, D, Bool]]("λi:num. K"),
										k,
										b.TermAs[Fun[Nat, D]]("w₁(i)"))),
							)
						}),
					)
					poweredEntries := arg.Have(
						"the numbered words encode an index of X^n whose coefficient is the product over the positions",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i ∈ Seg",
								"l ∈ Seg",
							},
							Conclusion: "g(w₀(l), w₁(i)) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
								"modular_power(X, n).coeff(g(w₀(l), w₁(i))) = " +
								"module_sum(complex_mul, " +
								"    &1, " +
								"    Tn, " +
								"    λk:num. X.coeff(λs:B. COND(s ∈ U, left(w₀(l, k), s), right(w₁(i, k), s))))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							inSeg := b.Assume()
							b.Show(
								"read the encoding at the l-th row word and the i-th column word",
								By(
									inSeg,
									positionsDef,
									numbered.At(i),
									numbered.At(l),
									encoding.At(
										b.TermAs[Fun[Nat, A]]("w₀(l)"),
										b.TermAs[Fun[Nat, D]]("w₁(i)"))),
							)
						}),
					)
					poweredMinor := arg.Have(
						"the powered minor is d^n times the coefficient of X^n at the encoded index",
						"∀i l:num. i ∈ Seg ∧ l ∈ Seg ⇒ Ac(i, l) = &(d ^ n) * modular_power(X, n).coeff(g(w₀(l), w₁(i)))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							inSeg := b.Assume()
							factors := b.Have(
								"each factor of the powered minor is d times a coefficient of X",
								Statement{
									Binders: "∀k:num.",
									Hypotheses: []string{
										"k ∈ Tn",
									},
									Conclusion: "complex_of_real(real_of_int(B₀(w₀(l, k), w₁(i, k)))) = " +
										"complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(w₀(l, k), s), right(w₁(i, k), s)))",
								},
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									inTn := c.Assume()
									c.Show(
										"the k-th letters are a selected row and a selected column",
										By(
											inTn,
											inSeg,
											rowLetters.At(l, k),
											columnLetters.At(i, k),
											cleared.At(
												c.TermAs[A]("w₀(l, k)"),
												c.TermAs[D]("w₁(i, k)"))),
									)
								}),
							)
							product := b.Have(
								"so the powered minor is the product of the cleared coefficients",
								"Ac(i, l) = "+
									"module_sum(complex_mul, "+
									"    &1, "+
									"    Tn, "+
									"    λk:num. "+
									"        complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(w₀(l, k), s), right(w₁(i, k), s))))",
								By(
									minorDef,
									factors,
									At(
										finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
										b.TermAs[Op[Complex]]("complex_mul"),
										b.TermAs[Complex]("complex_of_real(&1)"),
										positions,
										b.TermAs[Fun[Nat, Complex]]("λk:num. complex_of_real(real_of_int(B₀(w₀(l, k), w₁(i, k))))"),
										b.TermAs[Fun[Nat, Complex]](
											"λk:num. "+
												"    complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(w₀(l, k), s), right(w₁(i, k), s)))"))),
							)
							b.Show(
								"d comes out of the product as d^n",
								By(
									positionCount[0],
									positionCount[1],
									product,
									inSeg,
									poweredEntries.At(i, l),
									At(
										ConstantFactorProduct,
										b.TermAs[Complex]("complex_of_real(&d)"),
										b.TermAs[Fun[Nat, Complex]](
											"λk:num. X.coeff(λs:B. COND(s ∈ U, left(w₀(l, k), s), right(w₁(i, k), s)))"),
										positions),
									At(ComplexNaturalPower, d, n)),
							)
						}),
					)
					entries := arg.Have(
						"so at each pair of numbers the encoded index, the cleared minor and its integral inverse",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i < N",
								"l < N",
							},
							Conclusion: "g(w₀(l), w₁(i)) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
								"Ac(i, l) = &(d ^ n) * modular_power(X, n).coeff(g(w₀(l), w₁(i))) ∧ " +
								"Ac(i, l) ∈ integer_image(complex_ring) ∧ " +
								"Cc(l, i) ∈ integer_image(complex_ring) ∧ " +
								"normalize_on(U, λk:num. 0, g(w₀(l), w₁(i))) = L(w₀(l)) ∧ " +
								"normalize_on(S ∖ U, λk:num. 0, g(w₀(l), w₁(i))) = R(w₁(i))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							below := b.Assume()
							inSeg := b.Have(
								"i and l are numbers below N",
								"i ∈ Seg ∧ l ∈ Seg",
								BySets(Normalized, segDef, below),
							)
							b.Show(
								"read the encoding, the powered minor and the integrality there",
								By(
									inSeg,
									poweredEntries.At(i, l),
									poweredMinor.At(i, l),
									integral.At(i, l),
									numbered.At(i),
									numbered.At(l),
									encoding.At(
										b.TermAs[Fun[Nat, A]]("w₀(l)"),
										b.TermAs[Fun[Nat, D]]("w₁(i)"))),
							)
						}),
					)
					inverseBelow := arg.Have(
						"and the powered inverse identity below N",
						Statement{
							Binders: "∀k l:num.",
							Hypotheses: []string{
								"k < N",
								"l < N",
							},
							Conclusion: "module_sum(complex_add, &0, Seg, λi:num. Cc(k, i) * Ac(i, l)) = " +
								"COND(l = k, complex_of_real(&(q ^ n)), &0)",
						},
						BySets(Normalized, segDef, poweredScaledInverse),
					)
					arg.Take(arg.TermAs[Fun2[Nat, Nat, Fun2[B, Nat, Nat]]]("λi:num. λl:num. g(w₀(l), w₁(i))"))
					arg.Take(arg.TermAs[Fun[Nat, Fun2[B, Nat, Nat]]]("λl:num. L(w₀(l))"))
					arg.Take(arg.TermAs[Fun[Nat, Fun2[B, Nat, Nat]]]("λi:num. R(w₁(i))"))
					arg.Take(arg.TermAs[Fun2[Nat, Nat, Complex]]("Ac"))
					arg.Take(arg.TermAs[Fun2[Nat, Nat, Complex]]("Cc"))
					arg.Show(
						"the numbered entries and the inverse identity",
						By(entries, inverseBelow),
					)
				})
			// The collision: rows i < N of integers p(x(i, l)) of absolute value at most H, factoring across the cut
			// through a finite K — the left half of x(i, l) depending on l alone and the right half on i alone —
			// measure fewer values than there are binary words once (2 N H + 1)^card(K) < 2^N, so two words collide
			// and their difference v, of coordinates −1, 0 and 1, annihilates every row.
			collisionStage := ctx.Lemma(Statement{
				Binders: "∀S U:set(B). " +
					"∀N H:num. " +
					"∀σ:real. " +
					"∀x:(num → num → B → num → num). " +
					"∀L R:(num → B → num → num). " +
					"∀Y:((B → num → num) → complex). " +
					"∀p:((B → num → num) → int). " +
					"∀K:set(D). " +
					"∀F G:(D → (B → num → num) → complex).",
				Hypotheses: []string{
					"finite(K)",
					"∀k:num. k ≤ card(K) ⇒ (2 * N * H + 1) ^ k < 2 ^ N",
					"∀y:(B → num → num). complex_of_real(σ) * Y(y) = &real_of_int(p(y)) ∧ |real_of_int(p(y))| ≤ &H",
					"∀y:(B → num → num). " +
						"    Y(y) = " +
						"    module_sum(complex_add, " +
						"        &0, " +
						"        K, " +
						"        λz:D. F(z, normalize_on(U, λk:num. 0, y)) * G(z, normalize_on(S ∖ U, λk:num. 0, y)))",
					"∀i l:num. " +
						"    i < N ∧ l < N ⇒ " +
						"    normalize_on(U, λk:num. 0, x(i, l)) = L(l) ∧ normalize_on(S ∖ U, λk:num. 0, x(i, l)) = R(i)",
				},
				Conclusion: "∃v:(num → int). " +
					"    (∀l:num. l < N ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1) ∧ " +
					"    (∃l:num. l < N ∧ v(l) ≠ 0) ∧ " +
					"    (∀i:num. i < N ⇒ Σ_{l<N} p(x(i, l)) * v(l) = 0)",
			},
				func(
					a *Argument,
					S, U *Expr[Set[B]],
					N, H *Expr[Nat],
					σ *Expr[Real],
					x *Arrow2[Nat, Nat, Fun2[B, Nat, Nat]],
					L, R *Arrow[Nat, Fun2[B, Nat, Nat]],
					Y *Arrow[Fun2[B, Nat, Nat], Complex],
					p *Arrow[Fun2[B, Nat, Nat], Int],
					K *Expr[Set[D]],
					F, G *Arrow2[D, Fun2[B, Nat, Nat], Complex],
					finiteK, counting, cleared, factored, halves Fact,
				) {
					rows, rowsDef := a.LetAs[Fun2[Nat, D, Complex]](
						"rowFactor", "λi:num. λz:D. complex_of_real(σ) * G(z, R(i))")
					columns, columnsDef := a.LetAs[Fun2[Nat, D, Complex]]("columnFactor", "λl:num. λz:D. F(z, L(l))")
					factors := a.Have(
						"each integer p(x(i, l)) is the pairing of the row factor of i with the column factor of l",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < N}",
								"l < N",
							},
							Conclusion: "&real_of_int(p(x(i, l))) = " +
								"module_sum(complex_add, &0, K, λz:D. rowFactor(i, z) * columnFactor(l, z))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							below := b.Assume()
							index := b.TermAs[Fun2[B, Nat, Nat]]("x(i, l)")
							split := b.Have(
								"Y at x(i, l) reads the left half L(l) and the right half R(i)",
								"Y(x(i, l)) = module_sum(complex_add, &0, K, λz:D. F(z, L(l)) * G(z, R(i)))",
								BySets(Normalized, below, halves.At(i, l), factored.At(index)),
							)
							b.Show(
								"σ goes into the sum",
								By(
									split,
									cleared.At(index),
									finiteK,
									rowsDef,
									columnsDef,
									At(
										ctx.AtTypeVars(distributeCutScaleLaw, TypeBinder.BindA[D]()),
										K,
										b.TermAs[Fun[D, Complex]]("λz:D. F(z, L(l))"),
										b.TermAs[Fun[D, Complex]]("λz:D. G(z, R(i))"),
										b.TermAs[Complex]("complex_of_real(σ)"))),
							)
						}),
					)
					bounded := a.Have(
						"every entry is at most H",
						"∀i l:num. i ∈ {i:num | i < N} ∧ l < N ⇒ |real_of_int(p(x(i, l)))| ≤ &H",
						By(cleared),
					)
					a.Show(
						"two binary words collide on the rows",
						By(
							finiteK,
							bounded,
							counting,
							factors,
							At(
								ctx.AtTypeVars(factoredKernelCollisionLaw, TypeBinder.BindA[Nat](), TypeBinder.BindD[D]()),
								a.TermAs[Set[Nat]]("{i:num | i < N}"),
								K,
								N,
								H,
								a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λl:num. p(x(i, l))"),
								rows,
								columns)),
					)
				})
			// Rounding and parity, at the indices x(i, l) of a power T: the cleared minor F = D · T with its scaled
			// inverse C, and the integer approximation p = σ · Y within two errors of T, make a sign vector killed by
			// the rows of p vanish.
			parityStage := ctx.Lemma(Statement{
				Binders: "∀S:set(B). " +
					"∀T:site_tensor(complex, B). " +
					"∀N q t o c n D:num. " +
					"∀σ:real. " +
					"∀x:(num → num → B → num → num). " +
					"∀Y:((B → num → num) → complex). " +
					"∀p:((B → num → num) → int). " +
					"∀F C:(num → num → complex). " +
					"∀v:(num → int). " +
					"∀j:num.",
				Hypotheses: []string{
					"&0 < σ",
					"q = 2 ^ t * o",
					"¬(2 ∣ o)",
					"t < c",
					"0 < n",
					"&N * (&D / &2 ^ (c * n)) < &1",
					"∀y:(B → num → num). complex_of_real(σ) * Y(y) = &real_of_int(p(y))",
					"∀y:(B → num → num). " +
						"    y ∈ modular_indices(S, T) ⇒ " +
						"    ∃k:int. " +
						"        |T.coeff(y) - Y(y) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(k)| ≤ " +
						"        &1 / &2 ^ (c * n)",
					"∀i l:num. " +
						"    i < N ∧ l < N ⇒ " +
						"    x(i, l) ∈ modular_indices(S, T) ∧ " +
						"    F(i, l) = &D * T.coeff(x(i, l)) ∧ " +
						"    F(i, l) ∈ integer_image(complex_ring) ∧ " +
						"    C(l, i) ∈ integer_image(complex_ring)",
					"∀k l:num. " +
						"    k < N ∧ l < N ⇒ " +
						"    module_sum(complex_add, &0, {i:num | i < N}, λi:num. C(k, i) * F(i, l)) = " +
						"    COND(l = k, complex_of_real(&(q ^ n)), &0)",
					"∀l:num. l < N ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1",
					"∀i:num. i < N ⇒ Σ_{l<N} p(x(i, l)) * v(l) = 0",
					"j < N",
				},
				Conclusion: "v(j) = 0",
			},
				func(
					a *Argument,
					S *Expr[Set[B]],
					T *Expr[SiteTensor[Complex, B]],
					N, q, t, o, c, n, D *Expr[Nat],
					σ *Expr[Real],
					x *Arrow2[Nat, Nat, Fun2[B, Nat, Nat]],
					Y *Arrow[Fun2[B, Nat, Nat], Complex],
					p *Arrow[Fun2[B, Nat, Nat], Int],
					F, C *Arrow2[Nat, Nat, Complex],
					v *Arrow[Nat, Int],
					j *Expr[Nat],
					σPositive, qSplit, oddO, tBelowC, nPositive, smallError, cleared, twoErrors, minor, inverse, signs,
					kernel, jBelowN Fact,
				) {
					_, highDigits := a.ObtainAs[Fun[Fun2[B, Nat, Nat], Int]](
						"choose the high digit h(y) of each index y of T",
						"∃h:((B → num → num) → int). ∀y:(B → num → num). "+
							"    y ∈ modular_indices(S, T) ⇒ "+
							"    |T.coeff(y) - Y(y) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(h(y))| ≤ "+
							"    &1 / &2 ^ (c * n)",
						By(twoErrors),
						Named("h"),
					)
					entries := a.Have(
						"so at each entry of the minor the two errors hold with the digit h",
						Statement{
							Binders: "∀i l:num.",
							Hypotheses: []string{
								"i < N",
								"l < N",
							},
							Conclusion: "F(i, l) ∈ integer_image(complex_ring) ∧ " +
								"C(l, i) ∈ integer_image(complex_ring) ∧ " +
								"F(i, l) = &D * T.coeff(x(i, l)) ∧ " +
								"complex_of_real(σ) * Y(x(i, l)) = &real_of_int(p(x(i, l))) ∧ " +
								"|T.coeff(x(i, l)) - Y(x(i, l)) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(h(x(i, l)))| ≤ " +
								"&1 / &2 ^ (c * n)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							l := b.FixAs[Nat]("l")
							below := b.Assume()
							index := b.TermAs[Fun2[B, Nat, Nat]]("x(i, l)")
							b.Show(
								"read the minor, the clearing and the digit at x(i, l)",
								By(below, minor.At(i, l), cleared.At(index), highDigits.At(index)),
							)
						}),
					)
					a.Show(
						"rounding and parity force the sign v(j) to vanish",
						By(
							σPositive,
							qSplit,
							oddO,
							tBelowC,
							nPositive,
							smallError,
							entries,
							inverse,
							signs,
							kernel,
							jBelowN,
							At(
								roundingParityContradictionLaw,
								N,
								q,
								t,
								o,
								c,
								n,
								D,
								σ,
								F,
								C,
								a.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λl:num. T.coeff(x(i, l))"),
								a.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λl:num. Y(x(i, l))"),
								a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λl:num. p(x(i, l))"),
								a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λl:num. h(x(i, l))"),
								v,
								j)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					S *Expr[Set[B]],
					X, Y *Expr[SiteTensor[Complex, B]],
					U *Expr[Set[B]],
					r *Expr[Nat],
					onX, onY, UInS, rational, cutY Fact,
				) {
					// Suppose X does not split across U into r terms: the rank of its flattening exceeds r, and a basis
					// of actual rows and of actual columns give a minor with an integral inverse up to q.
					noCut := a.SupposeNot()
					rowBasis, columnBasis, leftLabel, rightLabel, minor := a.Unpack4As[
						Set[Fun[Fun2[B, Nat, Nat], Complex]],
						Set[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex]],
						Fun2[Fun[Fun2[B, Nat, Nat], Complex], B, Fun[Nat, Nat]],
						Fun2[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], B, Fun[Nat, Nat]]](
						GroupPremises(onX, UInS, noCut, At(minorStage, S, X, U, r)), "E", "K", "left", "right")
					minorParts := a.Conjuncts(
						minor,
						"the basis rows are finitely many",
						"so are the basis columns",
						"as many columns as rows",
						"the rank exceeds r",
						"the joined labels are indices of X",
						"the cleared minor and its integral inverse")
					d, q, B0, B1, cleared := a.Unpack4As[
						Nat,
						Nat,
						Fun2[Fun[Fun2[B, Nat, Nat], Complex], Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Int],
						Fun2[Fun[Fun[Fun2[B, Nat, Nat], Complex], Complex], Fun[Fun2[B, Nat, Nat], Complex], Int]](
						minorParts[5], "d", "q", "B₀", "B₁")
					clearedParts := a.Conjuncts(
						cleared,
						"d is positive",
						"q is positive",
						"d clears the minor to B₀",
						"B₁ is the inverse of B₀ up to q")
					rank := a.TermAs[Nat]("card(E)")

					// Fix the parameters: q = 2^t · o with o odd, a precision c above t, a copy rate below the gap between
					// r and the rank, and a power n past every threshold they impose.
					t, o, c, n, parameters := a.Unpack4As[Nat, Nat, Nat, Nat](
						GroupPremises(
							onY, rational, minorParts[3], clearedParts[1], At(parametersStage, S, X, Y, rank, r, d, q)),
						"t", "o", "c", "n")
					parameterParts := a.Conjuncts(
						parameters,
						"q is 2^t times o",
						"o is odd",
						"the precision exceeds t",
						"the power is positive",
						"the rounding errors of a row add up to less than one",
						"the approximation at the power n")
					h, e, σ, H, approximation := a.Unpack4As[Nat, Real, Real, Nat](
						parameterParts[5], "h", "e", "σ", "H")
					approximationParts := a.Conjuncts(
						approximation,
						"X^n is approximated at window h and rate e",
						"σ is positive",
						"few copies leave fewer measurements than binary words",
						"σ clears every admissible mixture to height H")

					// At the power n the target is approximated by a mixture of source powers; cleared of denominators,
					// the approximation factors across the cut through at most m · r^n terms.
					P, p, Q, f, g, approximated := a.Unpack5As[
						Fun[Fun2[B, Nat, Nat], Complex],
						Fun[Fun2[B, Nat, Nat], Int],
						Set[Prod[Nat, Nat]],
						Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex],
						Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex]](
						GroupPremises(
							onX,
							onY,
							UInS,
							cutY,
							approximationParts[0],
							approximationParts[2],
							approximationParts[3],
							At(approximationStage, S, X, Y, U, rank, r, n, c, h, e, σ, H)),
						"P", "p", "Q", "f", "g")
					approximatedParts := a.Conjuncts(
						approximated,
						"σ clears P to integers p of absolute value at most H",
						"X^n is P within the two errors",
						"the pairs are finitely many",
						"few enough for two binary words to collide",
						"P splits across the cut over the pairs")

					// Number the cut words of length n; the powered minor and its powered scaled inverse multiply to q^n.
					words, leftHalf, rightHalf, minorPower, inversePower, numbered := a.Unpack5As[
						Fun2[Nat, Nat, Fun2[B, Nat, Nat]],
						Fun[Nat, Fun2[B, Nat, Nat]],
						Fun[Nat, Fun2[B, Nat, Nat]],
						Fun2[Nat, Nat, Complex],
						Fun2[Nat, Nat, Complex]](
						GroupPremises(
							onX,
							minorParts[0],
							minorParts[1],
							minorParts[2],
							minorParts[4],
							clearedParts[2],
							clearedParts[3],
							At(numberingStage, S, U, X, rowBasis, columnBasis, leftLabel, rightLabel, d, q, n, B0, B1)),
						"x", "L", "R", "F", "C")
					numberedParts := a.Conjuncts(
						numbered,
						"the numbered entries of the powered minor",
						"the powered inverse identity")

					// The collision: the rows of the separated approximation measure fewer values than there are binary
					// words, so two words collide and their difference v, of coordinates −1, 0 and 1, annihilates every row.
					v, collision := a.ObtainAs[Fun[Nat, Int]](
						"two binary words collide: a nonzero signed vector v annihilates the rows p(x(i, l))",
						"∃v:(num → int). "+
							"    (∀l:num. l < card(E) ^ n ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1) ∧ "+
							"    (∃l:num. l < card(E) ^ n ∧ v(l) ≠ 0) ∧ "+
							"    (∀i:num. i < card(E) ^ n ⇒ Σ_{l<card(E) ^ n} p(x(i, l)) * v(l) = 0)",
						By(
							approximatedParts[2],
							approximatedParts[3],
							approximatedParts[0],
							approximatedParts[4],
							numberedParts[0],
							At(
								ctx.AtTypeVars(collisionStage, TypeBinder.BindB[B](), TypeBinder.BindD[Prod[Nat, Nat]]()),
								S,
								U,
								a.TermAs[Nat]("card(E) ^ n"),
								H,
								σ,
								words,
								leftHalf,
								rightHalf,
								P,
								p,
								Q,
								f,
								g)),
						Named("v"),
					)
					collisionParts := a.Conjuncts(
						collision,
						"v has coordinates −1, 0 and 1",
						"v is nonzero",
						"the approximation rows kill v")

					// Rounding and parity: each entry of the powered minor is the scaled approximation plus 2^(cn) times a
					// high digit plus a residual below one in total, so the rounded rows annihilate v, and the scaled
					// inverse forces each coordinate of v to vanish by parity — against its nonzero coordinate.
					j, nonzero := a.UnpackAs[Nat](collisionParts[1], "j")
					a.Show(
						"rounding and parity force the nonzero coordinate v(j) to vanish",
						By(
							nonzero,
							approximationParts[1],
							parameterParts[0],
							parameterParts[1],
							parameterParts[2],
							parameterParts[3],
							parameterParts[4],
							approximatedParts[0],
							approximatedParts[1],
							numberedParts[0],
							numberedParts[1],
							collisionParts[0],
							collisionParts[2],
							At(
								parityStage,
								S,
								a.TermAs[SiteTensor[Complex, B]]("modular_power(X, n)"),
								a.TermAs[Nat]("card(E) ^ n"),
								q,
								t,
								o,
								c,
								n,
								a.TermAs[Nat]("d ^ n"),
								σ,
								words,
								P,
								p,
								minorPower,
								inversePower,
								v,
								j)),
					)
				})
		}),
})}
