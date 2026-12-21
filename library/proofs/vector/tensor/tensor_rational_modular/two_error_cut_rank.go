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
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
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
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/modular_base"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// flatRow is a row of the flattening of a site tensor across a cut: a functional on its indices.
type flatRow = Fun[Fun2[B, Nat, Nat], Complex]

// flatColumn is a column of the flattening: a functional on its rows.
type flatColumn = Fun[flatRow, Complex]

// TwoErrorCutRank: rational two-error approximation does not raise the rank across a cut — when Y splits across
// the cut U into r separated terms and X is below Y in the rational modular preorder, X splits into r terms
// too. Were the rank a of X across the cut above r, an a × a minor of actual rows and columns, approximated
// at a high power from the powers of Y, would make bounded integer row measurements identify two binary words;
// their difference annihilates the rounded rows, and the scaled integral inverse forces it to vanish by parity.
var TwoErrorCutRank = twoErrorCutRankThm{family.Add(registry.ProofEntry{
	Name: "TwoErrorCutRank",
	Key:  "prop_87982915a5f3e5c1",
	Reading: "Every bipartite flattening rank is monotone " +
		"under entrywise two-error tests of bounded map height.",
	Build: family.Sections(Statement{
		Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B). ∀U:set(B). ∀r:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, X)",
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"U ⊆ S",
			"modular_rational(S, X, Y)",
			"site_cut_factorization(complex_ring, S, U, {i:num | i < r}, Y)",
		},
		Conclusion: "site_cut_factorization(complex_ring, S, U, {i:num | i < r}, X)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λm:num. λT:set(A). " +
				"    indexed_functions({i:num | i < m}, λi:num. εu:A. ⊤, λi:num. T)"},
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
			admissibleCopyRate := ctx.Lemma(Statement{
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
										"exp(log(q) · n) is q^n, as exp(log(q)) = q",
										"exp(log(q) * &n) = q ^ n",
										ByArith(
											Normalized,
											qAboveOne,
											real_exp_log.ExpLog.At(q),
											At(real_exp_log.ExpNatMul, n, b.TermAs[Real]("log(q)"))),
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
			eventualExponential := ctx.Lemma(Statement{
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
					halves := a.Have(
						"the two half rates make the full rate",
						"q * &n + q * &n = e * &n",
						ByArith(qDef),
					)
					squared := a.Have(
						"(q · n)² is at most exp(q · n)², as q · n ≤ exp(q · n)",
						"q * &n * (q * &n) ≤ exp(q * &n) * exp(q * &n)",
						ByArith(
							qPositive,
							At(real_exp_log.ExpLowerBound, a.TermAs[Real]("q * &n")),
							real_order_ring.LessEqMul2),
					)
					fullRate := a.Have(
						"which is exp(e · n)",
						"exp(q * &n) * exp(q * &n) = exp(e * &n)",
						By(halves, At(real_exp_log.ExpAdd, a.TermAs[Real]("q * &n"), a.TermAs[Real]("q * &n"))),
					)
					a.Show(
						"n ≤ n · n q² = (q n)² ≤ exp(q n)² = exp(e n)",
						ByArith(
							square,
							At(
								real_order_ring.LessEqMulRight,
								a.TermAs[Real]("&1"),
								a.TermAs[Real]("&n * (q * q)"),
								a.TermAs[Real]("&n")),
							squared,
							fullRate),
					)
				})
			// The integers of absolute value at most a^n · H^n fit in a box of 2^((a + H + 2) · n) values.
			integerBoxCount := ctx.Lemma(Statement{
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
					arg.Show(
						"two more bits hold 2 · a^n · H^n + 1, and a · n + H · n + 2 ≤ (a + H + 2) · n as n is positive",
						ByArith(
							product,
							At(nat_arith.PowTwoNonzero, arg.TermAs[Nat]("a * n + H * n")),
							nPositive,
							At(nat_arith.PowAdd, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("a * n + H * n"), arg.TermAs[Nat]("2")),
							At(
								nat_order.PowTwoMonotone,
								arg.TermAs[Nat]("a * n + H * n + 2"),
								arg.TermAs[Nat]("(a + H + 2) * n"))),
					)
				})
			// At a rate e below the gap between the ranks, the integer measurements of K ≤ m · r^n rows, each
			// bounded by a^n · H^n, take fewer than 2^(a^n) values once n is large.
			binaryCountDominates := ctx.Lemma(Statement{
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
						By(rankGap, At(admissibleCopyRate, a, r)),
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
										ByArith(rateParts[0], At(eventualExponential, b.TermAs[Real]("q / &2"))),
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
									mnSmall := b.Have(
										"n, like m, is at most exp(q n / 2), so m · n is at most exp(q n)",
										"&(m * n) ≤ exp(q * &n)",
										ByArith(
											bounds[2],
											slack.At(n),
											bounds[0],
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
									fewBits := b.Have(
										"the K ≤ m · r^n rows need fewer than a^n bits",
										"(a + H + 2) * n * K < a ^ n",
										ByArith(
											bounds[1],
											At(
												nat_order.LessEqMul2,
												b.TermAs[Nat]("(a + H + 2) * n"),
												b.TermAs[Nat]("(a + H + 2) * n"),
												K,
												b.TermAs[Nat]("m * r ^ n")),
											beatenInN),
									)
									box := b.Have(
										"each measurement takes one of 2^((a + H + 2) · n) values",
										"2 * a ^ n * H ^ n + 1 ≤ 2 ^ ((a + H + 2) * n)",
										ByArith(bounds[0], At(integerBoxCount, a, H, n)),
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
			aggregateEntryTolerance := ctx.Lemma(Statement{
				Binders: "∀a D c n:num.",
				Hypotheses: []string{
					"a * D < 2 ^ c",
					"0 < n",
				},
				Conclusion: "&(a ^ n) * (&D / &2 ^ c) ^ n < &1",
			},
				func(arg *Argument, a, D, c, n *Expr[Nat], precision, nPositive Fact) {
					precisionInR := arg.Have(
						"a · D < 2^c, read in ℝ",
						"&a * &D < &2 ^ c",
						By(
							precision,
							At(real_order_ring.OfNumLessThan, arg.TermAs[Nat]("a * D"), arg.TermAs[Nat]("2 ^ c")),
							At(real_construction.OfNumMul, a, D),
							At(real_pow.OfNumPow, arg.TermAs[Nat]("2"), c)),
					)
					powered := arg.Have(
						"a · D / 2^c lies in [0, 1), 2^c being positive, so its positive power is below one",
						"(&a * (&D / &2 ^ c)) ^ n < &1",
						ByArith(
							nPositive,
							real_pow.PowPos,
							precisionInR,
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
			removePaddedSummands := ctx.Lemma(Statement{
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
							finite_sum.ModuleSumCongruence.At(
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
			// m ≤ exp(e · n) copies number at most C^n once exp(e) ≤ C.
			copiesBoundedByNaturalPower := ctx.Lemma(Statement{
				Binders: "∀e:real. ∀C m n:num.",
				Hypotheses: []string{
					"exp(e) ≤ &C",
					"&m ≤ exp(e * &n)",
				},
				Conclusion: "&m ≤ &C ^ n",
			},
				func(arg *Argument, e *Expr[Real], C, m, n *Expr[Nat], rateBound, copies Fact) {
					powerBound := arg.Have(
						"which is at most C^n",
						"exp(e) ^ n ≤ &C ^ n",
						ByArith(Normalized, rateBound, real_pow.PowMonoBase, At(real_exp_log.ExpPositive, e)),
					)
					arg.Show(
						"m ≤ exp(e · n) = exp(e)^n ≤ C^n",
						ByArith(Normalized, At(real_exp_log.ExpNatMul, n, e), copies, powerBound),
					)
				})
			// Scaled by the window denominators, a mixture of modular terms with windowed weights and maps is an
			// integer of ℂ of bounded absolute value.
			integralApproximationEntries := ctx.Lemma(Statement{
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
					copies := arg.Have(
						"2^h clears each weight and d · (2^h)^card(S) each "+
							"modular term, so each cleared copy is a bounded integer",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < m"},
							Conclusion: "&(&2 ^ h) * " +
								"a(i) * " +
								"(d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x)) ∈ " +
								"integer_image(complex_ring) ∧ " +
								"|&(&2 ^ h) * " +
								"    a(i) * " +
								"    (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x))| ≤ " +
								"&2 ^ h * &2 ^ h * (&card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S)))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							below := b.Assume()
							b.Show(
								"a weight cleared by its window times a term cleared "+
									"by its windows and d, a product of two bounded integers",
								By(
									below,
									windows.At(i),
									finiteS,
									finiteIndices,
									uNonnegative,
									cleared,
									modular_base.ScaledWindow.At(h, a.Apply(i)),
									modular_base.ScaledModularTerm.At(
										S,
										Y,
										b.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]("L(i)"),
										x,
										h,
										d,
										u),
									modular_base.IntegerProductBound.At(
										b.TermAs[Complex]("&(&2 ^ h) * a(i)"),
										b.TermAs[Complex](
											"d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x)"),
										b.TermAs[Real]("&2 ^ h * &2 ^ h"),
										b.TermAs[Real]("&card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S))"))),
							)
						}),
					)
					copyNonnegative := arg.Have(
						"that bound is nonnegative",
						"&0 ≤ &2 ^ h * &2 ^ h * (&card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S)))",
						ByArith(uNonnegative),
					)
					regrouped := arg.Have(
						"in each copy the window scale joins the weight and the denominators join the term",
						"∀i:num. "+
							"    &(&2 ^ h) * "+
							"    (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S))) * "+
							"    (a(i) * modular_term(S, Y, L(i), x)) = "+
							"    &(&2 ^ h) * "+
							"    a(i) * "+
							"    (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x))",
						arg.ForEach(func(i *Expr[Nat]) Action { return ByArith() }),
					)
					sum := arg.Have(
						"so the scaled mixture is the sum of the cleared copies",
						"&(&2 ^ h) * "+
							"(d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S))) * "+
							"module_sum(complex_add, &0, {i:num | i < m}, λi:num. a(i) * modular_term(S, Y, L(i), x)) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < m}, "+
							"    λi:num. "+
							"        &(&2 ^ h) * "+
							"        a(i) * "+
							"        (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x)))",
						Simp(Rev(regrouped)),
						By(num_segment.FiniteBelowStrict.At(m), ring.LeftDistribSumOn.Read(complexRing), set_basic.InUniv),
					)
					arg.Show(
						"a sum of m such integers",
						By(
							num_segment.FiniteBelowStrict.At(m),
							num_segment.CardBelowStrict.At(m),
							copyNonnegative,
							copies,
							sum,
							modular_base.IntegerFoldBounds.At(
								arg.TermAs[Set[Nat]]("{i:num | i < m}"),
								arg.TermAs[Fun[Nat, Complex]](
									"λi:num. "+
										"    &(&2 ^ h) * "+
										"    a(i) * "+
										"    (d * monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * modular_term(S, Y, L(i), x))"),
								arg.TermAs[Real](
									"&2 ^ h * &2 ^ h * (&card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S)))"))),
					)
				})
			// The bound of the integral approximation, m copies of j words of factors bounded by H^n and windows
			// 2^(h n), is a natural power (C · B · H · 4^(h (s + 1)))^n.
			approximationExponentialBound := ctx.Lemma(Statement{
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
									words,
									At(real_pow.OfNumPow, B, n),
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
			pairedCutWordEncoding := ctx.Lemma(Statement{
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
						By(onX, modular_base.PowerWordEncoding.At(S, X, n)),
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
			rationalApproximation := ctx.Lemma(Statement{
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
							By(modular_base.ModularBaseField, field.RingOn),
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
								modular_base.ModularBaseDef,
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
								By(inM, windows.At(i), modular_base.WindowBound.At(h, b.TermAs[Complex]("a(i)"))),
							)
							term := b.Have(
								"the modular term under windowed maps is a modular scalar",
								"modular_term(S, Y, L(i), x) ∈ modular_base.carrier",
								By(
									inM,
									windows.At(i),
									onY,
									modular_base.ModularTermRational.At(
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
			// An integer x with |x| ≤ 1 vanishes when q^n · x is a multiple of 2^(c n) and 2 divides q fewer than c
			// times: with q = 2^t · o and o odd, cancelling 2^(t n) leaves the odd o^n times x even, so x is even.
			signedDivisibility := ctx.Lemma(Statement{
				Binders: "∀q c n:num. ∀x z:int.",
				Hypotheses: []string{
					"0 < q",
					"nat_multiplicity(2, q) < c",
					"0 < n",
					"-1 ≤ x",
					"x ≤ 1",
					"complex_of_real(&(q ^ n)) * &real_of_int(x) = complex_of_real(&(2 ^ (c * n))) * &real_of_int(z)",
				},
				Conclusion: "x = 0",
			},
				func(
					a *Argument,
					q, c, n *Expr[Nat],
					x, z *Expr[Int],
					qPositive, belowC, nPositive, lower, upper, scaled Fact,
				) {
					t, tDef := a.LetAs[Nat]("t", "nat_multiplicity(2, q)")
					o, dyadic := a.ObtainAs[Nat](
						"q is 2^t times an odd o, 2^t the largest power of two dividing it",
						"∃o:num. q = 2 ^ t * o ∧ ¬(2 ∣ o)",
						ByArith(
							Normalized,
							qPositive,
							tDef,
							At(nat_multiplicity.MultiplicityCofactor, a.TermAs[Nat]("2"), q)),
						Named("o"),
					)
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
							dyadic,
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
								ByArith(belowC, tDef, nPositive),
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
							dyadic,
							nat_prime.PrimeTwo,
							At(nat_prime.PrimeDividesPower, a.TermAs[Nat]("2"), o, n),
							At(int_divides.OfNumDivides, a.TermAs[Nat]("2"), a.TermAs[Nat]("o ^ n"))),
					)
					a.Show(
						"an odd multiple of x with |x| ≤ 1 is even only when x = 0",
						By(odd, even, upper, lower, At(SignParity, a.TermAs[Int]("o ^ n"), x, a.TermAs[Int]("2 ^ k * z"))),
					)
				})
			// The embedding of ℤ into ℂ carries the integer sum of the products f(j) · v(j) over a finite set S to the
			// complex sum of the products of the embedded integers.
			integerBilinearEmbedding := ctx.Lemma(Statement{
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
								By(modular_base.ComplexIntegerMap),
							)
							nativeTerms := b.Have(
								"so the sum of integer maps is the sum of embedded products",
								"module_sum(complex_add, &0, S, λj:A. integer_map(complex_ring, f(j) * v(j))) = "+
									"module_sum(complex_add, &0, S, λj:A. &real_of_int(f(j) * v(j)))",
								By(
									integerMapTerms,
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Complex]]("complex_add"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										S,
										b.TermAs[Fun[A, Complex]]("λj:A. integer_map(complex_ring, f(j) * v(j))"),
										b.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j) * v(j)))"))),
							)
							b.Show(
								"chain the equations",
								By(
									integerMapSum,
									nativeTerms,
									At(modular_base.ComplexIntegerMap, b.TermAs[Int]("Σ_{j∈S} f(j) * v(j)"))),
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
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								S,
								a.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j) * v(j)))"),
								a.TermAs[Fun[A, Complex]]("λj:A. complex_of_real(real_of_int(f(j))) * &real_of_int(v(j))"))),
					)
				})
			// A row F that is the rounded row G plus d times the digit row H acts on a vector of G's kernel as d
			// times H does.
			highDigitRowAction := ctx.Lemma(Statement{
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
							finite_sum.ModuleSumCongruence.At(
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
			inverseTransfersHighDigit := ctx.Lemma(Statement{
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
									finite_sum.ModuleSumCongruence.At(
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
										ctx.AtTypeVars(highDigitRowAction, TypeBinder.BindA[B]()),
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
							finite_sum.ModuleSumCongruence.At(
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
										By(
											finiteJ,
											products,
											modular_base.IntegerImageFolds.At(J, c.TermAs[Fun[B, Complex]]("λj:B. H(i, j) * v(j)"))),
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
									modular_base.IntegerImageFolds.At(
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
							modular_base.ComplexIntegerImage.At(arg.TermAs[Complex](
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
			scaledEntryError := ctx.Lemma(Statement{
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
					a.Show(
						"the residual is at most 1 / 2^l, and d times 1 / 2^l is d / 2^l",
						ByArith(Normalized, dNonnegative, XNearY, absolute, real_field.RealDivDef, real_ring.MulAC),
					)
				})
			// A sign vector v killed by the rounded matrix G vanishes when F = G + 2^(c n) D H with H integral and
			// an integral C inverse to F up to q^n: each q^n v(j) is a multiple of 2^(c n), and the 2-part of q
			// is below 2^c.
			matrixParity := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀F G H:(A → B → complex). " +
					"∀C:(B → A → complex). " +
					"∀v:(B → int). " +
					"∀q c n D:num. " +
					"∀j:B.",
				Hypotheses: []string{
					"finite(I)",
					"finite(J)",
					"0 < q",
					"nat_multiplicity(2, q) < c",
					"0 < n",
					"∀i:A. ∀l:B. " +
						"    i ∈ I ∧ l ∈ J ⇒ " +
						"    F(i, l) = G(i, l) + complex_of_real(&(2 ^ (c * n))) * &D * H(i, l) ∧ " +
						"    H(i, l) ∈ integer_image(complex_ring) ∧ " +
						"    C(l, i) ∈ integer_image(complex_ring)",
					"∀l:B. l ∈ J ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1",
					"∀i:A. i ∈ I ⇒ module_sum(complex_add, &0, J, λl:B. G(i, l) * &real_of_int(v(l))) = &0",
					"∀k l:B. " +
						"    k ∈ J ∧ l ∈ J ⇒ " +
						"    module_sum(complex_add, &0, I, λu:A. C(k, u) * F(u, l)) = " +
						"    COND(l = k, complex_of_real(&(q ^ n)), &0)",
					"j ∈ J",
				},
				Conclusion: "v(j) = 0",
			},
				func(
					arg *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					F, G, H *Arrow2[A, B, Complex],
					C *Arrow2[B, A, Complex],
					v *Arrow[B, Int],
					q, c, n, D *Expr[Nat],
					j *Expr[B],
					finiteI, finiteJ, qPositive, belowC, nPositive, entries, signs, kernel, inverse, jInJ Fact,
				) {
					integralV := arg.Have(
						"the signs are integers of ℂ",
						"∀l:B. l ∈ J ⇒ complex_of_real(real_of_int(v(l))) ∈ integer_image(complex_ring)",
						By(modular_base.ComplexIntegerImage),
					)
					k, transferred := arg.ObtainAs[Int](
						"q^n v(j) is 2^(c n) D times an integer k",
						"∃k:int. "+
							"    complex_of_real(&(q ^ n)) * &real_of_int(v(j)) = "+
							"    complex_of_real(&(2 ^ (c * n))) * &D * &real_of_int(k)",
						By(
							finiteI,
							finiteJ,
							jInJ,
							entries,
							kernel,
							inverse,
							integralV,
							At(
								inverseTransfersHighDigit,
								I,
								J,
								F,
								G,
								H,
								C,
								arg.TermAs[Fun[B, Complex]]("λl:B. complex_of_real(real_of_int(v(l)))"),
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
							qPositive,
							belowC,
							nPositive,
							jInJ,
							signs.At(j),
							multiple,
							At(signedDivisibility, q, c, n, arg.TermAs[Int]("v(j)"), arg.TermAs[Int]("D * k"))),
					)
				})
			// Integer rows bounded by H that factor through a finite K kill a nonzero sign vector on a finite set J of
			// columns once (2 card(J) H + 1)^card(K) < 2^card(J): at most card(K) of the rows determine the common
			// kernel, and on those few rows two of the 2^card(J) binary words have the same measurements.
			factoredKernelCollision := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀K:set(D). " +
					"∀H:num. " +
					"∀P:(A → B → int). " +
					"∀F:(A → D → complex). " +
					"∀G:(B → D → complex).",
				Hypotheses: []string{
					"finite(J)",
					"finite(K)",
					"∀i:A. ∀j:B. i ∈ I ∧ j ∈ J ⇒ |real_of_int(P(i, j))| ≤ &H",
					"∀k:num. k ≤ card(K) ⇒ (2 * card(J) * H + 1) ^ k < 2 ^ card(J)",
					"∀i:A. ∀j:B. " +
						"    i ∈ I ∧ j ∈ J ⇒ " +
						"    &real_of_int(P(i, j)) = module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k))",
				},
				Conclusion: "∃v:(B → int). " +
					"    (∀j:B. j ∈ J ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1) ∧ " +
					"    (∃j:B. j ∈ J ∧ v(j) ≠ 0) ∧ " +
					"    (∀i:A. i ∈ I ⇒ Σ_{j∈J} P(i, j) * v(j) = 0)",
			},
				func(
					a *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					K *Expr[Set[D]],
					H *Expr[Nat],
					P *Arrow2[A, B, Int],
					F *Arrow2[A, D, Complex],
					G *Arrow2[B, D, Complex],
					finiteJ, finiteK, bounded, counting, factored Fact,
				) {
					I1, selection := a.UnpackAs[Set[A]](
						GroupPremises(finiteJ, finiteK, FactoredKernelRows.At(I, J, K, F, G)), "I₁")
					selected := a.Conjuncts(
						selection,
						"the selected rows are rows of I",
						"they are finitely many",
						"at most card(K) of them",
						"their common kernel is the kernel of all the rows")
					few := a.Have(
						"few enough that their measurements take fewer than 2^card(J) values",
						"(2 * card(J) * H + 1) ^ card(I₁) < 2 ^ card(J)",
						By(selected[2], counting.At(a.TermAs[Nat]("card(I₁)"))),
					)
					selectedBounded := a.Have(
						"their entries are bounded by H",
						"∀i:A. ∀j:B. i ∈ I₁ ∧ j ∈ J ⇒ |real_of_int(P(i, j))| ≤ &H",
						BySets(Normalized, selected[0], bounded),
					)
					v, signs := a.UnpackAs[Fun[B, Int]](
						GroupPremises(selected[1], finiteJ, selectedBounded, few, SignedKernelVector.At(I1, J, H, P)), "v")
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
							Conclusion: "&real_of_int(Σ_{j∈J} P(i, j) * v(j)) = " +
								"module_sum(complex_add, " +
								"    &0, " +
								"    J, " +
								"    λj:B. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:B. complex_of_real(real_of_int(v(j))))(j))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							inI := b.Assume()
							termwise := b.Have(
								"each entry of the row factors through K",
								"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. complex_of_real(real_of_int(P(i, j))) * &real_of_int(v(j))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    J, "+
									"    λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * &real_of_int(v(j)))",
								BySets(
									Normalized,
									inI,
									factored.At(i),
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Complex]]("complex_add"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										J,
										b.TermAs[Fun[B, Complex]](
											"λj:B. complex_of_real(real_of_int(P(i, j))) * complex_of_real(real_of_int(v(j)))"),
										b.TermAs[Fun[B, Complex]](
											"λj:B. "+
												"    module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * "+
												"    complex_of_real(real_of_int(v(j)))"))),
							)
							b.Show(
								"the embedding of ℤ carries the integer action to the complex one",
								By(
									finiteJ,
									termwise,
									At(
										ctx.AtTypeVars(integerBilinearEmbedding, TypeBinder.BindA[B]()),
										J,
										b.TermAs[Fun[B, Int]]("λj:B. P(i, j)"),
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
								"    J, " +
								"    λj:B. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:B. complex_of_real(real_of_int(v(j))))(j)) = " +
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
								"    J, " +
								"    λj:B. " +
								"        module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * " +
								"        (λj:B. complex_of_real(real_of_int(v(j))))(j)) = " +
								"&0",
						},
						By(
							selectedKill,
							selected[3].At(a.TermAs[Fun[B, Complex]]("λj:B. complex_of_real(real_of_int(v(j)))"))),
					)
					a.Take(v)
					inZ := a.Have(
						"and in ℤ",
						"∀i:A. i ∈ I ⇒ Σ_{j∈J} P(i, j) * v(j) = 0",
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
			// A row R of integers rounding r times an integer row P on a finite set J of columns, each entry within e,
			// kills every sign vector that P kills once card(J) · e < 1, and so does the complex row C it reads as.
			roundedComplexRow := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀R P:(A → B → int). " +
					"∀C:(A → B → complex). " +
					"∀v:(B → int). " +
					"∀r e:real. " +
					"∀i:A.",
				Hypotheses: []string{
					"finite(J)",
					"∀j:B. j ∈ J ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1",
					"∀l:A. l ∈ I ⇒ Σ_{j∈J} P(l, j) * v(j) = 0",
					"∀l:A. ∀j:B. l ∈ I ∧ j ∈ J ⇒ |real_of_int(R(l, j)) - r * real_of_int(P(l, j))| ≤ e",
					"∀l:A. ∀j:B. l ∈ I ∧ j ∈ J ⇒ C(l, j) = &real_of_int(R(l, j))",
					"&card(J) * e < &1",
					"i ∈ I",
				},
				Conclusion: "module_sum(complex_add, &0, J, λj:B. C(i, j) * &real_of_int(v(j))) = &0",
			},
				func(
					a *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					R, P *Arrow2[A, B, Int],
					C *Arrow2[A, B, Complex],
					v *Arrow[B, Int],
					r, e *Expr[Real],
					i *Expr[A],
					finiteJ, signs, kernel, rounding, reads, smallError, iInI Fact,
				) {
					entries := a.Have(
						"at each column the sign is −1, 0 or 1 and the rounding is within e",
						"∀j:B. j ∈ J ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1 ∧ |real_of_int(R(i, j)) - r * real_of_int(P(i, j))| ≤ e",
						BySets(Normalized, iInI, signs, rounding.At(i)),
					)
					roundedKills := a.Have(
						"so the rounded row kills v, as P's row does",
						"Σ_{j∈J} R(i, j) * v(j) = 0",
						By(
							iInI,
							finiteJ,
							smallError,
							entries,
							kernel.At(i),
							RoundedRowKernel.At(
								J,
								a.TermAs[Fun[B, Int]]("λj:B. P(i, j)"),
								a.TermAs[Fun[B, Int]]("λj:B. R(i, j)"),
								v,
								r,
								e)),
					)
					inC := a.Have(
						"read in ℂ",
						"module_sum(complex_add, "+
							"    &0, "+
							"    J, "+
							"    λj:B. complex_of_real(real_of_int(R(i, j))) * &real_of_int(v(j))) = "+
							"&0",
						By(
							roundedKills,
							finiteJ,
							At(
								ctx.AtTypeVars(integerBilinearEmbedding, TypeBinder.BindA[B]()),
								J,
								a.TermAs[Fun[B, Int]]("λj:B. R(i, j)"),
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
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								J,
								a.TermAs[Fun[B, Complex]]("λj:B. complex_of_real(real_of_int(R(i, j))) * &real_of_int(v(j))"),
								a.TermAs[Fun[B, Complex]]("λj:B. C(i, j) * complex_of_real(real_of_int(v(j)))"))),
					)
				})
			// A scale d distributes over a finite sum of products f(k) · g(k), each term written d · g(k) · f(k).
			distributeCutScale := ctx.Lemma(Statement{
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
							finite_sum.ModuleSumCongruence.At(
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
			roundingParityContradiction := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀q c n D:num. " +
					"∀d:real. " +
					"∀F X Y:(A → B → complex). " +
					"∀C:(B → A → complex). " +
					"∀P H:(A → B → int). " +
					"∀v:(B → int). " +
					"∀j:B.",
				Hypotheses: []string{
					"finite(I)",
					"finite(J)",
					"&0 < d",
					"0 < q",
					"nat_multiplicity(2, q) < c",
					"0 < n",
					"&card(J) * (&D / &2 ^ (c * n)) < &1",
					"∀i:A. ∀l:B. " +
						"    i ∈ I ∧ l ∈ J ⇒ " +
						"    F(i, l) ∈ integer_image(complex_ring) ∧ " +
						"    C(l, i) ∈ integer_image(complex_ring) ∧ " +
						"    F(i, l) = &D * X(i, l) ∧ " +
						"    &d * Y(i, l) = &real_of_int(P(i, l)) ∧ " +
						"    |X(i, l) - Y(i, l) - complex_of_real(&(2 ^ (c * n))) * &real_of_int(H(i, l))| ≤ " +
						"    &1 / &2 ^ (c * n)",
					"∀k l:B. " +
						"    k ∈ J ∧ l ∈ J ⇒ " +
						"    module_sum(complex_add, &0, I, λi:A. C(k, i) * F(i, l)) = " +
						"    COND(l = k, complex_of_real(&(q ^ n)), &0)",
					"∀l:B. l ∈ J ⇒ -1 ≤ v(l) ∧ v(l) ≤ 1",
					"∀i:A. i ∈ I ⇒ Σ_{l∈J} P(i, l) * v(l) = 0",
					"j ∈ J",
				},
				Conclusion: "v(j) = 0",
			},
				func(
					a *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					q, c, n, D *Expr[Nat],
					d *Expr[Real],
					F, X, Y *Arrow2[A, B, Complex],
					C *Arrow2[B, A, Complex],
					P, H *Arrow2[A, B, Int],
					v *Arrow[B, Int],
					j *Expr[B],
					finiteI,
					finiteJ,
					dPositive,
					qPositive,
					belowC,
					nPositive,
					smallError,
					entries,
					inverse,
					signs,
					kernel,
					jInJ Fact,
				) {
					scale, scaleDef := a.LetAs[Complex](
						"scale", "complex_of_real(&(2 ^ (c * n))) * complex_of_real(&D)")
					digits, digitsDef := a.LetAs[Fun2[A, B, Complex]](
						"Hc", "λi:A. λl:B. complex_of_real(real_of_int(H(i, l)))")
					rounded, roundedDef := a.LetAs[Fun2[A, B, Complex]](
						"G", "λi:A. λl:B. F(i, l) - scale * Hc(i, l)")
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
						By(modular_base.ComplexIntegerImage),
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
						"∀i:A. ∀l:B. Hc(i, l) ∈ integer_image(complex_ring)",
						By(digitsDef, integral),
					)
					roundedIntegral := a.Have(
						"the rounded entries of the minor are integers",
						"∀i:A. ∀l:B. i ∈ I ∧ l ∈ J ⇒ G(i, l) ∈ integer_image(complex_ring)",
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							l := b.FixAs[B]("l")
							inside := b.Assume()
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
							b.Show(
								"G(i, l) is the integer F(i, l) less an integer",
								By(
									Normalized,
									inside,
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
						"∀i:A. ∀l:B. ∃b:int. i ∈ I ∧ l ∈ J ⇒ G(i, l) = complex_of_real(real_of_int(b))",
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							l := b.FixAs[B]("l")
							b.Cases(b.TermAs[Bool]("i ∈ I ∧ l ∈ J"))
							b.When(
								"inside the minor the rounded entry is an integer",
								func(e *Argument, inside Fact) {
									e.Show(
										"it is the image of an integer",
										By(
											inside,
											roundedIntegral.At(i, l),
											modular_base.ComplexIntegerImage.At(e.TermAs[Complex]("G(i, l)"))),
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
						"∀i:A. ∃f:(B → int). ∀l:B. i ∈ I ∧ l ∈ J ⇒ G(i, l) = complex_of_real(real_of_int(f(l)))",
						a.ForEach(func(i *Expr[A]) Action { return By(representative.At(i)) }),
					)
					R, representatives := a.ObtainAs[Fun2[A, B, Int]](
						"and the minor a matrix R of integer representatives",
						"∃R:(A → B → int). ∀i:A. ∀l:B. i ∈ I ∧ l ∈ J ⇒ G(i, l) = complex_of_real(real_of_int(R(i, l)))",
						By(rowRepresentatives),
						Named("R"),
					)
					roundingError := a.Have(
						"R rounds (D / d) P to within D / 2^(c n)",
						Statement{
							Binders: "∀i:A. ∀l:B.",
							Hypotheses: []string{
								"i ∈ I",
								"l ∈ J",
							},
							Conclusion: "|real_of_int(R(i, l)) - &D / d * real_of_int(P(i, l))| ≤ &D / &2 ^ (c * n)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							l := b.FixAs[B]("l")
							inside := b.Assume()
							roundedEntry := b.Have(
								"R(i, l) is D X(i, l) less its high digit",
								"complex_of_real(real_of_int(R(i, l))) = "+
									"complex_of_real(&D) * X(i, l) - complex_of_real(&(2 ^ (c * n))) * &D * &real_of_int(H(i, l))",
								By(inside, representatives.At(i, l), entries.At(i, l), digitsDef, roundedDef, scaleDef),
							)
							nonnegative := b.Have(
								"D is nonnegative",
								"&0 ≤ &D",
								ByArith(Normalized),
							)
							b.Show(
								"the scaled entry error bounds the rounding",
								By(
									inside,
									dPositive,
									nonnegative,
									entries.At(i, l),
									digitsDef,
									roundedEntry,
									At(
										scaledEntryError,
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
					roundedKills := a.Have(
						"so the rounded rows kill v, the total error being below one",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I",
							},
							Conclusion: "module_sum(complex_add, " +
								"    &0, " +
								"    J, " +
								"    λl:B. G(i, l) * complex_of_real(real_of_int(v(l)))) = " +
								"&0",
						},
						By(
							finiteJ,
							smallError,
							signs,
							kernel,
							roundingError,
							representatives,
							At(
								roundedComplexRow,
								I,
								J,
								R,
								P,
								rounded,
								v,
								a.TermAs[Real]("&D / d"),
								a.TermAs[Real]("&D / &2 ^ (c * n)"))),
					)
					decomposition := a.Have(
						"F is the rounded minor plus 2^(c n) D times the integral digits",
						Statement{
							Binders: "∀i:A. ∀l:B.",
							Hypotheses: []string{
								"i ∈ I",
								"l ∈ J",
							},
							Conclusion: "F(i, l) = G(i, l) + complex_of_real(&(2 ^ (c * n))) * &D * Hc(i, l) ∧ " +
								"Hc(i, l) ∈ integer_image(complex_ring) ∧ " +
								"C(l, i) ∈ integer_image(complex_ring)",
						},
						BySets(
							Normalized,
							roundedDef,
							scaleDef,
							entries,
							digitsIntegral,
							comm_ring.SubAddCancelOn.Read(complex_field.CommRingOn),
							complex_field.ComplexRingDef),
					)
					a.Show(
						"parity forces the sign v(j) to vanish",
						By(
							finiteI,
							finiteJ,
							qPositive,
							belowC,
							nPositive,
							decomposition,
							signs,
							roundedKills,
							inverse,
							jInJ,
							At(matrixParity, I, J, F, rounded, digits, C, v, q, c, n, D, j)),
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
				Conclusion: "site_cut_factorization(complex_ring, S, U, {i:num | i < r}, X)",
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
						Simp(Fwd(site_tensor.SiteCutFactorizationDef)),
						Witness(arg.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
							"λi:num. λu:(B → num → num). COND(i < a, α(i, u), &0)")),
						Witness(β),
						SplitConj(
							Case(
								"the padded and the given factors are complex numbers",
								By(set_basic.InUniv)),
							Case(
								"at a word x of X the a rows give the coefficient, and the padded rows add nothing",
								Derive(func(b *Argument) {
									x := b.FixAs[Fun2[B, Nat, Nat]]("x")
									admissible := b.Assume()
									leftHalf := b.Have(
										"the restriction of x to U is a left cut word",
										"normalize_on(U, λk:num. 0, x) ∈ indexed_functions(U, λs:B. λk:num. 0, X.labels)",
										By(admissible, UInS, CutRestriction.At(S, U, zero, labels, x)),
									)
									rightSides := b.Have(
										"the sites off U are sites",
										"S ∖ U ⊆ S",
										BySets(),
									)
									rightHalf := b.Have(
										"and its restriction to S ∖ U a right cut word",
										"normalize_on(S ∖ U, λk:num. 0, x) ∈ indexed_functions(S ∖ U, λs:B. λk:num. 0, X.labels)",
										By(admissible, rightSides, CutRestriction.At(S, b.TermAs[Set[B]]("S ∖ U"), zero, labels, x)),
									)
									joined := b.Have(
										"the two restrictions join to x",
										"(λs:B. COND(s ∈ U, normalize_on(U, λk:num. 0, x, s), normalize_on(S ∖ U, λk:num. 0, x, s))) = x",
										By(UInS, admissible, CutRecombine.At(S, U, zero, labels, x)),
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
									b.Show(
										"the padded summands from a on drop out",
										By(
											coefficient,
											small,
											At(
												removePaddedSummands,
												a,
												r,
												b.TermAs[Fun[Nat, Complex]]("λi:num. α(i, normalize_on(U, λk:num. 0, x))"),
												b.TermAs[Fun[Nat, Complex]]("λi:num. β(i, normalize_on(S ∖ U, λk:num. 0, x))"))),
									)
								}))),
					)
				})
			// The minor: were X not split across the cut U into r terms, the rank a of its flattening would exceed r.
			// A basis E of actual rows and a basis K of actual columns give an a × a minor, its entries the
			// coefficients of X at the words joining the row labels left and the column labels right; d clears it
			// to the integer matrix B₀, and B₁ is its integral inverse up to the scalar q.
			minor := ctx.Lemma(Statement{
				Binders: "∀S:set(B). ∀X:site_tensor(complex, B). ∀U:set(B). ∀r:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, X)",
					"U ⊆ S",
					"¬site_cut_factorization(complex_ring, S, U, {i:num | i < r}, X)",
				},
				Conclusion: "∃E:set((B → num → num) → complex). " +
					"∃K:set(((B → num → num) → complex) → complex). " +
					"∃left:(((B → num → num) → complex) → B → num → num). " +
					"∃right:((((B → num → num) → complex) → complex) → B → num → num). " +
					"    finite(E) ∧ " +
					"    finite(K) ∧ " +
					"    r < card(E) ∧ " +
					"    (∀u:((B → num → num) → complex). ∀v:(((B → num → num) → complex) → complex). " +
					"        u ∈ E ∧ v ∈ K ⇒ (λs:B. COND(s ∈ U, left(u, s), right(v, s))) ∈ modular_indices(S, X)) ∧ " +
					"    (∃d q:num. " +
					"    ∃B₀:(((B → num → num) → complex) → (((B → num → num) → complex) → complex) → int). " +
					"    ∃B₁:((((B → num → num) → complex) → complex) → ((B → num → num) → complex) → int). " +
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
					modularRing := arg.TermAs[RingOps[Complex]]("field_ring(modular_base)")
					baseField := arg.Have(
						"the modular base is a field",
						"field_on(modular_base)",
						By(modular_base.ModularBaseField),
					)
					scalarRing := arg.Have(
						"so its ring is a commutative ring",
						"comm_ring_on(field_ring(modular_base))",
						By(baseField, field.RingOn),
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
						"the sites are finitely many, and so are those on either side of the cut",
						"finite(U) ∧ finite(S ∖ U)",
						By(
							onX,
							site_tensor.OnFinite.At(modularRing, S, X),
							UInS,
							finite_set.FiniteSubset,
							finite_set.FiniteDiff),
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
							indexed_functions.IndexedFunctionsFinite.At(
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
									free_module.FiniteFreeModuleMember.At(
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
							module_dimension.IndependentSpanningSubset.At(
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
							module_dimension.ColumnsSpan.At(
								arg.TermAs[FieldOps[Complex]]("modular_base"),
								rightWords,
								rowBasisSet)),
					)
					columnModule := arg.Have(
						"W is a module",
						"module_on(field_ring(modular_base), W)",
						By(Normalized, scalarRing, WDef, free_module.FreeModuleOn.At(modularRing, rowBasisSet)),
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
							linear_independence.BasisWithinSpanning.At(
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
							module_dimension.FreeModuleFiniteDim.At(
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
							module_dimension.FiniteDimensionalBasis.At(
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
									module_dimension.DeltaBasisExpansionEntry.At(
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
						By(Normalized, scalarRing, VDef, free_module.FreeModuleOn.At(modularRing, rightWords)),
					)
					rowSpanSubmodule := arg.Have(
						"the row span N is a submodule of V",
						"submodule(field_ring(modular_base), V, N)",
						By(
							Normalized,
							rowModule,
							rowsInModule,
							NDef,
							submodule.SpanSubmodule.At(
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
							submodule.SubmoduleModuleOn.At(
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
							linear_independence.BasisRestrict.At(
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
								BySets(inRows, NDef, submodule.SubsetSpan.At(modularRing, rowSpace, rows)),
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
										module_dimension.BasisCoordinatesSpec.At(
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
									free_module.FreeModuleSumApply.At(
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
							modular_base.ModularBaseDef,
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
									free_module.DeltaAtIn.At(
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
							By(modular_base.ModularBaseDef, field.RestrictFieldDef, complex_field.ComplexFieldOpsDef),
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
									free_module.DeltaAtDef.At(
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
							modular_base.ClearedMatrixInverse.At(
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
									CutJoin.At(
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
					arg.Take(rowBasisSet)
					arg.Take(columnBasisSet)
					arg.Take(rowLabel)
					arg.Take(columnLabel)
					arg.Show(
						"take the basis rows E, the basis columns K and their labels",
						SplitConj(
							Case(
								"E and K are finite, E has more than r elements, and their joined labels index X",
								By(Normalized, rowBasisParts[1], square, aDef, rankGap, joinedWords)),
							Case(
								"the cleared minor and its integral inverse",
								Derive(func(b *Argument) {
									b.Take(denominator)
									b.Take(scale)
									b.Take(minorInteger)
									b.Take(inverseInteger)
									b.Show(
										"take d₀, q, B₀ and B₁",
										By(clearedParts[1], clearedMinor, clearedParts[3]))
								})),
						),
					)
				})
			// The parameters: a precision c above the exponent t of the power of two in q, with a · d below 2^c, a
			// copy rate e below the gap between r and a, and a power n past every threshold they impose. At n, X^n
			// is approximated at a window h; σ clears every admissible mixture of copies to integers of absolute
			// value at most H; and m ≤ exp(e n) copies of r^n terms leave fewer measurements than binary words.
			parameters := ctx.Lemma(Statement{
				Binders: "∀S:set(B). ∀X Y:site_tensor(complex, B). ∀a r d q:num.",
				Hypotheses: []string{
					"site_tensor_on(field_ring(modular_base), S, Y)",
					"modular_rational(S, X, Y)",
					"r < a",
				},
				Conclusion: "∃c n:num. " +
					"    nat_multiplicity(2, q) < c ∧ " +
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
					onY, rational, rankGap Fact,
				) {
					_, tDef := arg.LetAs[Nat]("t", "nat_multiplicity(2, q)")
					c, cDef := arg.LetAs[Nat]("c", "a * d + t + 1")
					precisionParts := arg.Conjuncts(
						arg.Have(
							"the precision c exceeds t and a · d, and lies below its power of two",
							"t < c ∧ a * d < 2 ^ c",
							ByArith(cDef, nat_order.LessThanPowTwoSelf.At(c)),
						),
						"the precision exceeds t",
						"a · d is below 2^c")
					e, rate := arg.ObtainAs[Real](
						"choose a copy rate e below the gap between r and a",
						"∃e:real. "+
							"    &0 < e ∧ "+
							"    (∀H:num. ∃N:num. ∀n m K:num. "+
							"        N ≤ n ∧ K ≤ m * r ^ n ∧ &m ≤ exp(e * &n) ⇒ (2 * a ^ n * H ^ n + 1) ^ K < 2 ^ a ^ n)",
						By(rankGap, At(binaryCountDominates, a, r)),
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
						By(rational, cPositive, rateParts[0], At(modular_base.ModularRationalDef.Inst[B](), S, X, Y)),
						Named("h", "N₀"),
					)
					copyBase, copyConstant := arg.ObtainAs[Nat](
						"a natural number C dominates exp(e)",
						"∃C:num. exp(e) ≤ &C",
						By(At(real_archimedean.ExistsNumAbove, arg.TermAs[Real]("exp(e)"))),
						Named("C"),
					)
					modularRing := arg.TermAs[RingOps[Complex]]("field_ring(modular_base)")
					finiteSites := arg.Have(
						"the sites are finitely many",
						"finite(S)",
						By(onY, site_tensor.OnFinite.At(modularRing, S, Y)),
					)
					finiteWords := arg.Have(
						"and so are the indices of Y, the words of its format",
						"finite(modular_indices(S, Y))",
						By(
							Normalized,
							onY,
							site_tensor.WordsOfFormat.At(modularRing, S, Y),
							tensor_local_price.ModularIndicesDef.At(S, Y)),
					)
					values, valuesDef := arg.LetAs[Set[Complex]]("Yvals", "image(Y.coeff, modular_indices(S, Y))")
					finiteValues := arg.Have(
						"and finitely many coefficients",
						"finite(Yvals)",
						By(
							Normalized,
							valuesDef,
							finiteWords,
							finite_set.FiniteImage.At(
								arg.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("Y.coeff"),
								arg.TermAs[Set[Fun2[B, Nat, Nat]]]("modular_indices(S, Y)"))),
					)
					scalarRing := arg.Have(
						"the modular base has a commutative scalar ring",
						"comm_ring_on(field_ring(modular_base))",
						By(modular_base.ModularBaseField, field.RingOn),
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
						By(finiteValues, rationalValues, At(modular_base.CommonDenominator, values)),
						Named("b"),
					)
					denominatorParts := arg.Conjuncts(
						denominator,
						"b is positive",
						"b clears every coefficient of Y")
					clearedSize := arg.TermAs[Fun[Complex, Real]]("λx:complex. |&b * x|")
					M, total := arg.ObtainAs[Nat](
						"the cleared coefficients have a total size at most a natural number M",
						"∃M:num. sum(Yvals, λx:complex. |&b * x|) ≤ &M",
						By(At(real_archimedean.ExistsNumAbove, arg.TermAs[Real]("sum(Yvals, λx:complex. |&b * x|)"))),
						Named("M"),
					)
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
								"b clears it, and its size, one term of the total, is at most M",
								By(
									value,
									denominatorParts[1].At(coefficient),
									finiteValues,
									total,
									complex_abs.AbsNonneg,
									real_sum.TermBound.At(values, clearedSize, inner.TermAs[Real]("&M"), coefficient),
									At(modular_base.ComplexIntegerImage, inner.TermAs[Complex]("complex_of_real(&b) * Y.coeff(y)"))),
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
						By(entryError, precisionParts[1], power[0], At(aggregateEntryTolerance, a, d, c, n)),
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
							By(onY, At(modular_base.PowerIndexCount.Inst[B](), S, Y, n)),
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
										modular_base.ScaledPowerCoefficients.Inst[B](),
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
								By(given[0], copyConstant, At(copiesBoundedByNaturalPower, e, copyBase, m, n)),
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
										ctx.AtTypeVars(integralApproximationEntries, TypeBinder.BindB[B]()),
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
										approximationExponentialBound,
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
									At(
										modular_base.ComplexIntegerImage,
										inner.TermAs[Complex]("complex_of_real(σ) * «mixture»(n, m, w, L, x)")),
									complex_abs.AbsOfReal),
							)
						}),
					)
					arg.Take(c)
					arg.Take(n)
					arg.Show(
						"the parameters c and n",
						SplitConj(
							Case(
								"c exceeds t, n is positive, and a row's rounding errors add up to less than one",
								By(tDef, precisionParts[0], power[0], rowError)),
							Case(
								"at the power n: the approximation, the scale σ, the counting and the height G^n",
								Derive(func(inner *Argument) {
									inner.Take(h)
									inner.Take(e)
									inner.Take(σ)
									inner.Take(inner.TermAs[Nat]("G ^ n"))
									inner.Show(
										"take the window h, the rate e, the scale σ and the height G^n",
										By(approximationAtN, σPositive, counting, height))
								})),
						),
					)
				})
			// The approximation at the power n: a mixture P of m ≤ exp(e n) local terms of Y^n approximates X^n
			// within the two errors at precision c n; σ clears it to integers p of absolute value at most H, and it
			// factors across the cut through the m · r^n pairs of a copy and a term of Y^n.
			approximation := ctx.Lemma(Statement{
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
					"site_cut_factorization(complex_ring, S, U, {i:num | i < r}, Y)",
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
						"        complex_of_real(σ) * «mixture»(n, m, w, L, x) = &real_of_int(z) ∧ |real_of_int(z)| ≤ &H",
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
					m, w, L, unfolded := arg.Unpack3As[
						Nat, Fun[Nat, Complex], Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]](
						arg.Simplified(approximated, Fwd(modular_base.ModularApproxDef)), "m", "w", "L")
					approximationParts := arg.Conjuncts(
						unfolded,
						"there are at most exp(e n) copies",
						"the weights lie in the window",
						"the local maps lie in the window",
						"the maps meet the trivial side condition",
						"the power of X is within the error of the mixture")
					mixture, mixtureDef := arg.LetAs[Fun[Fun2[B, Nat, Nat], Complex]]("P", "«mixture»(n, m, w, L)")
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
						By(modular_base.ModularBaseField, field.RingOn),
					)
					poweredSourceOn := arg.Have(
						"the power of Y is a tensor over the modular base",
						"site_tensor_on(field_ring(modular_base), S, modular_power(Y, n))",
						By(onY, At(modular_base.ModularPowerOn, S, Y, n)),
					)
					poweredTargetOn := arg.Have(
						"and so is the power of X",
						"site_tensor_on(field_ring(modular_base), S, modular_power(X, n))",
						By(onX, At(modular_base.ModularPowerOn, S, X, n)),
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
								ctx.AtTypeVars(rationalApproximation, TypeBinder.BindB[B]()),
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
							modular_base.ModularBaseDef,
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
										modular_base.ErrorDigit,
										b.TermAs[Nat]("c * n"),
										b.TermAs[Complex]("modular_power(X, n).coeff(y) - P(y)")),
									At(real_pow.OfNumPow, b.TermAs[Nat]("2"), b.TermAs[Nat]("c * n"))),
							)
						}),
					)
					poweredSourceCut := arg.Have(
						"the power of Y splits across the cut into r^n terms",
						"site_cut_factorization(complex_ring, S, U, {i:num | i < r ^ n}, modular_power(Y, n))",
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
			// The powered minor: pairs of words of length n over the selected rows E and columns K index entries
			// x(i, l) of the power X^n whose halves across the cut depend on one word each; there the powered minor,
			// cleared by d^n, and its powered inverse multiply to q^n.
			poweredMinor := ctx.Lemma(Statement{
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
					"finite(K)",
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
				Conclusion: "∃x:((num → D) → (num → A) → B → num → num). " +
					"∃L:((num → A) → B → num → num). " +
					"∃R:((num → D) → B → num → num). " +
					"∃F:((num → D) → (num → A) → complex). " +
					"∃C:((num → A) → (num → D) → complex). " +
					"    (∀i:(num → D). ∀l:(num → A). " +
					"        i ∈ «words»(n, K) ∧ l ∈ «words»(n, E) ⇒ " +
					"        x(i, l) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
					"        F(i, l) = &(d ^ n) * modular_power(X, n).coeff(x(i, l)) ∧ " +
					"        F(i, l) ∈ integer_image(complex_ring) ∧ " +
					"        C(l, i) ∈ integer_image(complex_ring) ∧ " +
					"        normalize_on(U, λk:num. 0, x(i, l)) = L(l) ∧ " +
					"        normalize_on(S ∖ U, λk:num. 0, x(i, l)) = R(i)) ∧ " +
					"    (∀k l:(num → A). " +
					"        k ∈ «words»(n, E) ∧ l ∈ «words»(n, E) ⇒ " +
					"        module_sum(complex_add, &0, «words»(n, K), λi:(num → D). C(k, i) * F(i, l)) = " +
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
					onX, finiteK, joined, cleared, inverse Fact,
				) {
					positions := arg.TermAs[Set[Nat]]("{i:num | i < n}")
					rowLetter := arg.TermAs[A]("εu:A. ⊤")
					columnLetter := arg.TermAs[D]("εv:D. ⊤")
					finitePositions := num_segment.FiniteBelowStrict.At(n)
					positionCount := num_segment.CardBelowStrict.At(n)
					_, L, R, encoding := arg.Unpack3As[
						Fun2[Fun[Nat, A], Fun[Nat, D], Fun2[B, Nat, Nat]],
						Fun[Fun[Nat, A], Fun2[B, Nat, Nat]],
						Fun[Fun[Nat, D], Fun2[B, Nat, Nat]]](
						GroupPremises(
							onX,
							joined,
							At(
								ctx.AtTypeVars(
									pairedCutWordEncoding,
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
						"g", "L", "R")
					minorPower, minorPowerDef := arg.LetAs[Fun2[Fun[Nat, D], Fun[Nat, A], Complex]](
						"Ac",
						"λi:(num → D). λl:(num → A). "+
							"    module_sum(complex_mul, "+
							"        &1, "+
							"        {k:num | k < n}, "+
							"        λk:num. complex_of_real(real_of_int(B₀(l(k), i(k)))))")
					inverseMinor, inverseDef := arg.LetAs[Fun2[Fun[Nat, A], Fun[Nat, D], Complex]](
						"Cc",
						"λl:(num → A). λi:(num → D). "+
							"    module_sum(complex_mul, "+
							"        &1, "+
							"        {k:num | k < n}, "+
							"        λk:num. complex_of_real(real_of_int(B₁(i(k), l(k)))))")
					integersInImage := arg.Have(
						"every integer lies in the integer image of ℂ",
						"∀k:int. complex_of_real(real_of_int(k)) ∈ integer_image(complex_ring)",
						By(modular_base.ComplexIntegerImage),
					)
					integral := arg.Have(
						"the powered minor and its powered inverse are products of integers",
						"∀i:(num → D). ∀l:(num → A). "+
							"    Ac(i, l) ∈ integer_image(complex_ring) ∧ Cc(l, i) ∈ integer_image(complex_ring)",
						By(minorPowerDef, inverseDef, finitePositions, integersInImage, modular_base.IntegerImageFolds),
					)
					poweredInverse := arg.Have(
						"on words the powered inverse times the powered minor is q^n times the identity",
						Statement{
							Binders: "∀k l:(num → A).",
							Hypotheses: []string{
								"k ∈ «words»(n, E)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "module_sum(complex_add, &0, «words»(n, K), λi:(num → D). Cc(k, i) * Ac(i, l)) = " +
								"COND(l = k, complex_of_real(&(q ^ n)), &0)",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Fun[Nat, A]]("k")
							l := b.FixAs[Fun[Nat, A]]("l")
							words := b.Assume()
							b.Show(
								"the powered pairing of the row words k and l, whose factors are the entries of Cc and Ac",
								By(
									words,
									finitePositions,
									finiteK,
									positionCount,
									inverse,
									minorPowerDef,
									inverseDef,
									modular_base.PoweredInverse.At(
										positions,
										E,
										K,
										b.TermAs[Fun[Nat, A]]("λi:num. εu:A. ⊤"),
										b.TermAs[Fun[Nat, D]]("λi:num. εv:D. ⊤"),
										b.TermAs[Fun2[A, D, Complex]]("λu:A. λv:D. complex_of_real(real_of_int(B₁(v, u)))"),
										b.TermAs[Fun2[D, A, Complex]]("λv:D. λw:A. complex_of_real(real_of_int(B₀(w, v)))"),
										b.TermAs[Complex]("complex_of_real(&q)"),
										k,
										l),
									At(modular_base.ComplexNaturalPower, q, n)),
							)
						}),
					)
					rowLetters := arg.Have(
						"each letter of a row word is a selected row",
						"∀l:(num → A). ∀k:num. l ∈ «words»(n, E) ∧ k < n ⇒ l(k) ∈ E",
						Derive(func(b *Argument) {
							l := b.FixAs[Fun[Nat, A]]("l")
							k := b.FixAs[Nat]("k")
							inRange := b.Assume()
							b.Show(
								"read the letter off the word",
								By(
									inRange,
									indexed_functions.IndexedFunctionsCoordinate.At(
										positions,
										b.TermAs[Fun[Nat, A]]("λi:num. εu:A. ⊤"),
										b.TermAs[Fun2[Nat, A, Bool]]("λi:num. E"),
										k,
										l)),
							)
						}),
					)
					columnLetters := arg.Have(
						"each letter of a column word is a selected column",
						"∀i:(num → D). ∀k:num. i ∈ «words»(n, K) ∧ k < n ⇒ i(k) ∈ K",
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Nat, D]]("i")
							k := b.FixAs[Nat]("k")
							inRange := b.Assume()
							b.Show(
								"read the letter off the word",
								By(
									inRange,
									indexed_functions.IndexedFunctionsCoordinate.At(
										positions,
										b.TermAs[Fun[Nat, D]]("λi:num. εv:D. ⊤"),
										b.TermAs[Fun2[Nat, D, Bool]]("λi:num. K"),
										k,
										i)),
							)
						}),
					)
					poweredCoefficients := arg.Have(
						"the powered minor is d^n times the coefficient of X^n at the encoded index",
						Statement{
							Binders: "∀i:(num → D). ∀l:(num → A).",
							Hypotheses: []string{
								"i ∈ «words»(n, K)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "Ac(i, l) = &(d ^ n) * modular_power(X, n).coeff(g(l, i))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Nat, D]]("i")
							l := b.FixAs[Fun[Nat, A]]("l")
							words := b.Assume()
							factors := b.Have(
								"each factor of the powered minor is d times a coefficient of X",
								Statement{
									Binders: "∀k:num.",
									Hypotheses: []string{
										"k < n",
									},
									Conclusion: "complex_of_real(real_of_int(B₀(l(k), i(k)))) = " +
										"complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(l(k), s), right(i(k), s)))",
								},
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									position := c.Assume()
									c.Show(
										"the k-th letters are a selected row and a selected column",
										By(
											position,
											words,
											rowLetters.At(l, k),
											columnLetters.At(i, k),
											cleared.At(c.TermAs[A]("l(k)"), c.TermAs[D]("i(k)"))),
									)
								}),
							)
							product := b.Have(
								"so the powered minor is the product of the cleared coefficients",
								"Ac(i, l) = "+
									"module_sum(complex_mul, "+
									"    &1, "+
									"    {k:num | k < n}, "+
									"    λk:num. complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(l(k), s), right(i(k), s))))",
								By(
									minorPowerDef,
									factors,
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Complex]]("complex_mul"),
										b.TermAs[Complex]("complex_of_real(&1)"),
										positions,
										b.TermAs[Fun[Nat, Complex]]("λk:num. complex_of_real(real_of_int(B₀(l(k), i(k))))"),
										b.TermAs[Fun[Nat, Complex]](
											"λk:num. complex_of_real(&d) * X.coeff(λs:B. COND(s ∈ U, left(l(k), s), right(i(k), s)))"))),
							)
							b.Show(
								"d comes out of the product as d^n",
								By(
									finitePositions,
									positionCount,
									product,
									words,
									encoding.At(l, i),
									At(
										modular_base.ConstantFactorProduct,
										b.TermAs[Complex]("complex_of_real(&d)"),
										b.TermAs[Fun[Nat, Complex]]("λk:num. X.coeff(λs:B. COND(s ∈ U, left(l(k), s), right(i(k), s)))"),
										positions),
									At(modular_base.ComplexNaturalPower, d, n)),
							)
						}),
					)
					entries := arg.Have(
						"so at each pair of words the encoded index, the cleared minor and its integral inverse",
						Statement{
							Binders: "∀i:(num → D). ∀l:(num → A).",
							Hypotheses: []string{
								"i ∈ «words»(n, K)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "g(l, i) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
								"Ac(i, l) = &(d ^ n) * modular_power(X, n).coeff(g(l, i)) ∧ " +
								"Ac(i, l) ∈ integer_image(complex_ring) ∧ " +
								"Cc(l, i) ∈ integer_image(complex_ring) ∧ " +
								"normalize_on(U, λk:num. 0, g(l, i)) = L(l) ∧ " +
								"normalize_on(S ∖ U, λk:num. 0, g(l, i)) = R(i)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Nat, D]]("i")
							l := b.FixAs[Fun[Nat, A]]("l")
							words := b.Assume()
							b.Show(
								"read the encoding, the powered minor and the integrality there",
								By(words, poweredCoefficients.At(i, l), integral.At(i, l), encoding.At(l, i)),
							)
						}),
					)
					// The powered minor is handed on transposed, the column word first — x(i, l) is the index g(l, i) — so
					// that for the kernel collision its rows are the column words i, and its columns the row words l, on
					// which the kernel vector lives.
					arg.Take(arg.TermAs[Fun2[Fun[Nat, D], Fun[Nat, A], Fun2[B, Nat, Nat]]](
						"λi:(num → D). λl:(num → A). g(l, i)"))
					arg.Take(L)
					arg.Take(R)
					arg.Take(minorPower)
					arg.Take(inverseMinor)
					arg.Show(
						"the entries and the inverse identity on words",
						By(entries, poweredInverse),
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
					rowBasis, columnBasis, leftLabel, rightLabel, selected := a.Unpack4As[
						Set[flatRow],
						Set[flatColumn],
						Fun2[flatRow, B, Fun[Nat, Nat]],
						Fun2[flatColumn, B, Fun[Nat, Nat]]](
						GroupPremises(onX, UInS, noCut, At(minor, S, X, U, r)), "E", "K", "left", "right")
					minorParts := a.Conjuncts(
						selected,
						"the basis rows are finitely many",
						"so are the basis columns",
						"the rank exceeds r",
						"the joined labels are indices of X",
						"the cleared minor and its integral inverse")
					d, q, B0, B1, cleared := a.Unpack4As[
						Nat,
						Nat,
						Fun2[flatRow, flatColumn, Int],
						Fun2[flatColumn, flatRow, Int]](
						minorParts[4], "d", "q", "B₀", "B₁")
					clearedParts := a.Conjuncts(
						cleared,
						"q is positive",
						"d clears the minor to B₀",
						"B₁ is the inverse of B₀ up to q")
					rank := a.TermAs[Nat]("card(E)")

					// Fix the parameters: a precision c above the exponent of the power of two in q, a copy rate below the
					// gap between r and the rank, and a power n past every threshold they impose.
					c, n, chosen := a.Unpack2As[Nat, Nat](
						GroupPremises(onY, rational, minorParts[2], At(parameters, S, X, Y, rank, r, d, q)),
						"c", "n")
					parameterParts := a.Conjuncts(
						chosen,
						"2 divides q fewer than c times",
						"the power is positive",
						"the rounding errors of a row add up to less than one",
						"the approximation at the power n")
					h, e, σ, H, atPower := a.Unpack4As[Nat, Real, Real, Nat](
						parameterParts[3], "h", "e", "σ", "H")
					approximationParts := a.Conjuncts(
						atPower,
						"X^n is approximated at window h and rate e",
						"σ is positive",
						"few copies leave fewer measurements than binary words",
						"σ clears every admissible mixture to height H")

					// At the power n the target is approximated by a mixture of source powers; cleared of denominators,
					// the approximation factors across the cut through at most m · r^n terms.
					_, _, Q, _, _, approximated := a.Unpack5As[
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
							At(approximation, S, X, Y, U, rank, r, n, c, h, e, σ, H)),
						"P", "p", "Q", "f", "g")
					approximatedParts := a.Conjuncts(
						approximated,
						"σ clears P to integers p of absolute value at most H",
						"X^n is P within the two errors",
						"the pairs are finitely many",
						"few enough for two binary words to collide",
						"P splits across the cut over the pairs")

					// Pair the cut words of length n: the powered minor and its powered scaled inverse multiply to q^n.
					_, _, _, minorPower, inversePower, powered := a.Unpack5As[
						Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Fun2[B, Nat, Nat]],
						Fun[Fun[Nat, flatRow], Fun2[B, Nat, Nat]],
						Fun[Fun[Nat, flatColumn], Fun2[B, Nat, Nat]],
						Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Complex],
						Fun2[Fun[Nat, flatRow], Fun[Nat, flatColumn], Complex]](
						GroupPremises(
							onX,
							minorParts[1],
							minorParts[3],
							clearedParts[1],
							clearedParts[2],
							At(poweredMinor, S, U, X, rowBasis, columnBasis, leftLabel, rightLabel, d, q, n, B0, B1)),
						"x", "L", "R", "F", "C")
					poweredParts := a.Conjuncts(
						powered,
						"the entries of the powered minor on pairs of words",
						"the powered inverse identity")
					rowWords := a.Conjuncts(
						a.Have(
							"there are card(E)^n row words",
							"finite(«words»(n, E)) ∧ card(«words»(n, E)) = card(E) ^ n",
							By(
								minorParts[0],
								num_segment.FiniteBelowStrict.At(n),
								num_segment.CardBelowStrict.At(n),
								indexed_functions.WordCount.At(
									a.TermAs[Set[Nat]]("{i:num | i < n}"),
									rowBasis,
									a.TermAs[flatRow]("εu:(B → num → num) → complex. ⊤"))),
						),
						"the row words are finitely many",
						"card(E)^n of them")
					columnWords := a.Have(
						"the column words are finitely many",
						"finite(«words»(n, K))",
						By(
							minorParts[1],
							num_segment.FiniteBelowStrict.At(n),
							indexed_functions.WordCount.At(
								a.TermAs[Set[Nat]]("{i:num | i < n}"),
								columnBasis,
								a.TermAs[flatColumn]("εv:((B → num → num) → complex) → complex. ⊤"))),
					)

					// The collision: each entry p(x(i, l)), in the row of the column word i and the column of the row word
					// l, is at most H and factors across the cut through the pairs Q — the left half of x(i, l) depends on
					// l alone and the right half on i alone — so the rows measure fewer values than there are binary words;
					// two words collide and their difference v, of coordinates −1, 0 and 1, annihilates every row.
					rowFactor, rowFactorDef := a.LetAs[Fun2[Fun[Nat, flatColumn], Prod[Nat, Nat], Complex]](
						"rowFactor",
						"λi:(num → ((B → num → num) → complex) → complex). λz:prod(num, num). "+
							"    complex_of_real(σ) * g(z, R(i))")
					columnFactor, columnFactorDef := a.LetAs[Fun2[Fun[Nat, flatRow], Prod[Nat, Nat], Complex]](
						"columnFactor", "λl:(num → (B → num → num) → complex). λz:prod(num, num). f(z, L(l))")
					factors := a.Have(
						"each integer p(x(i, l)) is the pairing of the row factor of i with the column factor of l",
						Statement{
							Binders: "∀i:(num → ((B → num → num) → complex) → complex). " +
								"∀l:(num → (B → num → num) → complex).",
							Hypotheses: []string{
								"i ∈ «words»(n, K)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "&real_of_int(p(x(i, l))) = " +
								"module_sum(complex_add, &0, Q, λz:prod(num, num). rowFactor(i, z) * columnFactor(l, z))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Nat, flatColumn]]("i")
							l := b.FixAs[Fun[Nat, flatRow]]("l")
							words := b.Assume()
							index := b.TermAs[Fun2[B, Nat, Nat]]("x(i, l)")
							split := b.Have(
								"P at x(i, l) reads the left half L(l) and the right half R(i)",
								"P(x(i, l)) = module_sum(complex_add, &0, Q, λz:prod(num, num). f(z, L(l)) * g(z, R(i)))",
								BySets(Normalized, words, poweredParts[0].At(i, l), approximatedParts[4].At(index)),
							)
							b.Show(
								"σ goes into the sum",
								By(
									split,
									approximatedParts[0].At(index),
									approximatedParts[2],
									rowFactorDef,
									columnFactorDef,
									At(
										ctx.AtTypeVars(distributeCutScale, TypeBinder.BindA[Prod[Nat, Nat]]()),
										Q,
										b.TermAs[Fun[Prod[Nat, Nat], Complex]]("λz:prod(num, num). f(z, L(l))"),
										b.TermAs[Fun[Prod[Nat, Nat], Complex]]("λz:prod(num, num). g(z, R(i))"),
										b.TermAs[Complex]("complex_of_real(σ)"))),
							)
						}),
					)
					bounded := a.Have(
						"every entry is at most H",
						Statement{
							Binders: "∀i:(num → ((B → num → num) → complex) → complex). " +
								"∀l:(num → (B → num → num) → complex).",
							Hypotheses: []string{
								"i ∈ «words»(n, K)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "|real_of_int(p(x(i, l)))| ≤ &H",
						},
						By(approximatedParts[0]),
					)
					fewPairs := a.Have(
						"few enough pairs for two binary words on the row words to collide",
						"∀k:num. k ≤ card(Q) ⇒ (2 * card(«words»(n, E)) * H + 1) ^ k < 2 ^ card(«words»(n, E))",
						By(approximatedParts[3], rowWords[1]),
					)
					v, collision := a.UnpackAs[Fun[Fun[Nat, flatRow], Int]](
						GroupPremises(
							rowWords[0],
							approximatedParts[2],
							bounded,
							fewPairs,
							factors,
							At(
								ctx.AtTypeVars(
									factoredKernelCollision,
									TypeBinder.BindA[Fun[Nat, flatColumn]](),
									TypeBinder.BindB[Fun[Nat, flatRow]](),
									TypeBinder.BindD[Prod[Nat, Nat]]()),
								a.TermAs[Set[Fun[Nat, flatColumn]]]("«words»(n, K)"),
								a.TermAs[Set[Fun[Nat, flatRow]]]("«words»(n, E)"),
								Q,
								H,
								a.TermAs[Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Int]](
									"λi:(num → ((B → num → num) → complex) → complex). λl:(num → (B → num → num) → complex). "+
										"    p(x(i, l))"),
								rowFactor,
								columnFactor)),
						"v")
					collisionParts := a.Conjuncts(
						collision,
						"v has coordinates −1, 0 and 1",
						"v is nonzero",
						"the approximation rows kill v")

					// Rounding and parity: each entry of the powered minor is the scaled approximation plus 2^(cn) times a
					// high digit plus a residual below one in total, so the rounded rows annihilate v, and the scaled
					// inverse forces each coordinate of v to vanish by parity — against its nonzero coordinate.
					j, nonzero := a.UnpackAs[Fun[Nat, flatRow]](collisionParts[1], "j")
					_, highDigits := a.ObtainAs[Fun[Fun2[B, Nat, Nat], Int]](
						"choose the high digit k(y) of each index y of X^n",
						"∃k:((B → num → num) → int). ∀y:(B → num → num). "+
							"    y ∈ modular_indices(S, modular_power(X, n)) ⇒ "+
							"    |modular_power(X, n).coeff(y) - "+
							"        P(y) - "+
							"        complex_of_real(&(2 ^ (c * n))) * &real_of_int(k(y))| ≤ "+
							"    &1 / &2 ^ (c * n)",
						By(approximatedParts[1]),
						Named("k"),
					)
					entries := a.Have(
						"so at each entry of the powered minor the two errors hold with the digit k",
						Statement{
							Binders: "∀i:(num → ((B → num → num) → complex) → complex). " +
								"∀l:(num → (B → num → num) → complex).",
							Hypotheses: []string{
								"i ∈ «words»(n, K)",
								"l ∈ «words»(n, E)",
							},
							Conclusion: "F(i, l) ∈ integer_image(complex_ring) ∧ " +
								"C(l, i) ∈ integer_image(complex_ring) ∧ " +
								"F(i, l) = &(d ^ n) * modular_power(X, n).coeff(x(i, l)) ∧ " +
								"complex_of_real(σ) * P(x(i, l)) = &real_of_int(p(x(i, l))) ∧ " +
								"|modular_power(X, n).coeff(x(i, l)) - " +
								"    P(x(i, l)) - " +
								"    complex_of_real(&(2 ^ (c * n))) * &real_of_int(k(x(i, l)))| ≤ " +
								"&1 / &2 ^ (c * n)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Fun[Nat, flatColumn]]("i")
							l := b.FixAs[Fun[Nat, flatRow]]("l")
							words := b.Assume()
							index := b.TermAs[Fun2[B, Nat, Nat]]("x(i, l)")
							b.Show(
								"read the minor, the clearing and the digit at x(i, l)",
								By(words, poweredParts[0].At(i, l), approximatedParts[0].At(index), highDigits.At(index)),
							)
						}),
					)
					columnError := a.Have(
						"the rounding errors of a row add up to less than one",
						"&card(«words»(n, E)) * (&(d ^ n) / &2 ^ (c * n)) < &1",
						By(parameterParts[2], rowWords[1]),
					)
					a.Show(
						"rounding and parity force the nonzero coordinate v(j) to vanish",
						By(
							nonzero,
							columnWords,
							rowWords[0],
							approximationParts[1],
							clearedParts[0],
							parameterParts[0],
							parameterParts[1],
							columnError,
							entries,
							poweredParts[1],
							collisionParts[0],
							collisionParts[2],
							At(
								ctx.AtTypeVars(
									roundingParityContradiction,
									TypeBinder.BindA[Fun[Nat, flatColumn]](),
									TypeBinder.BindB[Fun[Nat, flatRow]]()),
								a.TermAs[Set[Fun[Nat, flatColumn]]]("«words»(n, K)"),
								a.TermAs[Set[Fun[Nat, flatRow]]]("«words»(n, E)"),
								q,
								c,
								n,
								a.TermAs[Nat]("d ^ n"),
								σ,
								minorPower,
								a.TermAs[Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Complex]](
									"λi:(num → ((B → num → num) → complex) → complex). λl:(num → (B → num → num) → complex). "+
										"    modular_power(X, n).coeff(x(i, l))"),
								a.TermAs[Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Complex]](
									"λi:(num → ((B → num → num) → complex) → complex). λl:(num → (B → num → num) → complex). "+
										"    P(x(i, l))"),
								inversePower,
								a.TermAs[Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Int]](
									"λi:(num → ((B → num → num) → complex) → complex). λl:(num → (B → num → num) → complex). "+
										"    p(x(i, l))"),
								a.TermAs[Fun2[Fun[Nat, flatColumn], Fun[Nat, flatRow], Int]](
									"λi:(num → ((B → num → num) → complex) → complex). λl:(num → (B → num → num) → complex). "+
										"    k(x(i, l))"),
								v,
								j)),
					)
				})
		}),
})}
