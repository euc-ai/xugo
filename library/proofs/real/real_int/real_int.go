// real_int.go — the chapter: ℤ inside ℝ.
//
// Four parts, marked by banners:
//
// - The reals that are integers
// - What the integers are closed under
// - `real_of_int` carries ℤ's operations and order to ℝ's
// - The image of `real_of_int` is the integers

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The reals that are integers
// ---------------------------------------------------------------------------
//
// `integer` is defined by the absolute-value form; the ± form below is
// what every later statement reads, and every natural satisfies it.

// IntegerIffPlusMinusNat — a real is an integer exactly when it is a
// natural or the negation of one.
//
// `integer` is defined by the absolute-value form, which is compact but
// says nothing usable: no later proof reasons about |x|. This member is
// the translation into the ± form, and every later statement about
// integers in ℝ — what an image of `real_of_int` looks like, and each
// closure argument — reads it rather than the definition.
//
// The two directions are different in kind, and the ⇒ one is why
// signSplitsAbs exists: opening the conditional inside `real_abs` is
// the whole cost of this member, so it is paid once, in a lemma, and
// the direction that needs it becomes a substitution.
var IntegerIffPlusMinusNat = integerIffPlusMinusNatThm{family.Add(registry.ProofEntry{
	Name: "IntegerIffPlusMinusNat",
	Key:  "prop_f989ae50ffba0b38",
	Build: family.Sections("∀x:real. integer(x) ⇔ ∃n:num. x = &n ∨ x = -&n",
		func(ctx *Script, headline string) *GoalStackNode {
			signSplitsAbs := ctx.Lemma("∀x:real. x = |x| ∨ x = -|x|", func(a *Argument) {
				// Unfolding leaves `x = COND(&0 ≤ x, x, -x) ∨ x = -COND(…)`:
				// whichever branch the sign takes, one disjunct is x = x and
				// the other needs only that negating twice returns x.
				a.Do(
					Unfold(real_sgn_abs.RealAbsDef),
					By(real_ring.NegNeg),
				)
			})

			absIsNat := ctx.Lemma("∀x:real. ∀n:num. |x| = &n ⇔ x = &n ∨ x = -&n", func(a *Argument, x, n Term) {
				a.Iff()
				a.Forward(
					"x₀ is ±|x₀|, and |x₀| is &n₀",
					func(a *Argument, absIsN Fact) {
						a.Show(
							"substituting &n₀ for |x₀| in the sign split is the disjunction",
							By(absIsN, At(signSplitsAbs, x)))
					})
				a.Backward(
					"both of ±&n₀ have absolute value &n₀",
					func(a *Argument, isPlusMinus Fact) {
						a.Do(isPlusMinus.SplitDisj(
							LeftHolds(
								"x₀ = &n₀ — a natural is its own absolute value",
								Given(func(a *Argument, isNat Fact) {
									a.Show(
										"|&n₀| = &n₀ outright",
										By(Normalized, isNat, real_sgn_abs.AbsOfNum))
								})),
							RightHolds(
								"x₀ = -&n₀ — the sign comes off first, and the same law finishes",
								Given(func(a *Argument, isNegNat Fact) {
									a.Show(
										"|-&n₀| is |&n₀|, which is &n₀",
										By(Normalized, isNegNat, real_sgn_abs.AbsOfNum, real_sgn_abs.AbsEven))
								})),
						))
					})
			})

			return ctx.Theorem(headline, func(a *Argument) {
				// `integer x` abbreviates `∃n. |x| = &n`, so the headline is
				// absIsNat under that existential — the same n on both sides.
				a.Do(
					Unfold(IntegerDef),
					By(absIsNat),
				)
			})
		}),
})}

// IntegerOfNum — every natural, seen in ℝ, is an integer: its absolute
// value is itself, a natural.
//
// The one integrality fact every chapter above this one wants on sight,
// so it is stated once rather than read out of the ± characterization at
// each use.
var IntegerOfNum = integerOfNumThm{family.Add(registry.ProofEntry{
	Name: "IntegerOfNum",
	Key:  "prop_53a14c071cc5a916",
	Build: family.Theorem("∀n:num. integer(&n)",
		func(a *Argument, n *Expr[Nat]) {
			a.Do(Unfold(IntegerDef))
			a.Take(n)
			a.Show(
				"|&n| = &n",
				By(real_sgn_abs.AbsOfNum.At(n)))
		}),
})}

// ---------------------------------------------------------------------------
// What the integers are closed under
// ---------------------------------------------------------------------------
//
// `integer` cuts a subset out of ℝ, and the three statements here say
// that subset is a SUBRING of it: negation, multiplication and addition
// all keep a real inside. Nothing below mentions ℤ or `real_of_int` —
// each is an ordinary fact about reals, proved by reading the ±
// characterization at the operands and again at the answer, with ℝ's own
// algebra in between.

// IntegerClosedUnderNeg — the negation of an integer is an integer.
//
// The shortest of the three, and the only one where the answer's natural
// is the operand's own: r₀ is &n₀ or -&n₀, so -r₀ is -&n₀ or &n₀, and n₀
// witnesses the characterization on either branch. The two branches swap
// places, which is all a negation does to a ± form; the branch that
// arrives already negated is the only one that costs anything, and it
// costs one cancellation.
var IntegerClosedUnderNeg = integerClosedUnderNegThm{family.Add(registry.ProofEntry{
	Name: "IntegerClosedUnderNeg",
	Key:  "prop_52fbc5fa64736afa",
	Build: family.Theorem(Statement{
		Binders: "∀r:real.",
		Hypotheses: []string{
			"integer(r)",
		},
		Conclusion: "integer(-r)",
	},
		func(a *Argument, r Term, rIsInteger Fact) {
			v := ops(a.Ctx())
			negR := v.RealNeg.Apply(r) // -r₀, the answer

			n, rIsPlusMinus := a.Obtain(
				"r is ±&n₀ for some natural n₀",
				"∃n:num. r = &n ∨ r = -&n",
				By(rIsInteger, IntegerIffPlusMinusNat))

			negIsPlusMinus := a.Have(
				"negating exchanges the two branches and keeps the natural",
				"-r = &n ∨ -r = -&n",
				// Normalized: both branches are the operand's own equation with
				// a sign written on it, so the two premises meet the goal by
				// rewriting rather than by refutation, and no key is recorded.
				By(
					Normalized,
					rIsPlusMinus,
					// --&n₀ = &n₀, which turns the already-negated branch back
					// into the plus one. The other branch is its equation
					// negated as it stands.
					At(real_ring.NegNeg, v.RealOfNum.Apply(n)),
				))

			a.Show(
				"and being ±a natural is what being an integer means",
				By(negIsPlusMinus, At(IntegerIffPlusMinusNat, negR)))
		}),
})}

// IntegerClosedUnderMul — the product of two integers is an integer.
//
// The schoolbook sign rule. Both factors are ±a natural, so the product
// is ± the product of those two naturals — and the witness m₀ · n₀ is the
// SAME whichever way the four sign patterns fall, which is why no case
// split appears. The patterns are instead the ground instances in the
// claim's premise list, read in order: both plus, one minus each way, and
// both minus, that last one taking two lines because its two minus signs
// come off one at a time.
var IntegerClosedUnderMul = integerClosedUnderMulThm{family.Add(registry.ProofEntry{
	Name: "IntegerClosedUnderMul",
	Key:  "prop_ed6519845daa1595",
	Build: family.Theorem(Statement{
		Binders: "∀r s:real.",
		Hypotheses: []string{
			"integer(r)",
			"integer(s)",
		},
		Conclusion: "integer(r * s)",
	},
		func(a *Argument, r, s Term, rIsInteger, sIsInteger Fact) {
			v := ops(a.Ctx())

			m, rIsPlusMinus := a.Obtain(
				"r is ±&m₀ for some natural m₀",
				"∃m:num. r = &m ∨ r = -&m",
				By(rIsInteger, IntegerIffPlusMinusNat))
			n, sIsPlusMinus := a.Obtain(
				"and s is ±&n₀ for some natural n₀",
				"∃n:num. s = &n ∨ s = -&n",
				By(sIsInteger, IntegerIffPlusMinusNat))

			rm := v.RealOfNum.Apply(m)            // &m₀
			rn := v.RealOfNum.Apply(n)            // &n₀
			natProduct := v.RealMul.Apply(rm, rn) // &m₀ * &n₀

			productIsPlusMinus := a.Have(
				"however the two signs fall, the product is ±&(m · n) — one witness serves all four",
				"r * s = &(m * n) ∨ r * s = -&(m * n)",
				By(
					rIsPlusMinus,
					sIsPlusMinus,
					// &(m₀ · n₀) = &m₀ · &n₀ — both signs +, and the
					// natural the other three patterns are measured against.
					At(real_construction.OfNumMul, m, n),
					// &m₀ · -&n₀ = -(&m₀ · &n₀) — one sign negative.
					At(real_ring.MulRightNeg, rm, rn),
					// -&m₀ · &n₀ = -(&m₀ · &n₀) — the mirror of it.
					At(real_ring.MulLeftNeg, rm, rn),
					// -&m₀ · -&n₀ = -(&m₀ · -&n₀), which the premise above
					// rewrites to --(&m₀ · &n₀) …
					At(real_ring.MulLeftNeg, rm, v.RealNeg.Apply(rn)),
					// … and --(&m₀ · &n₀) = &m₀ · &n₀ turns both-negative
					// back into the positive disjunct.
					At(real_ring.NegNeg, natProduct),
				))

			a.Show(
				"and being ±a natural is what being an integer means",
				By(productIsPlusMinus, At(IntegerIffPlusMinusNat, v.RealMul.Apply(r, s))))
		}),
})}

// IntegerClosedUnderAdd — the sum of two integers is an integer.
//
// Stated like its multiplicative twin and proved completely differently,
// because addition has no single witness. Both summands are ±a natural,
// and the four sign patterns do NOT share an answer: like signs give
// ±&(m₀ + n₀), unlike signs give a DIFFERENCE of naturals, whose sign is
// whichever of the two is larger. So the four patterns are four cases
// here, and two of them route through the fact below.
//
// That fact — a difference of naturals is an integer — is where the ℕ
// order enters the argument: comparing
// m₀ and n₀ is what names the gap d₀ that the difference turns out to be
// ∓. Above the gap the argument is pure additive-group rearrangement, one
// axiom per step.
var IntegerClosedUnderAdd = integerClosedUnderAddThm{family.Add(registry.ProofEntry{
	Name: "IntegerClosedUnderAdd",
	Key:  "prop_a693395240aacc1d",
	Build: family.Sections(Statement{
		Binders: "∀r s:real.",
		Hypotheses: []string{
			"integer(r)",
			"integer(s)",
		},
		Conclusion: "integer(r + s)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			v := ops(ctx)

			natDifferenceIsInteger := ctx.Lemma("∀m n:num. integer(&m + -&n)",
				func(a *Argument, m, n Term) {
					rm := v.RealOfNum.Apply(m)               // &m₀
					rn := v.RealOfNum.Apply(n)               // &n₀
					negRm := v.RealNeg.Apply(rm)             // -&m₀
					negRn := v.RealNeg.Apply(rn)             // -&n₀
					difference := v.RealAdd.Apply(rm, negRn) // &m₀ + -&n₀

					differenceIsPlusMinus := a.Have(
						"the smaller cancels off entirely, leaving ∓ the gap between them",
						"∃k:num. &m + -&n = &k ∨ &m + -&n = -&k",
						Derive(func(a *Argument) {
							// Cited bare: the claim IS totality at (m₀, n₀), so
							// the cite closes on it outright and has no witness
							// slot left over.
							comparable := a.Have(
								"one of m, n is at most the other",
								"m ≤ n ∨ n ≤ m",
								Cite(nat_order.LessEqTotal))

							a.Do(comparable.SplitDisj(
								LeftHolds(
									"m₀ ≤ n₀ — n₀ is m₀ plus a gap d₀, and the difference is -&d₀",
									Given(func(a *Argument, mAtMostN Fact) {
										d, gap := a.Obtain(
											"name the gap up from m₀ to n₀",
											"∃d:num. n₀ = m₀ + d",
											By(mAtMostN, nat_order.LessEqExists))
										negRd := v.RealNeg.Apply(v.RealOfNum.Apply(d)) // -&d₀

										a.Take(d)
										a.Show(
											"&m₀ + -(&m₀ + &d₀) regroups to (&m₀ + -&m₀) + -&d₀, and the unit falls away",
											By(
												gap,
												At(real_construction.OfNumAdd, m, d), // &(m₀ + d₀) = &m₀ + &d₀
												At(real_ring.NegAdd, rm, v.RealOfNum.Apply(d)),   // -(&m₀ + &d₀) = -&m₀ + -&d₀
												At(real_construction.AddAssoc, rm, negRm, negRd), // &m₀ + (-&m₀ + -&d₀) = &m₀ + -&m₀ + -&d₀
												At(real_construction.AddSym, rm, negRm),          // &m₀ + -&m₀ = -&m₀ + &m₀
												At(real_construction.AddLeftInv, rm),             // -&m₀ + &m₀ = &0
												real_construction.AddLeftId,
											))
									})),

								RightHolds(
									"n₀ ≤ m₀ — m₀ is n₀ plus a gap d₀, and the difference is &d₀ itself",
									Given(func(a *Argument, nAtMostM Fact) {
										d, gap := a.Obtain(
											"name the gap up from n₀ to m₀",
											"∃d:num. m₀ = n₀ + d",
											By(nAtMostM, nat_order.LessEqExists))
										rd := v.RealOfNum.Apply(d)         // &d₀
										shifted := v.RealAdd.Apply(rn, rd) // &n₀ + &d₀

										a.Take(d)
										a.Show(
											"(&n₀ + &d₀) + -&n₀ commutes the -&n₀ to the front, where it cancels &n₀",
											By(
												gap,
												At(real_construction.OfNumAdd, n, d), // &(n₀ + d₀) = &n₀ + &d₀
												At(real_construction.AddSym, shifted, negRn),  // (&n₀ + &d₀) + -&n₀ = -&n₀ + (&n₀ + &d₀)
												At(real_construction.AddAssoc, negRn, rn, rd), // -&n₀ + (&n₀ + &d₀) = -&n₀ + &n₀ + &d₀
												At(real_construction.AddLeftInv, rn),          // -&n₀ + &n₀ = &0
												real_construction.AddLeftId,
											))
									})),
							))
						}))

					a.Show(
						"and being ±a natural is what being an integer means",
						By(differenceIsPlusMinus, At(IntegerIffPlusMinusNat, difference)))
				})

			return ctx.Theorem(headline,
				func(a *Argument, r, s Term, rIsInteger, sIsInteger Fact) {
					m, rIsPlusMinus := a.Obtain(
						"r is ±&m₀ for some natural m₀",
						"∃m:num. r = &m ∨ r = -&m",
						By(rIsInteger, IntegerIffPlusMinusNat))
					n, sIsPlusMinus := a.Obtain(
						"and s is ±&n₀ for some natural n₀",
						"∃n:num. s = &n ∨ s = -&n",
						By(sIsInteger, IntegerIffPlusMinusNat))

					rm := v.RealOfNum.Apply(m)   // &m₀
					rn := v.RealOfNum.Apply(n)   // &n₀
					sum := v.RealAdd.Apply(r, s) // r₀ + s₀

					a.Do(rIsPlusMinus.SplitDisj(
						LeftHolds(
							"r₀ = &m₀ — the first summand is a natural, and s₀'s sign decides sum or difference",
							Given(func(a *Argument, rIsNat Fact) {
								a.Do(sIsPlusMinus.SplitDisj(
									LeftHolds(
										"s₀ = &n₀ — like signs: the sum is the natural &(m₀ + n₀)",
										Given(func(a *Argument, sIsNat Fact) {
											a.Show(
												"&m₀ + &n₀ IS &(m₀ + n₀), which the ± characterization accepts on its first disjunct",
												By(
													rIsNat,
													sIsNat,
													At(real_construction.OfNumAdd, m, n), // &(m₀ + n₀) = &m₀ + &n₀
													At(IntegerIffPlusMinusNat, sum)))
										})),
									RightHolds(
										"s₀ = -&n₀ — unlike signs: the sum is the difference &m₀ - &n₀",
										Given(func(a *Argument, sIsNegNat Fact) {
											a.Show(
												"a difference of naturals is an integer, at (m₀, n₀)",
												By(Normalized, rIsNat, sIsNegNat, At(natDifferenceIsInteger, m, n))) // integer(&m₀ + -&n₀)
										})),
								))
							})),

						RightHolds(
							"r₀ = -&m₀ — the first summand is a negated natural, and the two sub-cases swap roles",
							Given(func(a *Argument, rIsNegNat Fact) {
								a.Do(sIsPlusMinus.SplitDisj(
									LeftHolds(
										"s₀ = &n₀ — unlike signs the other way round: the difference &n₀ - &m₀",
										Given(func(a *Argument, sIsNat Fact) {
											a.Show(
												"commuting the summands puts it in the shape the difference fact is stated in",
												By(
													rIsNegNat,
													sIsNat,
													At(natDifferenceIsInteger, n, m), // integer(&n₀ + -&m₀)
													At(real_construction.AddSym, v.RealNeg.Apply(rm), rn))) // -&m₀ + &n₀ = &n₀ + -&m₀
										})),
									RightHolds(
										"s₀ = -&n₀ — like signs again, both negative: the sum is -&(m₀ + n₀)",
										Given(func(a *Argument, sIsNegNat Fact) {
											a.Show(
												"the two minus signs come out together, leaving -&(m₀ + n₀)",
												By(
													rIsNegNat,
													sIsNegNat,
													At(real_ring.NegAdd, rm, rn),         // -(&m₀ + &n₀) = -&m₀ + -&n₀
													At(real_construction.OfNumAdd, m, n), // &(m₀ + n₀) = &m₀ + &n₀
													At(IntegerIffPlusMinusNat, sum)))
										})),
								))
							})),
					))
				})
		}),
})}

// ---------------------------------------------------------------------------
// `real_of_int` carries ℤ's operations and order to ℝ's
// ---------------------------------------------------------------------------
//
// `real_of_int` sends the integer a − b to the real &a − &b, so a bridge
// is a computation at representatives: take each integer to a class ⁅p⁆,
// let the definitions of the ℤ operation and of `real_of_int` act on the
// pair, and what is left is an identity of ℝ between differences of
// naturals, which ℝ's arithmetic reads through the embedding of ℕ.
//
// All of them are stated in ONE orientation, `real_of_int(<the ℤ
// operation>) = <the ℝ operation of the images>`, and the comparisons as
// `<the ℤ comparison> ⇔ <the ℝ comparison of the images>`.

// atRepresentatives is the computation every bridge runs: the ℤ side
// at classes, and `real_of_int` at the pairs it leaves.
var atRepresentatives = RuleSet(int_construction.AtClasses, Fwd(RealOfIntDef))

// OfNumBridge — the two `&`s agree: the integer &n is sent to the real
// &n. At its class (n, 0), the image is &n − &0.
var OfNumBridge = ofNumBridgeThm{family.Add(registry.ProofEntry{
	Name: "OfNumBridge",
	Key:  "prop_37449bb5e7f8370b",
	Build: family.Theorem("∀n:num. real_of_int(n) = &n",
		func(a *Argument) {
			a.Show(
				"the class of (n, 0) is sent to &n − &0",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// NegBridge — negating an integer negates its image: the pair swapped
// is sent to &b − &a, which is −(&a − &b).
var NegBridge = negBridgeThm{family.Add(registry.ProofEntry{
	Name: "NegBridge",
	Key:  "prop_d0f5e19673fe725d",
	Build: family.Theorem("∀x:int. real_of_int(int_neg(x)) = -real_of_int(x)",
		func(a *Argument) {
			a.Induct("x")
			a.Show(
				"the swapped pair is sent to &b − &a, which is −(&a − &b)",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// AddBridge — the image of a sum is the sum of the images:
// &(a + c) − &(b + d) is (&a − &b) + (&c − &d).
var AddBridge = addBridgeThm{family.Add(registry.ProofEntry{
	Name: "AddBridge",
	Key:  "prop_c190d9ea28e4b90c",
	Build: family.Theorem("∀x y:int. "+
		"    real_of_int(int_add(x, y)) = real_add(real_of_int(x), real_of_int(y))",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"the componentwise sum is sent to the sum of the two differences",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// MulBridge — the image of a product is the product of the images:
// &(ac + bd) − &(ad + bc) is (&a − &b)(&c − &d) multiplied out.
var MulBridge = mulBridgeThm{family.Add(registry.ProofEntry{
	Name: "MulBridge",
	Key:  "prop_ad59b3567ce07c64",
	Build: family.Theorem("∀x y:int. "+
		"    real_of_int(int_mul(x, y)) = real_mul(real_of_int(x), real_of_int(y))",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"the multiplied-out pair is sent to the product of the two differences",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// SubBridge — the image of a difference is the difference of the images.
// ℤ's difference is a sum with a negative, so it is the two bridges above
// at once.
var SubBridge = subBridgeThm{family.Add(registry.ProofEntry{
	Name: "SubBridge",
	Key:  "prop_6d80e15c8fad3994",
	Build: family.Theorem("∀x y:int. "+
		"    real_of_int(int_sub(x, y)) = real_sub(real_of_int(x), real_of_int(y))",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"the pair of x plus the swapped pair of y is sent to the difference of the images",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// RepresentativeInjective — integers with the same image are the same
// integer: two pairs agree in cross-sums exactly when their real
// differences agree.
//
// This is what lets an argument state something about ℤ, prove it about
// the images in ℝ, and read the result back.
var RepresentativeInjective = representativeInjectiveThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeInjective",
	Key:  "prop_9f155c9c70300e52",
	Build: family.Theorem("∀x y:int. x = y ⇔ real_of_int(x) = real_of_int(y)",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"a + d = c + b exactly when &a − &b = &c − &d",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// LessEqBridge — ℤ's order is ℝ's, read at the images: a + d ≤ c + b
// exactly when &a − &b ≤ &c − &d.
var LessEqBridge = lessEqBridgeThm{family.Add(registry.ProofEntry{
	Name: "LessEqBridge",
	Key:  "prop_aff27e6472e07076",
	Build: family.Theorem("∀x y:int. x ≤ y ⇔ real_of_int(x) ≤ real_of_int(y)",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"a + d ≤ c + b exactly when &a − &b ≤ &c − &d",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// LessThanBridge — and so is the strict order: a + d < c + b exactly
// when &a − &b < &c − &d.
var LessThanBridge = lessThanBridgeThm{family.Add(registry.ProofEntry{
	Name: "LessThanBridge",
	Key:  "prop_5fe43801c8ae91fd",
	Build: family.Theorem("∀x y:int. x < y ⇔ real_of_int(x) < real_of_int(y)",
		func(a *Argument) {
			a.Induct("x")
			a.Induct("y")
			a.Show(
				"a + d < c + b exactly when &a − &b < &c − &d",
				Simp(atRepresentatives),
				ByArith())
		}),
})}

// GreaterEqBridge — `≥` is `≤` read backwards on both sides.
var GreaterEqBridge = greaterEqBridgeThm{family.Add(registry.ProofEntry{
	Name: "GreaterEqBridge",
	Key:  "prop_a3dbac6d18b8c849",
	Build: family.Theorem("∀x y:int. x ≥ y ⇔ real_of_int(x) ≥ real_of_int(y)",
		func(a *Argument) {
			a.Show(
				"both are the bound read backwards, and the bounds agree",
				Simp(Fwd(int_construction.IntGeDef), Fwd(real_order_ring.RealGeDef), Fwd(LessEqBridge)),
				TrivialNormalized())
		}),
})}

// GreaterBridge — `>` is `<` read backwards on both sides.
var GreaterBridge = greaterBridgeThm{family.Add(registry.ProofEntry{
	Name: "GreaterBridge",
	Key:  "prop_e4b2c7518373b428",
	Build: family.Theorem("∀x y:int. x > y ⇔ real_of_int(x) > real_of_int(y)",
		func(a *Argument) {
			a.Show(
				"both are the strict order read backwards, and the strict orders agree",
				Simp(Fwd(int_construction.IntGtDef), Fwd(real_order_ring.RealGtDef), Fwd(LessThanBridge)),
				TrivialNormalized())
		}),
})}

// AbsBridge — the image of |x| is |real_of_int(x)|. Both absolute values
// are the same conditional on the sign, and the sign tests agree by
// LessEqBridge; each arm is then the image of x or of −x.
var AbsBridge = absBridgeThm{family.Add(registry.ProofEntry{
	Name: "AbsBridge",
	Key:  "prop_9d0a6876782c49c0",
	Build: family.Theorem("∀x:int. real_of_int(|x|) = |real_of_int(x)|",
		func(a *Argument) {
			a.Do(
				// ↦ real_of_int(COND(&0 ≤ x, x, -x)) = COND(&0 ≤ r, r, -r)
				// for r = real_of_int(x), the ℤ guard read in ℝ.
				Unfold(int_construction.IntAbsDef),
				Unfold(real_sgn_abs.RealAbsDef),
				Simp(Fwd(LessEqBridge), Fwd(OfNumBridge)),
				// The two conditionals share their guard; each arm is an
				// image, the negative one through NegBridge.
				CondRewrite(),
				Simp(Fwd(NegBridge)),
				TrivialNormalized(),
			)
		}),
})}

// MaxBridge — the image of the larger of two integers is the larger of
// their images: both are the same selection on the same comparison.
var MaxBridge = maxBridgeThm{family.Add(registry.ProofEntry{
	Name: "MaxBridge",
	Key:  "prop_ea2df5c851b11098",
	Build: family.Theorem("∀x y:int. real_of_int(max(x, y)) = max(real_of_int(x), real_of_int(y))",
		func(a *Argument) {
			a.Do(
				Unfold(int_construction.IntMaxDef),
				Unfold(real_sup_inf.RealMaxDef),
				Simp(Fwd(LessEqBridge)),
				CondRewrite(),
				TrivialNormalized(),
			)
		}),
})}

// MinBridge — the image of the smaller of two integers is the smaller of
// their images, MaxBridge's selection read off the other arm.
var MinBridge = minBridgeThm{family.Add(registry.ProofEntry{
	Name: "MinBridge",
	Key:  "prop_68e0ef04200866f6",
	Build: family.Theorem("∀x y:int. real_of_int(min(x, y)) = min(real_of_int(x), real_of_int(y))",
		func(a *Argument) {
			a.Do(
				Unfold(int_construction.IntMinDef),
				Unfold(real_sup_inf.RealMinDef),
				Simp(Fwd(LessEqBridge)),
				CondRewrite(),
				TrivialNormalized(),
			)
		}),
})}

// SgnBridge — the image of the sign is the sign of the image. Both signs
// are the same nested conditional on the strict comparisons with 0, the
// comparisons agree by LessThanBridge, and the three values cross by
// the numeral and negation bridges.
var SgnBridge = sgnBridgeThm{family.Add(registry.ProofEntry{
	Name: "SgnBridge",
	Key:  "prop_8e8f3b8f2d2953a1",
	Build: family.Theorem("∀x:int. real_of_int(sgn(x)) = sgn(real_of_int(x))",
		func(a *Argument) {
			a.Do(
				Unfold(int_construction.IntSgnDef),
				Unfold(real_sgn_abs.RealSgnDef),
				Simp(Fwd(LessThanBridge), Fwd(OfNumBridge)),
				CondRewrite(),
				Simp(Fwd(NegBridge), Fwd(OfNumBridge)),
				TrivialNormalized(),
			)
		}),
})}

// ---------------------------------------------------------------------------
// The image of `real_of_int` is the integers
// ---------------------------------------------------------------------------
//
// Every integer is a natural or the negative of one (int_embed's Image),
// so its image is ±&n, an integer; conversely an integer is ±&n, the
// image of ±n. `int_of_real` therefore undoes `real_of_int`, and a real
// comes back from the round trip exactly when it is an integer.

// RepresentativeIsPlusMinusNat — an image is a natural or the negation of
// one: the integer is ±n, and the bridges carry the sign and the numeral
// across.
var RepresentativeIsPlusMinusNat = representativeIsPlusMinusNatThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeIsPlusMinusNat",
	Key:  "prop_7c24ad0c705e2728",
	Build: family.Theorem("∀i:int. ∃n:num. real_of_int(i) = &n ∨ real_of_int(i) = -&n",
		func(a *Argument, i *Expr[Int]) {
			a.Show(
				"i is n or −n, and real_of_int carries each across",
				By(At(int_construction.Image, i), OfNumBridge, NegBridge))
		}),
})}

// RepresentativeIsInteger — an image is an integer.
var RepresentativeIsInteger = representativeIsIntegerThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeIsInteger",
	Key:  "prop_534ca9ae91f85a15",
	Build: family.Theorem("∀x:int. integer(real_of_int(x))",
		func(a *Argument) {
			a.Show(
				"an image is ±a natural, which is what being an integer means",
				By(RepresentativeIsPlusMinusNat, IntegerIffPlusMinusNat))
		}),
})}

// IntOfRealRetraction — `int_of_real` undoes `real_of_int`: the integer
// chosen for the image of x is one with the same image, and that is x.
var IntOfRealRetraction = intOfRealRetractionThm{family.Add(registry.ProofEntry{
	Name: "IntOfRealRetraction",
	Key:  "prop_aaaa58d2982f7fe7",
	Build: family.Theorem("∀x:int. int_of_real(real_of_int(x)) = x",
		func(a *Argument, x *Expr[Int]) {
			a.Do(Unfold(IntOfRealDef))
			_, sameImage := a.ObtainChosen(
				"some integer has the image of x — x itself — so the chosen one does",
				"∃y:int. real_of_int(y) = real_of_int(x)",
				a.Have(
					"x has its own image",
					"real_of_int(x) = real_of_int(x)",
					TrivialNormalized()))
			a.Show(
				"integers with one image are one integer",
				By(sameImage, RepresentativeInjective))
		}),
})}

// IntOfRealMembership — a real comes back from the round trip through ℤ
// exactly when it is an integer: an integer is ±&n, the image of ±n, so
// the choice finds an integer with that image; and whatever comes back is
// an image, hence an integer.
var IntOfRealMembership = intOfRealMembershipThm{family.Add(registry.ProofEntry{
	Name: "IntOfRealMembership",
	Key:  "prop_66eb14a4971e44db",
	Build: family.Theorem("∀r:real. integer(r) ⇔ real_of_int(int_of_real(r)) = r",
		func(a *Argument, r *Expr[Real]) {
			a.Iff()
			a.Forward(
				"an integer is the image of ±n, so the chosen integer has it as its image",
				func(a *Argument, integral Fact) {
					a.Have(
						"r is the image of some integer",
						"∃y:int. real_of_int(y) = r",
						By(integral, IntegerIffPlusMinusNat, OfNumBridge, NegBridge))
					a.Show(
						"so the integer chosen for r has image r",
						Unfold(IntOfRealDef))
				})
			a.Backward(
				"what comes back is an image, and an image is an integer",
				func(a *Argument, roundTrip Fact) {
					a.Show(
						"r is the image of int_of_real(r)",
						By(roundTrip, RepresentativeIsInteger))
				})
		}),
})}
