// fractions.go — a rational as an integer fraction: a native integer over a
// positive natural, and a common positive denominator for finitely many
// rationals.

package rational

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalIntegerFraction — a rational is a native integer divided by a
// positive natural. A signed natural denominator supplies the magnitude, and
// its sign moves into the numerator.
var RationalIntegerFraction = rationalIntegerFractionThm{family.Add(registry.ProofEntry{
	Name: "RationalIntegerFraction",
	Key:  "prop_b2620f22e2cf07c",
	Build: family.Theorem(Statement{
		Binders: "∀r:real.",
		Hypotheses: []string{
			"rational(r)",
		},
		Conclusion: "∃a:int. ∃d:num. 0 < d ∧ r = real_of_int(a) / real_of_num(d)",
	}, func(a *Argument, r *Expr[Real], _ Fact) {
		m, n, fraction := a.Obtain2As[Real, Real](
			"write the rational as a quotient of real integers",
			"∃m n:real. integer(m) ∧ integer(n) ∧ n ≠ real_of_num(0) ∧ r = m / n",
			Unfold(RationalDef))
		d, signed := a.ObtainAs[Nat](
			"write the denominator as a signed natural",
			"∃d:num. n = real_of_num(d) ∨ n = -real_of_num(d)",
			By(fraction, real_int.IntegerIffPlusMinusNat.At(n)))
		positive := a.Have(
			"the nonzero denominator has positive magnitude",
			"0 < d",
			Derive(func(b *Argument) {
				b.Cases(b.Term("d = 0"))
				b.When(
					"zero magnitude would make the denominator vanish",
					func(c *Argument, zero Fact) {
						c.Show(
							"the zero magnitude is impossible",
							ByArith(zero, fraction, signed))
					})
				b.Otherwise(
					"a nonzero natural is positive",
					func(c *Argument, nonzero Fact) {
						c.Show(
							"the magnitude is positive",
							ByArith(nonzero))
					})
			}))
		a.Show(
			"choose the numerator according to the denominator's sign",
			signed.SplitDisj(
				LeftHolds(
					"a positive denominator keeps the numerator",
					Given(func(b *Argument, denominator Fact) {
						b.Take(b.TermAs[Int]("int_of_real(m)"))
						b.Take(d)
						b.Show(
							"the integer representative gives the required fraction",
							By(Normalized, positive, denominator, fraction, At(real_int.IntOfRealMembership, m)))
					})),
				RightHolds(
					"a negative denominator negates the numerator",
					Given(func(b *Argument, denominator Fact) {
						b.Take(b.TermAs[Int]("int_of_real(-m)"))
						b.Take(d)
						b.Show(
							"the denominator magnitude is positive and the quotient is unchanged",
							SplitConj(
								Case(
									"the magnitude stays positive",
									By(positive)),
								Case(
									"transfer the denominator's minus sign into the numerator",
									CalcEq(
										Leg(
											b.Term("m / n"),
											"the original integer quotient",
											By(fraction)),
										Leg(
											b.Term("-m / real_of_num(d)"),
											"move the minus sign",
											CalcEq(
												Leg(
													b.Term("m / (-real_of_num(d))"),
													"substitute the signed denominator",
													By(Normalized, denominator)),
												FinalLeg(
													"inverse and multiplication preserve the sign transfer",
													Simp(
														Fwd(real_field.RealDivDef),
														Fwd(field.InvNeg.Read(real_field.Field)),
														Fwd(real_ring.MulLeftNeg),
														Fwd(real_ring.MulRightNeg)),
													Basic()))),
										FinalLeg(
											"replace the negated integer by its native representative",
											By(
												Normalized,
												fraction,
												real_int.IntegerClosedUnderNeg.At(m),
												At(real_int.IntOfRealMembership, b.TermAs[Real]("-m"))))))))
					}))))
	}),
})}

// RationalCommonDenominator — a finite set of rationals has a common positive
// denominator. On inserting a rational, multiply the previous common
// denominator by its positive denominator and scale the integer numerators
// accordingly.
var RationalCommonDenominator = rationalCommonDenominatorThm{family.Add(registry.ProofEntry{
	Name: "RationalCommonDenominator",
	Key:  "prop_66d397e7c43327f9",
	Build: family.Theorem(Statement{
		Binders: "∀E:set(real).",
		Hypotheses: []string{
			"finite(E)",
			"∀r:real. r ∈ E ⇒ rational(r)",
		},
		Conclusion: "∃d:num. 0 < d ∧ (∀r:real. r ∈ E ⇒ ∃z:int. real_of_num(d) * r = real_of_int(z))",
	}, func(a *Argument) {
		a.Show(
			"finite induction carries a common denominator through insertion",
			ByInduction(finite_set.FiniteInductFreshOn,
				Case(
					"one clears the empty set",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Nat]("1"))
						b.Show(
							"one is positive and there are no elements to clear",
							SplitConj(
								Case(
									"one is positive",
									ByArith()),
								Case(
									"the empty set has no elements",
									By(set_basic.NotInEmpty))))
					})),
				Case(
					"multiply the old denominator by the inserted point's denominator",
					Derive(func(b *Argument) {
						x := b.FixAs[Real]("x")
						t := b.FixAs[Set[Real]]("t")
						data := b.Assume()
						parts := b.Conjuncts(
							data,
							"the old set has a common denominator",
							"the point is new",
							"the old set is finite",
							"the inserted point is rational",
							"the old points are rational")
						d, old := b.UnpackAs[Nat](parts[0], "d")
						numerator, e, fraction := b.Obtain2As[Int, Nat](
							"choose a positive denominator for the new rational",
							"∃a:int. ∃e:num. 0 < e ∧ x = real_of_int(a) / real_of_num(e)",
							By(parts[3], At(RationalIntegerFraction, x)))
						scaled := b.Have(
							"clear the new rational's positive denominator",
							"x * real_of_num(e) = real_of_int(a)",
							By(
								fraction,
								real_order_ring.OfNumLessThan.At(b.TermAs[Nat]("0"), e),
								real_order_field.EqDivMulLeft.At(
									x, b.TermAs[Real]("real_of_int(a)"), b.TermAs[Real]("real_of_num(e)"))))
						b.Take(b.TermAs[Nat]("d * e"))
						b.Show(
							"the product clears the enlarged set",
							SplitConj(
								Case(
									"the product of the two positive denominators is positive",
									Derive(func(c *Argument) {
										oldParts := c.Conjuncts(
											old,
											"the old denominator is positive",
											"the old multiples are integers")
										newParts := c.Conjuncts(
											fraction,
											"the new denominator is positive",
											"the fraction represents the new point")
										c.Show(
											"multiplication preserves positivity",
											ByArith(oldParts[0], newParts[0], nat_order.LessThanMulCancel.At(d, c.TermAs[Nat]("0"), e)))
									})),
								Case(
									"scale the integer witness for each element",
									Derive(func(c *Argument) {
										r := c.FixAs[Real]("r")
										inInsert := c.Assume()
										c.Cases(c.Term("r = x"))
										c.When(
											"the inserted point uses the old denominator as its scale",
											func(f *Argument, equal Fact) {
												f.Take(f.TermAs[Int]("&d * a"))
												f.Show(
													"the product denominator gives the scaled native numerator",
													CalcEq(
														Leg(
															f.Term("real_of_num(d) * (x * real_of_num(e))"),
															"substitute the inserted point and regroup",
															Simp(Fwd(real_construction.OfNumMul)),
															equal.Rw(),
															ByArith()),
														Leg(
															f.Term("real_of_num(d) * real_of_int(a)"),
															"use its cleared denominator",
															By(Normalized, scaled)),
														FinalLeg(
															"read the product as a native integer",
															By(Normalized, real_int.OfNumBridge.At(d), real_int.MulBridge.At(f.TermAs[Int]("d"), numerator)))))
											})
										c.Otherwise(
											"an old point uses the new denominator as its scale",
											func(f *Argument, different Fact) {
												inOld := f.Have(
													"a point distinct from the inserted point lies in the old set",
													"r ∈ t",
													By(different, inInsert, set_basic.InInsert.At(t, x, r)))
												z, oldInteger := f.ObtainAs[Int](
													"take the previous integer witness",
													"∃z:int. real_of_num(d) * r = real_of_int(z)",
													By(inOld, old))
												f.Take(f.TermAs[Int]("&e * z"))
												f.Show(
													"scaling the old integer witness clears the larger denominator",
													CalcEq(
														Leg(
															f.Term("real_of_num(e) * (real_of_num(d) * r)"),
															"regroup the product denominator",
															Simp(Fwd(real_construction.OfNumMul)),
															ByArith()),
														Leg(
															f.Term("real_of_num(e) * real_of_int(z)"),
															"use the previous integer witness",
															By(Normalized, oldInteger)),
														FinalLeg(
															"read the scaled witness as a native integer",
															By(Normalized, real_int.OfNumBridge.At(e), real_int.MulBridge.At(f.TermAs[Int]("e"), z)))))
											})
									}))))
					}))))
	}),
})}
