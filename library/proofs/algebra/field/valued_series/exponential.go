// exponential.go — the terms of the exponential and logarithm series in a
// field of characteristic zero: the convolution of exponential terms, and each
// term a rational multiple of a power.

package valued_series

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ExponentialConvolution — in a field of characteristic zero the n-th
// coefficient of the Cauchy product of the exponential series at x and at y
// is the n-th term of the exponential series at x + y: by the binomial
// theorem (x + y)ⁿ/n! is the sum of C(n, i)xⁱyⁿ⁻ⁱ/n!, and C(n, i)/n! is
// 1/(i!(n − i)!), the factorials being nonzero in characteristic zero.
var ExponentialConvolution = exponentialConvolutionThm{family.Add(registry.ProofEntry{
	Name: "ExponentialConvolution",
	Key:  "prop_30cea77650ea4727",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀x y:complex. ∀n:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"x ∈ L.carrier",
			"y ∈ L.carrier",
		},
		Conclusion: "field_partial_sum(L, " +
			"    λi:num. L.mul(adic_exponential(L, x, i), adic_exponential(L, y, n - i)), " +
			"    n) = " +
			"adic_exponential(L, L.add(x, y), n)",
		Abbrev: Abbrev{
			{Name: "numeral", Text: "λm:num. monoid_pow(L.add, L.zero, L.one, m)"},
			{Name: "binomialTerm", Text: "λj:num. " +
				"    L.mul(L.mul(«numeral»(binomial(n, j)), monoid_pow(L.mul, L.one, x, j)), " +
				"        monoid_pow(L.mul, L.one, y, n - j))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		x, y *Expr[Complex],
		n *Expr[Nat],
		charZero, xIn, yIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		positive := a.Unfolded(charZero, ring.CharacteristicZeroDef)
		expansion := a.Have(
			"the binomial theorem expands (x + y)ⁿ",
			"monoid_pow(L.mul, L.one, L.add(x, y), n) = field_partial_sum(L, «binomialTerm», n)",
			Simp(Fwd(field.FieldPartialSumDef)),
			By(
				xIn,
				yIn,
				ring.BinomialTheoremCommuting.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, y, n),
				comm_ring.MulCommOn.Read(fieldRing).AsFact().At(x, y),
				num_segment.Below.At(n)))
		termwise := a.Have(
			"each product of terms is the binomial term over n!",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "L.mul(adic_exponential(L, x, i), adic_exponential(L, y, n - i)) = " +
					"L.mul(«binomialTerm»(i), L.inv(«numeral»(factorial(n))))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				within := b.Assume()
				factor := b.Have(
					"n! is i!(n − i)! times the binomial coefficient",
					"«numeral»(factorial(n)) = "+
						"L.mul(L.mul(«numeral»(factorial(i)), «numeral»(factorial(n - i))), «numeral»(binomial(n, i)))",
					By(within, binomial.FactorialFormula.At(n, i), comm_ring.AddPowMulOn.Read(fieldRing)))
				nonzero := b.Have(
					"the three factors are positive integers, nonzero in characteristic zero",
					"«numeral»(factorial(i)) ≠ L.zero ∧ "+
						"«numeral»(factorial(n - i)) ≠ L.zero ∧ "+
						"«numeral»(binomial(n, i)) ≠ L.zero",
					ByArith(
						positive.At(b.TermAs[Nat]("factorial(i)")),
						positive.At(b.TermAs[Nat]("factorial(n - i)")),
						positive.At(b.TermAs[Nat]("binomial(n, i)")),
						within,
						nat_arith.FactorialNonzero.At(i),
						nat_arith.FactorialNonzero.At(b.TermAs[Nat]("n - i")),
						binomial.EqZero.At(n, i)))
				b.Show(
					"cleared of denominators the two sides agree",
					Simp(Fwd(AdicExponentialDef), Fwd(characteristic_zero.IntegerMapOfNum.Read(fieldRing))),
					factor.Rw(),
					ByArith(L, xIn, yIn, nonzero))
			}))
		convolution := a.Have(
			"so the coefficient is the sum of the binomial terms over n!",
			"field_partial_sum(L, "+
				"    λi:num. L.mul(adic_exponential(L, x, i), adic_exponential(L, y, n - i)), "+
				"    n) = "+
				"field_partial_sum(L, λi:num. L.mul(«binomialTerm»(i), L.inv(«numeral»(factorial(n)))), n)",
			Simp(Fwd(field.FieldPartialSumDef)),
			By(termwise, finite_sum.ModuleSumCongruence))
		a.Do(convolution.Rw())
		factorialNonzero := a.Have(
			"n! is nonzero in characteristic zero",
			"«numeral»(factorial(n)) ≠ L.zero",
			ByArith(positive.At(a.TermAs[Nat]("factorial(n)")), nat_arith.FactorialNonzero.At(n)))
		termsIn := a.Have(
			"every binomial term lies in L",
			"∀i:num. «binomialTerm»(i) ∈ L.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"a product of powers and a numeral",
					By(
						L,
						xIn,
						yIn,
						comm_ring.MulIn.Read(fieldRing),
						comm_ring.OneIn.Read(fieldRing),
						ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)),
						comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(fieldRing))))
			}))
		inverse := a.TermAs[Complex]("L.inv(«numeral»(factorial(n)))")
		pulled := a.Have(
			"1/n! passes out of the sum",
			"L.mul(field_partial_sum(L, «binomialTerm», n), L.inv(«numeral»(factorial(n)))) = "+
				"field_partial_sum(L, λi:num. L.mul(«binomialTerm»(i), L.inv(«numeral»(factorial(n)))), n)",
			Simp(Fwd(field.FieldPartialSumDef)),
			By(
				termsIn,
				ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
					a.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
					inverse,
					a.TermAs[Fun[Nat, Complex]]("«binomialTerm»")),
				field.InvIn.Read(L).AsFact().At(a.TermAs[Complex]("«numeral»(factorial(n))")),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(fieldRing)),
				comm_ring.OneIn.Read(fieldRing),
				num_segment.FiniteBelow.At(n)))
		a.Show(
			"which is (x + y)ⁿ/n!",
			Simp(Fwd(AdicExponentialDef), Fwd(characteristic_zero.IntegerMapOfNum.Read(fieldRing))),
			ByArith(L, factorialNonzero, pulled, expansion, xIn, yIn))
	}),
})}

// ExponentialTermRational — in a field of characteristic zero the term xⁱ/i!
// of the exponential series, taken as 0 at i = 0, is the image of the
// rational 1/i! times xⁱ: the image of 1/i! is the inverse of the integer
// i!, and at 0 the coefficient is the image of 0.
var ExponentialTermRational = exponentialTermRationalThm{family.Add(registry.ProofEntry{
	Name: "ExponentialTermRational",
	Key:  "prop_df13c27f9334cab",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀x:complex. ∀i:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"x ∈ L.carrier",
		},
		Conclusion: "COND(i = 0, L.zero, adic_exponential(L, x, i)) = " +
			"L.mul(rational_map(L, series_exp_tail(i)), monoid_pow(L.mul, L.one, x, i))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		x *Expr[Complex],
		i *Expr[Nat],
		charZero, xIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		power := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, i)
		factorial := a.TermAs[Int]("&factorial(i)")
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"at 0 both sides are 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"the coefficient at 0 is the image of the rational 0",
					ByArith(
						L,
						charZero,
						zero,
						xIn,
						formal_composition.SeriesExpTailDef.At(i),
						rational_image.RationalMapZeroOne.Read(L),
						power))
			})
		a.Otherwise(
			"a later term is xⁱ/i!",
			func(b *Argument, nonzero Fact) {
				value := b.Have(
					"the coefficient is the inverse of i!",
					"rational_map(L, series_exp_tail(i)) = L.inv(integer_map(field_ring(L), &factorial(i)))",
					ByArith(
						L,
						charZero,
						nonzero,
						formal_composition.SeriesExpTailDef.At(i),
						rational_image.RationalMapFraction.Read(L).At(
							b.TermAs[Int]("int_of_num(1)"), b.TermAs[Nat]("factorial(i)")),
						real_int.OfNumBridge.At(b.TermAs[Nat]("1")),
						characteristic_zero.IntegerMapHom.Read(fieldRing),
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(factorial),
						field.InvIn.Read(L).AsFact().At(b.TermAs[Complex]("integer_map(field_ring(L), &factorial(i))")),
						nat_arith.FactorialNonzero.At(i)))
				b.Show(
					"and xⁱ/i! is xⁱ times that inverse",
					value.Rw(),
					Simp(Fwd(AdicExponentialDef)),
					ByArith(L, xIn, power, characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(factorial)))
			})
	}),
})}

// LogarithmTermRational — in a field of characteristic zero the term of
// degree i of the logarithm series at 1 + w is the image of the rational
// (−1)ⁱ⁺¹/i times wⁱ: the image is the sign times the inverse of i, the term
// is wⁱ over the sign times i, and the sign squares to 1. At 0 both are 0.
var LogarithmTermRational = logarithmTermRationalThm{family.Add(registry.ProofEntry{
	Name: "LogarithmTermRational",
	Key:  "prop_b59e8ba0e42a99c9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀w:complex. ∀i:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"w ∈ L.carrier",
		},
		Conclusion: "adic_logarithm(L, L.add(L.one, w), i) = " +
			"L.mul(rational_map(L, series_log_tail(i)), monoid_pow(L.mul, L.one, w, i))",
		Abbrev: Abbrev{
			{Name: "sign", Text: "integer_map(field_ring(L), (-int_of_num(1)) ^ suc(i))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		w *Expr[Complex],
		i *Expr[Nat],
		charZero, wIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		power := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(w, i)
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"at 0 both sides are 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"the term at 0 is 0, and the coefficient at 0 is the image of the rational 0",
					Simp(Fwd(AdicLogarithmDef)),
					ByArith(
						L,
						charZero,
						zero,
						wIn,
						formal_composition.SeriesLogTailDef.At(i),
						rational_image.RationalMapZeroOne.Read(L),
						power))
			})
		a.Otherwise(
			"a later term is wⁱ over (−1)ⁱ⁺¹·i",
			func(b *Argument, nonzero Fact) {
				sign := b.TermAs[Int]("(-int_of_num(1)) ^ suc(i)")
				signIn := characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(sign)
				count := characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&i"))
				shift := b.Have(
					"(1 + w) − 1 is w",
					"L.sub(L.add(L.one, w), L.one) = w",
					ByArith(L, wIn, comm_ring.OneIn.Read(fieldRing)))
				signReal := b.Have(
					"the real sign (−1)ⁱ⁺¹ is the integer one",
					"real_of_int((-int_of_num(1)) ^ suc(i)) = (-&1) ^ suc(i)",
					By(
						real_int.PowBridge.At(b.TermAs[Int]("-int_of_num(1)"), b.TermAs[Nat]("suc(i)")),
						real_int.NegBridge.At(b.TermAs[Int]("int_of_num(1)")),
						real_int.OfNumBridge.At(b.TermAs[Nat]("1"))))
				value := b.Have(
					"so the coefficient is the sign times the inverse of i",
					"rational_map(L, series_log_tail(i)) = L.mul(«sign», L.inv(integer_map(field_ring(L), &i)))",
					Simp(Fwd(formal_composition.SeriesLogTailDef)),
					signReal.RwRev(),
					ByArith(L, charZero, nonzero, rational_image.RationalMapFraction.Read(L).At(sign, i)))
				signSquare := b.Have(
					"the sign (−1)ⁱ⁺¹ is 1 or −1, so it squares to 1",
					"(-int_of_num(1)) ^ suc(i) * (-int_of_num(1)) ^ suc(i) = int_of_num(1)",
					ByArith(int_pow.NegOnePowValues.At(b.TermAs[Nat]("suc(i)"))))
				square := b.Have(
					"and so does its image",
					"L.mul(«sign», «sign») = L.one",
					By(signSquare, characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef))
				unit := b.Have(
					"so it is not zero",
					"«sign» ≠ L.zero",
					ByArith(L, square, signIn))
				divisor := b.Have(
					"the divisor is the sign times i",
					"integer_map(field_ring(L), (-int_of_num(1)) ^ suc(i) * int_of_num(i)) = "+
						"L.mul(«sign», integer_map(field_ring(L), int_of_num(i)))",
					By(characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef))
				b.Show(
					"dividing wⁱ by the sign is multiplying it by the sign",
					Simp(Fwd(AdicLogarithmDef)),
					shift.Rw(),
					divisor.Rw(),
					value.Rw(),
					ByArith(
						L,
						charZero,
						nonzero,
						unit,
						wIn,
						Scaled(
							b.TermAs[Complex]("L.mul(L.mul(monoid_pow(L.mul, L.one, w, i), L.inv(«sign»)), "+
								"    L.inv(integer_map(field_ring(L), &i)))"),
							square),
						characteristic_zero.IntegerMapPositiveNonzero.Read(fieldRing).At(i),
						count,
						signIn,
						power))
			})
	}),
})}
