// simple_pole.go — a simple pole at one over a characteristic-zero domain:
// substituting Tᵈ keeps it, and a substitution b(Tᵈ) = a(T)ᵈ between two
// series with one forces d = 1.

package formal_series

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SimplePoleSubstitute — substituting Tᵈ, d positive, into a series with a
// simple pole at one over a characteristic-zero domain gives a series with a
// simple pole at one. Substitution is multiplicative and takes 1 − T to
// 1 − Tᵈ (SeriesSubstituteMul, SeriesSubstituteLinearFactor), so
// (1 − T)·Q·b = P becomes (1 − Tᵈ)·Q(Tᵈ)·b(Tᵈ) = P(Tᵈ); 1 − Tᵈ is 1 − T times
// the geometric sum S (GeometricFactorization), so P(Tᵈ) and S·Q(Tᵈ) witness
// the pole. Substitution keeps polynomials, their values at one and their
// constant coefficients (SeriesSubstitutePolynomial, SeriesSubstituteAtMultiple);
// S starts with one and takes the value d·1 at one, so S·Q(Tᵈ) starts with Q(0)
// (PolynomialMulAtZero) and takes the value (d·1)·Q(1) at one, which is not
// zero: d·1 is not zero in characteristic zero, Q(1) is not, and R has no zero
// divisors.
var SimplePoleSubstitute = simplePoleSubstituteThm{family.Add(registry.ProofEntry{
	Name: "SimplePoleSubstitute",
	Key:  "prop_7b4445fd7691d130",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀b:(num → A). ∀d:num.",
		Hypotheses: []string{
			"characteristic_zero(R)",
			"∀n:num. b(n) ∈ R.carrier",
			"0 < d",
			"series_simple_pole_one(R, b)",
		},
		Conclusion: "series_simple_pole_one(R, series_substitute(R, b, d))",
	}, func(
		arg *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		b *Arrow[Nat, A],
		d *Expr[Nat],
		characteristicZero, coefficients, positive, pole Fact,
	) {
		domainRing := integral_domain.Ring.Read(domain)
		R := arg.TermAs[RingOps[A]]("R")
		P, Q, fraction := arg.Unpack2As[Fun[Nat, A], Fun[Nat, A]](
			arg.Unfolded(pole, SeriesSimplePoleDef), "P", "Q")
		parts := arg.Conjuncts(
			fraction,
			"P is a polynomial over R",
			"so is Q",
			"Q starts with a nonzero coefficient",
			"P is nonzero at one",
			"so is Q",
			"and (1 − T)·Q·b is P")
		polynomialP, polynomialQ, startQ, nonzeroP, nonzeroQ, cleared :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
		one, origin := arg.TermAs[A]("R.one"), arg.TermAs[Nat]("0")
		linear := arg.TermAs[Fun[Nat, A]]("«1−T»")
		S, Sdef := arg.LetAs[Fun[Nat, A]]("S", "«1+…+Tᵈ⁻¹»(d)")
		dilatedQ := arg.TermAs[Fun[Nat, A]]("series_substitute(R, Q, d)")
		geometric := arg.Simplified(
			GroupPremises(positive, polynomial_evaluation.GeometricFactorization.Read(domainRing).At(d)),
			Rev(Sdef))
		kept := arg.Have(
			"P(Tᵈ) and Q(Tᵈ) are polynomials over R with the values of P and Q at one",
			"polynomial_over(R.carrier, series_substitute(R, P, d)) ∧ "+
				"polynomial_eval(series_substitute(R, P, d), R.one) = polynomial_eval(P, R.one) ∧ "+
				"polynomial_over(R.carrier, series_substitute(R, Q, d)) ∧ "+
				"polynomial_eval(series_substitute(R, Q, d), R.one) = polynomial_eval(Q, R.one)",
			By(
				positive,
				polynomialP,
				polynomialQ,
				SeriesSubstitutePolynomial.Read(domainRing).At(P, d),
				SeriesSubstitutePolynomial.Read(domainRing).At(Q, d)))
		sequences := arg.Have(
			"the coefficients of 1 − T, S, Q, (1 − T)·Q and Q(Tᵈ) lie in R",
			"∀i:num. "+
				"    «1−T»(i) ∈ R.carrier ∧ "+
				"    S(i) ∈ R.carrier ∧ "+
				"    Q(i) ∈ R.carrier ∧ "+
				"    polynomial_mul(«1−T», Q, i) ∈ R.carrier ∧ "+
				"    series_substitute(R, Q, d, i) ∈ R.carrier",
			By(
				geometric,
				polynomialQ,
				kept,
				polynomial.PolynomialMulOver.Read(domainRing).At(linear, Q),
				polynomial.PolynomialOverDef))
		carried := arg.Have(
			"substitution is multiplicative and takes 1 − T to 1 − Tᵈ, "+
				"so it carries (1 − T)·Q·b = P to (1 − Tᵈ)·Q(Tᵈ)·b(Tᵈ) = P(Tᵈ)",
			"polynomial_mul(polynomial_mul(«1−Tᵈ»(d), series_substitute(R, Q, d)), "+
				"    series_substitute(R, b, d)) = "+
				"series_substitute(R, P, d)",
			By(
				positive,
				cleared,
				coefficients,
				sequences,
				SeriesSubstituteLinearFactor.Read(domainRing).At(d),
				SeriesSubstituteMul.Read(domainRing).At(arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−T», Q)"), b, d),
				SeriesSubstituteMul.Read(domainRing).At(linear, Q, d)))
		start := arg.Have(
			"S starts with one",
			"S(0) = R.one",
			Sdef.Rw(),
			By(positive))
		constant := arg.Have(
			"S·Q(Tᵈ) starts with S(0)·Q(0), which is Q(0)",
			"polynomial_mul(S, series_substitute(R, Q, d), 0) = Q(0)",
			CalcEq(
				Leg(
					arg.TermAs[A]("S(0) * series_substitute(R, Q, d, 0)"),
					"the constant coefficient of a product is the product of the constant coefficients",
					By(sequences, polynomial.PolynomialMulAtZero.Read(domainRing).At(S, dilatedQ))),
				Leg(
					arg.TermAs[A]("R.one * Q(0)"),
					"S starts with one, and substitution keeps the coefficient at 0 = d·0",
					By(
						Normalized,
						positive,
						start,
						nat_arith.MulZero.At(d),
						SeriesSubstituteAtMultiple.At(R, Q, d, origin))),
				FinalLeg(
					"one is the identity of the product",
					ByArith(domainRing, sequences.At(origin)))))
		denominator := arg.Have(
			"S·Q(Tᵈ) is a polynomial over R taking at one d·1 times the value of Q",
			"polynomial_over(R.carrier, polynomial_mul(S, series_substitute(R, Q, d))) ∧ "+
				"polynomial_eval(polynomial_mul(S, series_substitute(R, Q, d)), R.one) = "+
				"«numeral»(d) * polynomial_eval(Q, R.one)",
			By(
				kept,
				positive,
				geometric,
				comm_ring.OneIn.Read(domainRing),
				polynomial.PolynomialMulOver.Read(domainRing).At(S, dilatedQ),
				polynomial_evaluation.EvalMul.Read(domainRing).AsFact().At(S, dilatedQ, one)))
		identity := arg.Have(
			"so (1 − T)·(S·Q(Tᵈ))·b(Tᵈ) is P(Tᵈ)",
			"polynomial_mul(polynomial_mul(«1−T», polynomial_mul(S, series_substitute(R, Q, d))), "+
				"    series_substitute(R, b, d)) = "+
				"series_substitute(R, P, d)",
			CalcEq(
				Leg(
					arg.TermAs[Fun[Nat, A]](
						"polynomial_mul(polynomial_mul(polynomial_mul(«1−T», S), series_substitute(R, Q, d)), "+
							"    series_substitute(R, b, d))"),
					"the product associates",
					By(sequences, polynomial.PolynomialMulAssoc.Read(domainRing).At(linear, S, dilatedQ))),
				Leg(
					arg.TermAs[Fun[Nat, A]](
						"polynomial_mul(polynomial_mul(«1−Tᵈ»(d), series_substitute(R, Q, d)), "+
							"    series_substitute(R, b, d))"),
					"(1 − T)·S is 1 − Tᵈ",
					By(positive, geometric)),
				FinalLeg(
					"which the carried equation turns into P(Tᵈ)",
					By(carried))))
		value := arg.Have(
			"d·1 times the nonzero value of Q at one is nonzero",
			"«numeral»(d) * polynomial_eval(Q, R.one) ≠ R.zero",
			By(
				positive,
				polynomialQ,
				nonzeroQ,
				characteristicZero,
				ring.CharacteristicZeroDef.At(R),
				comm_ring.OneIn.Read(domainRing),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(domainRing)).AsFact().At(one, d),
				polynomial_evaluation.EvalIn.Read(domainRing).AsFact().At(Q, one),
				integral_domain.NoZeroDivisors.Read(domain).AsFact().At(
					arg.TermAs[A]("«numeral»(d)"), arg.TermAs[A]("polynomial_eval(Q, R.one)"))))
		arg.Do(Simp(Fwd(SeriesSimplePoleDef)))
		arg.Take(arg.TermAs[Fun[Nat, A]]("series_substitute(R, P, d)"))
		arg.Take(arg.TermAs[Fun[Nat, A]]("polynomial_mul(S, series_substitute(R, Q, d))"))
		arg.Show(
			"P(Tᵈ) and S·Q(Tᵈ) witness the simple pole",
			By(Normalized, startQ, nonzeroP, kept, constant, denominator, identity, value))
	}),
})}

// SimplePolePowerSubstitution — when substituting Tᵈ into one series with a
// simple pole at one over a characteristic-zero domain gives the dth power of
// another series with a simple pole at one, d is one: a(T)ᵈ has a pole of
// order d at one and b(Tᵈ) a simple one, so the two agree only at d = 1.
// Of the pole data, (1 − T)·Q₁·a = P₁ and (1 − T)·Q₂·b = P₂, the proof
// reads the two cleared equations, that P₁, Q₁, P₂ and Q₂ are polynomials
// over R, and that P₁(1) and Q₂(1) are not zero. Suppose d > 1. Raising the
// first cleared equation to the dth power and substituting Tᵈ into the
// second, where 1 − Tᵈ is 1 − T times the geometric sum S
// (GeometricFactorization), and eliminating the common power of a, in the
// commutative monoid the sequences over R form under convolution, leaves a
// polynomial identity with the linear factor 1 − T on both sides. Cancel it
// in the polynomials over R, an integral domain, and evaluate at one: the
// left side vanishes with the remaining power ((1 − T)·Q₁)ᵈ⁻¹ of a's
// denominator, while the right side is S(1) = d·1 times Q₂(1) times P₁(1)ᵈ,
// and none of the three factors is zero: d·1 by characteristic zero, the
// values by the pole data, and R has no zero divisors.
var SimplePolePowerSubstitution = simplePolePowerSubstitutionThm{family.Add(registry.ProofEntry{
	Name: "SimplePolePowerSubstitution",
	Key:  "prop_bb850c4898a69f05",
	Build: integral_domain.IntegralDomainOn.Law(Statement{
		Binders: "∀a b:(num → A). ∀d:num.",
		Hypotheses: []string{
			"characteristic_zero(R)",
			"∀n:num. a(n) ∈ R.carrier ∧ b(n) ∈ R.carrier",
			"0 < d",
			"series_simple_pole_one(R, a)",
			"series_simple_pole_one(R, b)",
			"series_substitute(R, b, d) = polynomial_pow(a, d)",
		},
		Conclusion: "d = 1",
	}, func(
		arg *Argument,
		domain integral_domain.IntegralDomainFact[on.R],
		a, b *Arrow[Nat, A],
		d *Expr[Nat],
		characteristicZero, coefficients, positive, poleA, poleB, substitution Fact,
	) {
		different := arg.SupposeNot()
		degree := arg.Have(
			"a different positive degree is greater than one",
			"1 < d ∧ 0 < d - 1 ∧ suc(d - 1) = d",
			ByArith(different, positive))
		P1, Q1, fractionA := arg.Unpack2As[Fun[Nat, A], Fun[Nat, A]](
			arg.Unfolded(poleA, SeriesSimplePoleDef), "P₁", "Q₁")
		P2, Q2, fractionB := arg.Unpack2As[Fun[Nat, A], Fun[Nat, A]](
			arg.Unfolded(poleB, SeriesSimplePoleDef), "P₂", "Q₂")
		domainRing := integral_domain.Ring.Read(domain)
		R := arg.TermAs[RingOps[A]]("R")
		one, predecessor := arg.TermAs[A]("R.one"), arg.TermAs[Nat]("d - 1")
		first := arg.TermAs[Nat]("1")
		linear := arg.TermAs[Fun[Nat, A]]("«1−T»")
		S, Sdef := arg.LetAs[Fun[Nat, A]]("S", "«1+…+Tᵈ⁻¹»(d)")
		geometric := arg.Simplified(
			GroupPremises(positive, polynomial_evaluation.GeometricFactorization.Read(domainRing).At(d)),
			Rev(Sdef))
		partsA := arg.Conjuncts(
			fractionA,
			"P₁ is a polynomial over R",
			"so is Q₁",
			"Q₁ starts with a nonzero coefficient",
			"P₁ is nonzero at one",
			"so is Q₁",
			"and (1 − T)·Q₁·a is P₁")
		polynomialP1, polynomialQ1, nonzeroP1, clearedA := partsA[0], partsA[1], partsA[3], partsA[5]
		partsB := arg.Conjuncts(
			fractionB,
			"P₂ is a polynomial over R",
			"so is Q₂",
			"Q₂ starts with a nonzero coefficient",
			"P₂ is nonzero at one",
			"so is Q₂",
			"and (1 − T)·Q₂·b is P₂")
		polynomialP2, polynomialQ2, nonzeroQ2, clearedB := partsB[0], partsB[1], partsB[4], partsB[5]
		variable := arg.Have(
			"T is a polynomial over R, so every coefficient of it lies there",
			"∀i:num. basis_vector(1, i) ∈ R.carrier",
			By(polynomial.BasisVectorOver.Read(domainRing).At(first), polynomial.PolynomialOverDef))
		linearFactor := arg.Have(
			"1 − T, the binomial 1 − 1·T, is a polynomial over R starting with one",
			"polynomial_over(R.carrier, «1−T») ∧ «1−T»(0) = R.one",
			By(
				comm_ring.OneIn.Read(domainRing),
				variable,
				vec_space.SmulOneOn.Read(domainRing).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
				At(Read(polynomial.BinomialOver, domainRing), one, first)))
		D, Ddef := arg.LetAs[Fun[Nat, A]]("D", "polynomial_mul(«1−T», Q₁)")
		L, Ldef := arg.LetAs[Fun[Nat, A]]("L", "polynomial_pow(D, d - 1)")
		E, Edef := arg.LetAs[Fun[Nat, A]]("E", "series_substitute(R, P₂, d)")
		F, Fdef := arg.LetAs[Fun[Nat, A]]("F", "series_substitute(R, Q₂, d)")
		V, Vdef := arg.LetAs[Fun[Nat, A]]("V", "polynomial_pow(P₁, d)")
		polynomialD := arg.Have(
			"the full denominator of a is a polynomial",
			"polynomial_over(R.carrier, D)",
			By(Ddef, polynomialQ1, linearFactor, polynomial.PolynomialMulOver.Read(domainRing).At(linear, Q1)))
		sequences := arg.Have(
			"a, b, 1 − T, Q₂, (1 − T)·Q₂ and D are sequences over R",
			"∀i:num. "+
				"    a(i) ∈ R.carrier ∧ "+
				"    b(i) ∈ R.carrier ∧ "+
				"    «1−T»(i) ∈ R.carrier ∧ "+
				"    Q₂(i) ∈ R.carrier ∧ "+
				"    polynomial_mul(«1−T», Q₂, i) ∈ R.carrier ∧ "+
				"    D(i) ∈ R.carrier",
			By(
				coefficients,
				linearFactor,
				polynomialQ2,
				polynomialD,
				polynomial.PolynomialMulOver.Read(domainRing).At(linear, Q2),
				polynomial.PolynomialOverDef))
		factored := arg.Have(
			"clear the denominators: cross-multiplying the dth power of "+
				"a's equation and b's substituted one leaves 1 − T on both sides",
			"polynomial_mul(polynomial_mul(polynomial_mul(«1−T», Q₁), L), E) = "+
				"polynomial_mul(polynomial_mul(polynomial_mul(«1−T», S), F), V)",
			Derive(func(arg *Argument) {
				powerEquation := arg.Have(
					"raise the cleared equation for a to the dth power, which distributes over the convolution",
					"polynomial_mul(polynomial_pow(D, d), polynomial_pow(a, d)) = polynomial_pow(P₁, d)",
					Simp(Fwd(polynomial.PolynomialPowDef)),
					By(
						clearedA,
						sequences,
						comm_monoid.MulPowOn.Read(polynomial.SeriesMulMonoidOn.Read(domainRing)).AsFact().At(D, a, d)))
				substituteEquation := arg.Have(
					"substitute into the cleared equation for b",
					"polynomial_mul(series_substitute(R, polynomial_mul(«1−T», Q₂), d), polynomial_pow(a, d)) = "+
						"series_substitute(R, P₂, d)",
					By(
						positive,
						clearedB,
						substitution,
						sequences,
						SeriesSubstituteMul.Read(domainRing).At(
							arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−T», Q₂)"), b, d)))
				factors := arg.Have(
					"the dth powers and the substituted denominator of b are sequences over R",
					"∀i:num. "+
						"    polynomial_pow(D, d, i) ∈ R.carrier ∧ "+
						"    series_substitute(R, polynomial_mul(«1−T», Q₂), d, i) ∈ R.carrier ∧ "+
						"    polynomial_pow(a, d, i) ∈ R.carrier",
					By(
						substitution,
						sequences,
						polynomialD,
						polynomial.PolynomialPowOver.Read(domainRing).At(d, D),
						polynomial.PolynomialOverDef,
						SeriesSubstituteIn.Read(domainRing)))
				crossEquation := arg.Have(
					"eliminate the common power of a from the two cleared equations",
					"polynomial_mul(polynomial_pow(D, d), series_substitute(R, P₂, d)) = "+
						"polynomial_mul(series_substitute(R, polynomial_mul(«1−T», Q₂), d), polynomial_pow(P₁, d))",
					By(
						powerEquation,
						substituteEquation,
						factors,
						polynomial.PolynomialMulLeftComm.Read(domainRing).At(
							arg.TermAs[Fun[Nat, A]]("polynomial_pow(D, d)"),
							arg.TermAs[Fun[Nat, A]]("series_substitute(R, polynomial_mul(«1−T», Q₂), d)"),
							arg.TermAs[Fun[Nat, A]]("polynomial_pow(a, d)"))))
				substitutedDenominator := arg.Have(
					"the substituted denominator contains the dilated linear factor",
					"series_substitute(R, polynomial_mul(«1−T», Q₂), d) = "+
						"polynomial_mul(«1−Tᵈ»(d), series_substitute(R, Q₂, d))",
					By(
						positive,
						sequences,
						SeriesSubstituteMul.Read(domainRing).At(linear, Q2, d),
						SeriesSubstituteLinearFactor.Read(domainRing).At(d)))
				powerStep := arg.Have(
					"separate one copy of the denominator from its power",
					"polynomial_pow(D, d) = polynomial_mul(D, polynomial_pow(D, d - 1))",
					By(degree, polynomial.PolynomialPowSuc.Read(domainRing).At(predecessor, D)))
				arg.Show(
					"the dth power of D is (1 − T) Q₁ L, and the dilated "+
						"factor 1 − Tᵈ is 1 − T times the geometric sum",
					By(Ddef, Ldef, Edef, Fdef, Vdef, powerStep, substitutedDenominator, crossEquation, geometric))
			}))
		powerData := arg.Have(
			"the remaining denominator power and numerator power are polynomials",
			"polynomial_over(R.carrier, L) ∧ "+
				"polynomial_over(R.carrier, V) ∧ "+
				"polynomial_eval(L, R.one) = monoid_pow(R.mul, R.one, polynomial_eval(D, R.one), d - 1) ∧ "+
				"polynomial_eval(V, R.one) = monoid_pow(R.mul, R.one, polynomial_eval(P₁, R.one), d)",
			Ldef.Rw(),
			Vdef.Rw(),
			By(
				polynomialP1,
				polynomialD,
				comm_ring.OneIn.Read(domainRing),
				polynomial.PolynomialPowOver.Read(domainRing).At(predecessor, D),
				polynomial.PolynomialPowOver.Read(domainRing).At(d, P1),
				polynomial_evaluation.EvalPow.Read(domainRing).AsFact().At(predecessor, D, one),
				polynomial_evaluation.EvalPow.Read(domainRing).AsFact().At(d, P1, one)))
		substituteData := arg.Have(
			"the substituted numerator and denominator are polynomials with the same value at one",
			"polynomial_over(R.carrier, E) ∧ "+
				"polynomial_over(R.carrier, F) ∧ "+
				"polynomial_eval(F, R.one) = polynomial_eval(Q₂, R.one)",
			By(
				Normalized,
				positive,
				Edef,
				Fdef,
				polynomialP2,
				polynomialQ2,
				SeriesSubstitutePolynomial.Read(domainRing).At(P2, d),
				SeriesSubstitutePolynomial.Read(domainRing).At(Q2, d)))
		members := arg.Have(
			"T, 1 − T, the geometric sum and the factors on both sides are polynomials over R",
			"«1−T» ∈ «polynomialRingCarrier» ∧ "+
				"basis_vector(1) ∈ «polynomialRingCarrier» ∧ "+
				"Q₁ ∈ «polynomialRingCarrier» ∧ "+
				"L ∈ «polynomialRingCarrier» ∧ "+
				"E ∈ «polynomialRingCarrier» ∧ "+
				"S ∈ «polynomialRingCarrier» ∧ "+
				"F ∈ «polynomialRingCarrier» ∧ "+
				"V ∈ «polynomialRingCarrier»",
			BySets(
				geometric,
				polynomialQ1,
				powerData,
				substituteData,
				polynomial.BasisVectorOver.Read(domainRing).At(first)))
		// The polynomials over R form a commutative ring, its sum, product and carrier spelled out.
		polynomialRing := arg.Simplified(
			polynomial.PolynomialRingOn.Read(domainRing),
			Fwd(polynomial.PolynomialRingDef))
		leftProduct := arg.TermAs[Fun[Nat, A]]("polynomial_mul(polynomial_mul(Q₁, L), E)")
		rightProduct := arg.TermAs[Fun[Nat, A]]("polynomial_mul(polynomial_mul(S, F), V)")
		cancelled := arg.Have(
			"cancel the linear factor 1 − T, a nonzero polynomial, in the polynomials over R",
			"polynomial_mul(polynomial_mul(Q₁, L), E) = polynomial_mul(polynomial_mul(S, F), V)",
			Derive(func(arg *Argument) {
				commonFactor := arg.Have(
					"associate the common linear factor to the outside",
					"polynomial_mul(«1−T», polynomial_mul(polynomial_mul(Q₁, L), E)) = "+
						"polynomial_mul(«1−T», polynomial_mul(polynomial_mul(S, F), V))",
					ByArith(polynomialRing, members, factored))
				factorNonzero := arg.Have(
					"the linear factor, its constant coefficient one and not zero, is a nonzero polynomial",
					"«1−T» ≠ vec_zero",
					By(linearFactor, integral_domain.OneNotZero.Read(domain), vec_space.VecZeroDef))
				productsIn := arg.Have(
					"both products remaining after cancellation are polynomials",
					"polynomial_mul(polynomial_mul(Q₁, L), E) ∈ «polynomialRingCarrier» ∧ "+
						"polynomial_mul(polynomial_mul(S, F), V) ∈ «polynomialRingCarrier»",
					By(comm_ring.MulIn.Read(polynomialRing), members))
				arg.Show(
					"a nonzero factor cancels in the polynomials over the integral domain R",
					By(
						factorNonzero,
						members,
						productsIn,
						commonFactor,
						integral_domain.MulCancelLeft.Read(polynomial.PolynomialDomain.Read(domain)).AsFact().At(
							linear, leftProduct, rightProduct)))
			}))
		values := arg.Have(
			"d·1 and the values at one of P₁, Q₁, E, F and V lie in R",
			"«numeral»(d) ∈ R.carrier ∧ "+
				"polynomial_eval(P₁, R.one) ∈ R.carrier ∧ "+
				"polynomial_eval(Q₁, R.one) ∈ R.carrier ∧ "+
				"polynomial_eval(E, R.one) ∈ R.carrier ∧ "+
				"polynomial_eval(F, R.one) ∈ R.carrier ∧ "+
				"polynomial_eval(V, R.one) ∈ R.carrier",
			By(
				comm_ring.OneIn.Read(domainRing),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(domainRing)).AsFact().At(one, d),
				polynomialP1,
				polynomialQ1,
				substituteData,
				powerData,
				polynomial_evaluation.EvalIn.Read(domainRing)))
		zeroProduct := arg.Have(
			"evaluate at one: the left side vanishes with the remaining power of "+
				"a's denominator, the right side is d·1 times the values of F and V",
			"R.zero = «numeral»(d) * polynomial_eval(F, R.one) * polynomial_eval(V, R.one)",
			Derive(func(arg *Argument) {
				factorRoot := arg.Have(
					"1 − T, the binomial at c = 1 and shift one, vanishes at one, "+
						"its value there being one less one times the first power of one",
					"polynomial_eval(«1−T», R.one) = R.zero",
					ByArith(
						domainRing,
						comm_ring.OneIn.Read(domainRing),
						variable,
						vec_space.SmulOneOn.Read(domainRing).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
						comm_monoid.IdentityPowOn.Read(comm_ring.MulMonoidOn.Read(domainRing)).At(first),
						polynomial_evaluation.BinomialValue.Read(domainRing).AsFact().At(one, one, first)))
				denominatorRoot := arg.Have(
					"the denominator of a vanishes at one",
					"polynomial_eval(D, R.one) = R.zero",
					By(
						comm_ring.OneIn.Read(domainRing),
						Ddef,
						factorRoot,
						linearFactor,
						polynomialQ1,
						polynomial_evaluation.EvalMulRoot.Read(domainRing).AsFact().At(linear, Q1, one)))
				remainingRoot := arg.Have(
					"the remaining denominator power, of positive exponent, vanishes at one",
					"polynomial_eval(L, R.one) = R.zero",
					By(denominatorRoot, degree, powerData, comm_ring.ZeroPowOn.Read(domainRing).At(predecessor)))
				innerProducts := arg.Have(
					"the inner convolution products are polynomials",
					"polynomial_over(R.carrier, polynomial_mul(Q₁, L)) ∧ "+
						"polynomial_over(R.carrier, polynomial_mul(S, F))",
					By(comm_ring.MulIn.Read(polynomialRing), members))
				innerLeft := arg.TermAs[Fun[Nat, A]]("polynomial_mul(Q₁, L)")
				innerRight := arg.TermAs[Fun[Nat, A]]("polynomial_mul(S, F)")
				productValues := arg.Have(
					"evaluation multiplies the values of all three factors",
					"polynomial_eval(polynomial_mul(polynomial_mul(Q₁, L), E), R.one) = "+
						"polynomial_eval(Q₁, R.one) * polynomial_eval(L, R.one) * polynomial_eval(E, R.one) ∧ "+
						"polynomial_eval(polynomial_mul(polynomial_mul(S, F), V), R.one) = "+
						"polynomial_eval(S, R.one) * polynomial_eval(F, R.one) * polynomial_eval(V, R.one)",
					BySets(
						members,
						innerProducts,
						comm_ring.OneIn.Read(domainRing),
						polynomial_evaluation.EvalMul.Read(domainRing).AsFact().At(Q1, L, one),
						polynomial_evaluation.EvalMul.Read(domainRing).AsFact().At(innerLeft, E, one),
						polynomial_evaluation.EvalMul.Read(domainRing).AsFact().At(S, F, one),
						polynomial_evaluation.EvalMul.Read(domainRing).AsFact().At(innerRight, V, one)))
				evaluated := arg.Have(
					"evaluate both sides at one",
					"polynomial_eval(polynomial_mul(polynomial_mul(Q₁, L), E), R.one) = "+
						"polynomial_eval(polynomial_mul(polynomial_mul(S, F), V), R.one)",
					By(cancelled))
				arg.Show(
					"so the value of the left side, zero, is d·1 times the values of F and V",
					CalcEq(
						Leg(
							arg.TermAs[A]("polynomial_eval(Q₁, R.one) * polynomial_eval(L, R.one) * polynomial_eval(E, R.one)"),
							"the middle factor on the left vanishes",
							ByArith(domainRing, values, remainingRoot)),
						Leg(
							arg.TermAs[A]("polynomial_eval(polynomial_mul(polynomial_mul(Q₁, L), E), R.one)"),
							"which is the value of the left side",
							By(productValues)),
						Leg(
							arg.TermAs[A]("polynomial_eval(polynomial_mul(polynomial_mul(S, F), V), R.one)"),
							"the two sides agree at one",
							By(evaluated)),
						Leg(
							arg.TermAs[A](
								"polynomial_eval(S, R.one) * polynomial_eval(F, R.one) * polynomial_eval(V, R.one)"),
							"evaluation multiplies the values of the right side's factors",
							By(productValues)),
						FinalLeg(
							"and the geometric sum takes the value d·1 at one",
							By(geometric))))
			}))
		nonzeroValues := arg.Have(
			"every factor on the right has nonzero value at one",
			"polynomial_eval(V, R.one) ≠ R.zero ∧ polynomial_eval(F, R.one) ≠ R.zero ∧ «numeral»(d) ≠ R.zero",
			By(
				positive,
				characteristicZero,
				ring.CharacteristicZeroDef.At(R),
				powerData,
				substituteData,
				nonzeroP1,
				nonzeroQ2,
				values,
				integral_domain.PowEqZero.Read(domain).AsFact().At(arg.TermAs[A]("polynomial_eval(P₁, R.one)"), d)))
		degreeValue, valueF := arg.TermAs[A]("«numeral»(d)"), arg.TermAs[A]("polynomial_eval(F, R.one)")
		arg.Show(
			"a product of the three nonzero values cannot vanish",
			By(
				zeroProduct,
				nonzeroValues,
				values,
				comm_ring.MulIn.Read(domainRing).AsFact().At(degreeValue, valueF),
				integral_domain.NoZeroDivisors.Read(domain).AsFact().At(degreeValue, valueF),
				integral_domain.NoZeroDivisors.Read(domain).AsFact().At(
					arg.TermAs[A]("«numeral»(d) * polynomial_eval(F, R.one)"),
					arg.TermAs[A]("polynomial_eval(V, R.one)"))))
	}),
})}
