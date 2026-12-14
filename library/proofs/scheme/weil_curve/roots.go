// roots.go — the reciprocal roots of a smooth curve: the complex factorization of
// the numerator supplies them, their product is q^g, and the power-sum formula makes
// their power sums q^m + 1 less the point counts, so they measure how far the
// counts lie from q^m + 1. A coarse bound along a progression puts each root in the
// disk of radius √q, their product fixes each modulus, and the Hasse-Weil bound
// follows in every extension.

package weil_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/finite_spectrum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/twist_quotient_bound"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// realTopCoefficient is the step the members reading the numerator's top
// coefficient in ℝ share.
func realTopCoefficient(a *Argument, x Fact) Fact {
	return a.Have(
		"the functional equation makes the top coefficient q^g, which embeds in ℝ as the power of q there",
		"real_of_int(«numerator»(2 * «genus»)) = real_of_num(card(X.constants)) ^ «genus»",
		By(
			curve_zeta.CurveZetaFunctionalEquation.Read(x),
			real_int.PowBridge.At(a.TermAs[Int]("int_of_num(card(X.constants))"), a.TermAs[Nat]("«genus»")),
			real_int.OfNumBridge.At(a.TermAs[Nat]("card(X.constants)"))))
}

// CurveReciprocalRootsExist — the numerator of a smooth curve has reciprocal
// roots. Embedded in ℂ it is a polynomial with constant term one, of degree
// exactly 2g since its top coefficient is q^g, so the complex factorization
// writes it as the reciprocal product of 2g nonzero numbers. No case split on the
// genus is needed: the factorization holds at degree zero.
var CurveReciprocalRootsExist = curveReciprocalRootsExistThm{family.Add(registry.ProofEntry{
	Name: "CurveReciprocalRootsExist",
	Key:  "prop_f151a99ee4d177f3",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A).",
		Conclusion: "∃a:(num → complex). «reciprocalRoots»(a)",
		Abbrev: Abbrev{
			{Name: "complexNumerator", Text: "λn:num. complex_of_real(real_of_int(«numerator»(n)))"},
		},
	}, func(
		arg *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		inField, curve := curveX.Subfield, curveX.Smooth
		rational := arg.Conjuncts(
			GroupPremises(curve_zeta.ZetaNumeratorRationality.Read(x)),
			"the numerator has constant term one",
			"it is a polynomial over the integers",
			"it vanishes past 2g",
			"and its value at one is the class number")
		functionField := arg.Have(
			"K is a field under M's operations",
			"field_on(restrict_field(X.ambient, X.functions))",
			By(inField, field.SubfieldFieldOn.Read(M).At(K)))
		atLeastTwo := arg.Have(
			"k is a finite subfield of M, so it has more than one element",
			"1 < card(X.constants)",
			By(curve, curve_zeta.ConstantsAtLeastTwo.Read(functionField).At(k, A0, A1, A01, t)))
		top := realTopCoefficient(arg, x)
		nonzeroTop := arg.Have(
			"which embeds in ℂ as a nonzero number",
			"«complexNumerator»(2 * «genus») ≠ complex_of_real(&0)",
			ByArith(
				atLeastTwo,
				top,
				real_pow.PowPos.At(arg.TermAs[Real]("real_of_num(card(X.constants))"), arg.TermAs[Nat]("«genus»")),
				complex_field.OfRealInjective.At(
					arg.TermAs[Real]("real_of_int(«numerator»(2 * «genus»))"), arg.TermAs[Real]("&0"))))
		bounded := arg.Have(
			"the embedded numerator vanishes past 2g, so it is a vector of length 2g + 1",
			"vec⟨suc(2 * «genus»)⟩(complex_of_real(&0), «complexNumerator»)",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"past 2g the integer coefficient is zero",
					By(
						past,
						rational[2].At(i),
						nat_order.SucLessEqIffLessThan,
						real_int.OfNumBridge.At(b.TermAs[Nat]("0"))))
			}))
		over := arg.Have(
			"so it is a polynomial",
			"polynomial_over(complex_of_real(&0), 𝕌, «complexNumerator»)",
			Unfold(polynomial.PolynomialOverDef),
			By(bounded, set_basic.InUniv))
		degree := arg.Have(
			"of degree exactly 2g",
			"polynomial_degree(complex_of_real(&0), «complexNumerator») = 2 * «genus»",
			By(over, bounded, nonzeroTop, polynomial.DegreeExact))
		constant := arg.Have(
			"its constant term is one",
			"«complexNumerator»(0) = complex_of_real(&1)",
			By(rational[0], real_int.OfNumBridge.At(arg.TermAs[Nat]("1"))))
		constantNonzero := arg.Have(
			"which is not zero",
			"«complexNumerator»(0) ≠ complex_of_real(&0)",
			ByArith(constant, complex_field.OfRealInjective.At(arg.TermAs[Real]("&1"), arg.TermAs[Real]("&0"))))
		a, factored := arg.UnpackAs[Fun[Nat, Complex]](arg.Simplified(
			GroupPremises(
				over,
				constantNonzero,
				finite_spectrum.ComplexPolynomialReciprocalFactorization.At(
					arg.TermAs[Fun[Nat, Complex]]("«complexNumerator»"))),
			Fwd(degree),
			Fwd(constant)))
		parts := arg.Conjuncts(
			factored,
			"the factorization has nonzero roots",
			"and writes each coefficient through their reciprocal product")
		arg.Take(a)
		arg.Show(
			"these are the two clauses of the definition",
			Unfold(CurveReciprocalRootsDef),
			SplitConj(
				Case(
					"the 2g roots are nonzero",
					By(parts[0])),
				Case(
					"and the numerator, with constant term one, is their reciprocal product",
					Funext(),
					arg.ForEach(func(n *Expr[Nat]) Action {
						return ByArith(parts[1].At(n))
					})),
			))
	}),
})}

// CurveReciprocalRootsProduct — the product of the 2g reciprocal roots of a smooth
// curve is q^g. It is read off the top coefficient of the numerator, their
// reciprocal product: that coefficient is q^g by the functional equation, and the
// sign it carries, a power of −1 of even degree 2g, is one.
var CurveReciprocalRootsProduct = curveReciprocalRootsProductThm{family.Add(registry.ProofEntry{
	Name: "CurveReciprocalRootsProduct",
	Key:  "prop_f6962e5d2abc2006",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀a:(num → complex).",
		Hypotheses: []string{"«reciprocalRoots»(a)"},
		Conclusion: "product({i:num | i < 2 * «genus»}, a) = " +
			"complex_of_real(real_of_num(card(X.constants)) ^ «genus»)",
	}, func(
		arg *Argument,
		x Fact,
		a *Arrow[Nat, Complex],
		roots Fact,
	) {
		rootCount := arg.TermAs[Nat]("2 * «genus»")
		factored := arg.Conjuncts(
			arg.Unfolded(roots, CurveReciprocalRootsDef),
			"the roots are nonzero",
			"and the numerator, embedded in ℂ, is their reciprocal product")
		coefficients := arg.Have(
			"each coefficient of the numerator is that of the reciprocal product",
			"∀n:num. complex_of_real(real_of_int(«numerator»(n))) = reciprocal_product(2 * «genus», a, n)",
			By(factored[1]))
		top := realTopCoefficient(arg, x)
		one := arg.TermAs[Complex]("complex_of_real(&1)")
		sign := arg.Have(
			"an even power of −1 is one",
			"monoid_pow(complex_mul, complex_of_real(&1), complex_neg(complex_of_real(&1)), 2 * «genus») = "+
				"complex_of_real(&1)",
			By(
				comm_ring.NegPowEven.Read(complex_field.CommRing).At(one, arg.TermAs[Nat]("«genus»")),
				comm_monoid.IdentityPow.Read(complex_field.MulMonoid).At(rootCount)))
		arg.Show(
			"the top coefficient reads the product",
			ByArith(
				sign,
				top,
				coefficients.At(rootCount),
				finite_spectrum.ReciprocalProductTop.At(rootCount, a)))
	}),
})}

// PointCountPowerSum — the power-sum formula: over the extension of degree m a
// smooth curve has q^m + 1 points less the m-th power sum of its reciprocal roots,
// so the power sums are the point defects. The numerator recurs with
// N(m) − 1 − q^m (NumeratorCountingSequence); embedded in ℂ it is the reciprocal
// product of the roots, which recurs with the negated power sums, and a recurrence
// determines its counting sequence, so the m-th power sum is q^m + 1 − N(m).
var PointCountPowerSum = pointCountPowerSumThm{family.Add(registry.ProofEntry{
	Name: "PointCountPowerSum",
	Key:  "prop_f1e546c81cf9bc8e",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀a:(num → complex). ∀m:num.",
		Hypotheses: []string{
			"«reciprocalRoots»(a)",
			"0 < m",
		},
		Conclusion: "complex_of_real(real_of_num(«count»(m))) = " +
			"complex_sub(complex_of_real(real_of_num(card(X.constants) ^ m + 1)), " +
			"    finite_power_sum(2 * «genus», a, m))",
		Abbrev: Abbrev{
			{Name: "defect", Text: "λn:num. " +
				"    int_of_num(«count»(n)) - int_of_num(1) - int_of_num(card(X.constants)) ^ n"},
			{Name: "pointCounts", Text: "λn:num. COND(n = 0, int_of_num(0), «defect»(n))"},
			{Name: "complexPointCounts", Text: "λn:num. complex_of_real(real_of_int(«pointCounts»(n)))"},
			{Name: "powerSumCounts", Text: "λn:num. " +
				"    COND(n = 0, complex_of_real(&0), -finite_power_sum(2 * «genus», a, n))"},
		},
	}, func(
		arg *Argument,
		x Fact,
		a *Arrow[Nat, Complex],
		m *Expr[Nat],
		roots, positive Fact,
	) {
		rootCount := arg.TermAs[Nat]("2 * «genus»")
		factored := arg.Conjuncts(
			arg.Unfolded(roots, CurveReciprocalRootsDef),
			"the roots are nonzero",
			"and the numerator, embedded in ℂ, is their reciprocal product")
		embedded := arg.Have(
			"the embedding of ℤ in ℂ, a ring homomorphism, carries the "+
				"numerator's counting sequence N(m) − 1 − q^m to the reciprocal product",
			"series_recurrence(complex_ring, reciprocal_product(2 * «genus», a), «complexPointCounts»)",
			By(
				curve_zeta.NumeratorCountingSequence.Read(x),
				factored[1],
				complex_field.CommRingOn,
				complex_field.OfIntRingHomomorphism,
				formal_series.RecurrenceRingMap.Read(int_ring.CommRingOn).At(
					arg.TermAs[RingOps[Complex]]("complex_ring"),
					arg.TermAs[Fun[Int, Complex]]("λz:int. complex_of_real(real_of_int(z))"),
					arg.TermAs[Fun[Nat, Int]]("«numerator»"),
					arg.TermAs[Fun[Nat, Int]]("«pointCounts»"))))
		counts := arg.Have(
			"the reciprocal product recurs with the negated power "+
				"sums, and a recurrence determines its counting sequence",
			"∀n:num. «complexPointCounts»(n) = «powerSumCounts»(n)",
			By(
				embedded,
				finite_spectrum.ReciprocalProductRecurrence.At(rootCount, a),
				formal_series.RecurrenceDeterminesCounts.Read(complex_field.CommRingOn).At(
					arg.TermAs[Fun[Nat, Complex]]("reciprocal_product(2 * «genus», a)"),
					arg.TermAs[Fun[Nat, Complex]]("«complexPointCounts»"),
					arg.TermAs[Fun[Nat, Complex]]("«powerSumCounts»"))))
		realDefect := arg.Have(
			"N(m) − 1 − q^m embeds in ℝ as N(m) less q^m + 1",
			"real_of_int(«defect»(m)) = real_of_num(«count»(m)) - real_of_num(card(X.constants) ^ m + 1)",
			ByArith(
				real_int.SubBridge.At(
					arg.TermAs[Int]("int_of_num(«count»(m)) - int_of_num(1)"),
					arg.TermAs[Int]("int_of_num(card(X.constants)) ^ m")),
				real_int.SubBridge.At(arg.TermAs[Int]("int_of_num(«count»(m))"), arg.TermAs[Int]("int_of_num(1)")),
				real_int.PowBridge.At(arg.TermAs[Int]("int_of_num(card(X.constants))"), m),
				real_int.OfNumBridge.At(arg.TermAs[Nat]("card(X.constants)")),
				real_int.OfNumBridge.At(arg.TermAs[Nat]("«count»(m)")),
				real_int.OfNumBridge.At(arg.TermAs[Nat]("1"))))
		arg.Show(
			"so the m-th power sum is the point defect N(m) − (q^m + 1) negated, embedded in ℂ",
			ByArith(
				positive,
				counts.At(m),
				realDefect,
				complex_field.OfRealNeg.At(arg.TermAs[Real]("real_of_int(«defect»(m))")),
				complex_field.OfRealSub.At(
					arg.TermAs[Real]("real_of_num(card(X.constants) ^ m + 1)"),
					arg.TermAs[Real]("real_of_num(«count»(m))"))))
	}),
})}

// PowerSumIsPointDefect — the power-sum formula read as a modulus: the m-th power sum
// of the reciprocal roots has the modulus of N(m) − (q^m + 1), how far the count
// over the extension of degree m lies from q^m + 1. The formula makes the power
// sum that defect, embedded in ℂ and negated, and neither moves a modulus.
var PowerSumIsPointDefect = powerSumIsPointDefectThm{family.Add(registry.ProofEntry{
	Name: "PowerSumIsPointDefect",
	Key:  "prop_289acb23cbaafc5d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀a:(num → complex). ∀m:num.",
		Hypotheses: []string{
			"«reciprocalRoots»(a)",
			"0 < m",
		},
		Conclusion: "complex_abs(finite_power_sum(2 * «genus», a, m)) = " +
			"real_abs(real_of_num(«count»(m)) - real_of_num(card(X.constants) ^ m + 1))",
	}, func(
		arg *Argument,
		x Fact,
		a *Arrow[Nat, Complex],
		m *Expr[Nat],
		roots, positive Fact,
	) {
		defect := arg.Have(
			"by the power-sum formula, the power sum is the defect embedded in ℂ and negated",
			"finite_power_sum(2 * «genus», a, m) = "+
				"complex_neg(complex_of_real(real_of_num(«count»(m)) - real_of_num(card(X.constants) ^ m + 1)))",
			Simp(Fwd(complex_field.OfRealSub)),
			ByArith(roots, positive, PointCountPowerSum.Read(x).At(a, m)))
		arg.Show(
			"negation and the embedding of ℝ keep the modulus",
			By(defect, complex_abs.AbsNeg, complex_abs.AbsOfReal))
	}),
})}

// RootOfConstantsPositive — √q is positive for a smooth curve over a finite field
// of q elements: the constants are a finite field, so a finite set with a point.
var RootOfConstantsPositive = rootOfConstantsPositiveThm{family.Add(registry.ProofEntry{
	Name: "RootOfConstantsPositive",
	Key:  "prop_38f0b5a180004ed8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"smooth_finite_curve(F, k, t, A₀, A₁, A₀₁)",
		},
		Conclusion: "&0 < real_sqrt(real_of_num(card(k)))",
	}, func(arg *Argument, F *Expr[FieldOps[A]], k, A0, A1, A01 *Expr[Set[A]], t *Expr[A], curve Fact) {
		constants := arg.Unfolded(
			arg.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef), algebraic_curve.CurveOverLineDef)
		points := arg.Have(
			"the zero of F lies in k, a finite set, so its size is not zero",
			"0 < card(k)",
			By(
				Normalized,
				constants,
				field.SubfieldZero.At(F, k),
				set_basic.MemberNotEmpty.At(k),
				cardinality.CardEqZero.At(k),
				nat_order.PosIffNonzero.At(arg.TermAs[Nat]("card(k)"))))
		arg.Show(
			"so q is positive, and with it √q",
			ByArith(points, real_sqrt.SqrtPos.At(arg.TermAs[Real]("real_of_num(card(k))"))))
	}),
})}

// CurveReciprocalRootsUpperModulus — every reciprocal root of a smooth curve over
// a finite field has modulus at most √q. The coarse bound holds at every R with r
// dividing 2R, so R may be chosen after seeing the spectrum: a multiple of r at
// which every collision of powers of the roots has already happened
// (RootOfUnityRatiosKilledByPower). The coarse bound at R puts the count at
// 2R(1 + h₀n) within B·q^(R(1 + h₀n)) of q^(2R(1 + h₀n)) + 1, and q^(R(1 + h₀n)) is
// √(q^(2R(1 + h₀n))), so the power sums along the multiples of 2R grow no faster
// than √q to their exponents. Equal R-th powers have equal 2R-th powers, so a
// collision at 2R·h₀ is one at 2R, and the growth theorem at the step 2R
// (ScaledProgressionModulusBound) puts each root in the disk of radius √q.
var CurveReciprocalRootsUpperModulus = curveReciprocalRootsUpperModulusThm{family.Add(registry.ProofEntry{
	Name: "CurveReciprocalRootsUpperModulus",
	Key:  "prop_9fbb5f5a515ac09d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀a:(num → complex). ∀i:num.",
		Hypotheses: []string{
			"«reciprocalRoots»(a)",
			"i < 2 * «genus»",
		},
		Conclusion: "complex_abs(a(i)) ≤ real_sqrt(«q»)",
		Abbrev: Abbrev{
			{Name: "complexPow", Text: "λz:complex. λm:num. " +
				"    monoid_pow(complex_mul, complex_of_real(&1), z, m)"},
		},
	}, func(
		arg *Argument,
		x Fact,
		a *Arrow[Nat, Complex],
		i *Expr[Nat],
		roots, member Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		k, A0, A1, A01, t :=
			curveX.Constants, curveX.Chart0, curveX.Chart1, curveX.Overlap, curveX.Coordinate
		curve := curveX.Smooth
		rootCount := arg.TermAs[Nat]("2 * «genus»")
		size := arg.TermAs[Nat]("card(X.constants)")
		two := arg.TermAs[Nat]("2")
		q := arg.TermAs[Real]("«q»")
		rootOfQ := arg.TermAs[Real]("real_sqrt(«q»)")
		r, h0, admissible := arg.Unpack2As[Nat, Nat](
			GroupPremises(twist_quotient_bound.CoarseBoundAfterAdmissibleBaseChange.Read(x)),
			"r",
			"h₀")
		degrees := arg.Conjuncts(
			admissible,
			"the admissible degree r is positive",
			"the progression step h₀ is positive",
			"every positive R with r dividing 2R has a coarse bound of its own at 2R")
		rPositive, stepPositive, coarseAt := degrees[0], degrees[1], degrees[2]
		R, killing := arg.UnpackAs[Nat](
			GroupPremises(rPositive, finite_spectrum.RootOfUnityRatiosKilledByPower.At(rootCount, r, a)),
			"R")
		chosen := arg.Conjuncts(
			killing,
			"choose a positive R",
			"a multiple of r",
			"at which every power collision among the roots has already happened")
		positive, multiple, killed := chosen[0], chosen[1], chosen[2]
		twiceR := arg.TermAs[Nat]("2 * R")
		admissibleR := arg.Have(
			"r divides R, and so 2R",
			"r ∣ 2 * R",
			By(multiple, nat_divides.DividesOwnMultiple.At(R, two), nat_divides.DividesTrans.At(r, R, twiceR)))
		twiceRPositive := arg.Have(
			"and 2R is positive",
			"0 < 2 * R",
			ByArith(positive))
		bounded := arg.Have(
			"the coarse bound at R bounds the power sums along the multiples of 2R by powers of √q",
			"∃B:real. ∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ "+
				"    complex_abs(finite_power_sum(2 * «genus», a, 2 * R * (1 + h₀ * n))) ≤ "+
				"    B * real_sqrt(«q») ^ (2 * R * (1 + h₀ * n))",
			Derive(func(d *Argument) {
				_, n0, coarse := d.Unpack2As[Nat, Nat](
					GroupPremises(positive, admissibleR, coarseAt.At(R)), "B", "n₀")
				d.Take(d.TermAs[Real]("real_of_num(B)"))
				d.Take(n0)
				n := d.FixAs[Nat]("n")
				past := d.Assume()
				e, eDef := d.LetAs[Nat]("e", "1 + h₀ * n")
				exponent := d.TermAs[Nat]("2 * R * e")
				halfExponent := d.TermAs[Nat]("R * e")
				square := d.Have(
					"q^(2Re) is the square of q^(Re)",
					"card(X.constants) ^ (2 * R * e) = card(X.constants) ^ (R * e) * card(X.constants) ^ (R * e)",
					By(
						nat_arith.MulAssoc.At(two, R, e),
						nat_arith.PowPow.At(size, two, halfExponent),
						nat_arith.PowTwo.At(size),
						nat_arith.MulPowDistrib.At(size, size, halfExponent)))
				near := d.Have(
					"the coarse bound at R, side by side",
					"«count»(2 * R * e) ≤ card(X.constants) ^ (2 * R * e) + 1 + B * card(X.constants) ^ (R * e) ∧ "+
						"card(X.constants) ^ (2 * R * e) + 1 ≤ «count»(2 * R * e) + B * card(X.constants) ^ (R * e)",
					By(
						past,
						eDef,
						coarse.At(n),
						nat_monus.DistLessEqCases.At(
							d.TermAs[Nat]("«count»(2 * R * e)"),
							d.TermAs[Nat]("card(X.constants) ^ (2 * R * e) + 1"),
							d.TermAs[Nat]("B * card(X.constants) ^ (R * e)"))))
				d.Show(
					"the power sum has the modulus of the defect, which the coarse bound controls",
					real_order_ring.OrderCalc(d.Ctx()).CalcLeibniz(
						d.TermAs[Real]("complex_abs(finite_power_sum(2 * «genus», a, 2 * R * e))"),
						EqLeg(
							d.TermAs[Real](
								"real_abs(real_of_num(«count»(2 * R * e)) - real_of_num(card(X.constants) ^ (2 * R * e) + 1))"),
							"it is the defect of the count over the extension of that degree",
							ByArith(roots, positive, eDef, PowerSumIsPointDefect.Read(x).At(a, exponent))),
						LeLeg(
							d.TermAs[Real]("real_of_num(B) * real_of_num(card(X.constants) ^ (R * e))"),
							"the coarse bound at R, read in ℝ",
							ByArith(near)),
						EqLeg(
							d.TermAs[Real]("real_of_num(B) * real_sqrt(«q») ^ (2 * R * e)"),
							"q^(Re) is the root of q^(2Re), and the root of the power is the power of the root",
							ByArith(
								square,
								real_sqrt.SqrtUnique.At(
									d.TermAs[Real]("real_of_num(card(X.constants) ^ (2 * R * e))"),
									d.TermAs[Real]("real_of_num(card(X.constants) ^ (R * e))")),
								real_sqrt.SqrtOfPow.At(q, exponent),
								real_pow.OfNumPow.At(size, exponent)))))
			}))
		positiveCollision := arg.Have(
			"the collision exponent 2R · h₀ is positive",
			"0 < 2 * R * h₀",
			ByArith(twiceRPositive, stepPositive))
		collision := arg.Have(
			"a collision at 2R · h₀ has already happened at R, and equal R-th powers have equal 2R-th powers",
			Statement{
				Binders: "∀j l:num.",
				Hypotheses: []string{
					"j < 2 * «genus»",
					"l < 2 * «genus»",
					"«complexPow»(a(j), 2 * R * h₀) = «complexPow»(a(l), 2 * R * h₀)",
				},
				Conclusion: "«complexPow»(a(j), 2 * R) = «complexPow»(a(l), 2 * R)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				l := b.FixAs[Nat]("l")
				given := b.Assume()
				atR := b.Have(
					"so a(j) and a(l) already have equal R-th powers",
					"«complexPow»(a(j), R) = «complexPow»(a(l), R)",
					By(given, positiveCollision, killed.At(b.TermAs[Nat]("2 * R * h₀"), j, l)))
				powPow := comm_monoid.PowPow.Read(complex_field.MulMonoid)
				b.Show(
					"and so equal 2R-th powers, their squares",
					By(
						atR,
						powPow.At(b.TermAs[Complex]("a(j)"), R, two),
						powPow.At(b.TermAs[Complex]("a(l)"), R, two),
						nat_arith.MulSym.At(R, two)))
			}))
		factored := arg.Conjuncts(
			arg.Unfolded(roots, CurveReciprocalRootsDef),
			"the roots are nonzero",
			"and the numerator, embedded in ℂ, is their reciprocal product")
		arg.Show(
			"equal powers grouped once, nothing cancels, and power sums within "+
				"B·√q^n along a progression put every root in the disc of radius √q",
			By(
				twiceRPositive,
				stepPositive,
				curve,
				RootOfConstantsPositive.At(
					arg.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				factored[0],
				collision,
				bounded,
				member,
				finite_spectrum.ScaledProgressionModulusBound.At(rootCount, twiceR, h0, rootOfQ, a, i)))
	}),
})}

// RiemannHypothesisGeneralCurves — the Riemann hypothesis for a smooth curve of
// genus g over a finite field of q elements: the 2g reciprocal roots of the zeta
// numerator all have modulus √q, and the zeros of the numerator all have modulus
// 1/√q. The product of the 2g roots has modulus q^g = (√q)^(2g), while each root has
// modulus at most √q, so each attains that bound; a zero of the numerator is the
// reciprocal of a root.
var RiemannHypothesisGeneralCurves = riemannHypothesisGeneralCurvesThm{family.Add(registry.ProofEntry{
	Name: "RiemannHypothesisGeneralCurves",
	Key:  "prop_b2344ec411fbd37d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀a:(num → complex).",
		Hypotheses: []string{
			"«reciprocalRoots»(a)",
		},
		Conclusion: "(∀i:num. i < 2 * «genus» ⇒ complex_abs(a(i)) = real_sqrt(«q»)) ∧ " +
			"(∀z:complex. " +
			"    polynomial_eval(complex_add, " +
			"        complex_of_real(&0), " +
			"        complex_mul, " +
			"        complex_of_real(&1), " +
			"        λn:num. complex_of_real(real_of_int(«numerator»(n))), " +
			"        z) = " +
			"    complex_of_real(&0) ⇒ " +
			"    complex_abs(z) = &1 / real_sqrt(«q»))",
	}, func(
		arg *Argument,
		x Fact,
		a *Arrow[Nat, Complex],
		roots Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(arg, x)
		k, A0, A1, A01, t :=
			curveX.Constants, curveX.Chart0, curveX.Chart1, curveX.Overlap, curveX.Coordinate
		rootCount := arg.TermAs[Nat]("2 * «genus»")
		genus := arg.TermAs[Nat]("«genus»")
		q := arg.TermAs[Real]("«q»")
		rootOfQ := arg.TermAs[Real]("real_sqrt(«q»)")
		positive := arg.Have(
			"the constants are a finite field, so √q is positive",
			"&0 < real_sqrt(«q»)",
			By(
				curveX.Smooth,
				RootOfConstantsPositive.At(
					arg.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t)))
		modulus := arg.Have(
			"the product of the roots is q^g, whose modulus is (√q)^(2g)",
			"complex_abs(product({i:num | i < 2 * «genus»}, a)) = real_sqrt(«q») ^ (2 * «genus»)",
			ByArith(
				roots,
				CurveReciprocalRootsProduct.Read(x).At(a),
				complex_abs.AbsOfNonnegReal.At(arg.TermAs[Real]("«q» ^ «genus»")),
				real_pow.PowNonneg.At(q, genus),
				real_sqrt.SqrtPowTwo.At(q),
				real_pow.PowPow.At(rootOfQ, arg.TermAs[Nat]("2"), genus)))
		moduli := arg.Have(
			"each root has modulus at most √q and they multiply to (√q)^(2g), so each is √q",
			"∀i:num. i < 2 * «genus» ⇒ complex_abs(a(i)) = real_sqrt(«q»)",
			arg.ForEach(func(i *Expr[Nat]) Action {
				return By(
					positive,
					roots,
					CurveReciprocalRootsUpperModulus.Read(x),
					modulus,
					finite_spectrum.ProductModulusAtBound.At(rootCount, a, rootOfQ, i))
			}))
		factored := arg.Conjuncts(
			arg.Unfolded(roots, CurveReciprocalRootsDef),
			"the roots are nonzero",
			"and the numerator, embedded in ℂ, is their reciprocal product")
		arg.Show(
			"the roots and the zeros are the two halves of the theorem",
			SplitConj(
				Case(
					"each root has modulus √q",
					By(moduli)),
				Case(
					"a zero of the numerator is the reciprocal of a root, so its modulus is 1/√q",
					Derive(func(b *Argument) {
						z := b.FixAs[Complex]()
						zero := b.Assume()
						i, inverse := b.ObtainAs[Nat](
							"z is a zero of the reciprocal product, so a root times z is one",
							"∃i:num. i < 2 * «genus» ∧ complex_mul(a(i), z) = complex_of_real(&1)",
							By(zero, factored[1], finite_spectrum.ReciprocalProductZero.At(rootCount, a, z)))
						b.Show(
							"|a(i)| |z| is one and |a(i)| is √q",
							ByArith(
								inverse,
								positive,
								moduli.At(i),
								complex_abs.AbsMul.At(b.TermAs[Complex]("a(i)"), z),
								complex_abs.AbsOfReal.At(b.TermAs[Real]("&1"))))
					})),
			))
	}),
})}

// HasseWeilAllExtensions — the Hasse-Weil bound in every extension: the number of
// points over the extension of degree m lies within 2g√(q^m) of q^m + 1. That
// distance is the modulus of the m-th power sum of the 2g reciprocal roots
// (PowerSumIsPointDefect), each of modulus √q by the Riemann hypothesis, so the
// triangle inequality bounds it by 2g(√q)^m, and (√q)^m is √(q^m).
var HasseWeilAllExtensions = hasseWeilAllExtensionsThm{family.Add(registry.ProofEntry{
	Name: "HasseWeilAllExtensions",
	Key:  "prop_acd7f9e62428dc69",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀m:num.",
		Hypotheses: []string{
			"0 < m",
		},
		Conclusion: "real_abs(real_of_num(«count»(m)) - real_of_num(card(X.constants) ^ m + 1)) ≤ " +
			"real_of_num(2 * «genus») * real_sqrt(real_of_num(card(X.constants) ^ m))",
	}, func(
		arg *Argument,
		x Fact,
		m *Expr[Nat],
		positive Fact,
	) {
		a, roots := arg.UnpackAs[Fun[Nat, Complex]](CurveReciprocalRootsExist.Read(x), "a")
		moduli := arg.Conjuncts(
			GroupPremises(roots, RiemannHypothesisGeneralCurves.Read(x).At(a)),
			"each reciprocal root has modulus √q",
			"each zero of P has modulus 1/√q")
		rootCount := arg.TermAs[Nat]("2 * «genus»")
		size := arg.TermAs[Nat]("card(X.constants)")
		q := arg.TermAs[Real]("«q»")
		rootOfQ := arg.TermAs[Real]("real_sqrt(«q»)")
		arg.Show(
			"the distance from q^m + 1 is a sum of 2g powers of modulus (√q)^m",
			real_order_ring.OrderCalc(arg.Ctx()).CalcLeibniz(
				arg.TermAs[Real]("real_abs(real_of_num(«count»(m)) - real_of_num(card(X.constants) ^ m + 1))"),
				EqLeg(
					arg.TermAs[Real]("complex_abs(finite_power_sum(2 * «genus», a, m))"),
					"it is the modulus of the power sum of the reciprocal roots",
					By(roots, positive, PowerSumIsPointDefect.Read(x).At(a, m))),
				LeLeg(
					arg.TermAs[Real]("real_of_num(2 * «genus») * real_sqrt(«q») ^ m"),
					"each of the 2g reciprocal roots has modulus √q",
					By(
						moduli[0],
						real_order_ring.LessEqRefl,
						finite_spectrum.PowerSumModulusBound.At(rootCount, m, a, rootOfQ))),
				EqLeg(
					arg.TermAs[Real]("real_of_num(2 * «genus») * real_sqrt(real_of_num(card(X.constants) ^ m))"),
					"the power of the root is the root of the power",
					ByArith(real_sqrt.SqrtOfPow.At(q, m), real_pow.OfNumPow.At(size, m)))))
	}),
})}
