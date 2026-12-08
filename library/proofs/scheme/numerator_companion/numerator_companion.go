// numerator_companion.go — the numerator of the zeta function read with
// integer coefficients, whose value at one is the class number; its companion
// matrix C, whose powers carry the point counts in their traces; the class
// number over the extension of degree r of the constants as det(I − Cʳ); and
// the growth of its ℓ-adic valuation along the extensions of degree m·ℓʲ.

package numerator_companion

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/finite_spectrum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve_riemann_roch"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NumeratorIntegerCoefficients — The integer numerator maps back to the numerator of the zeta function, has constant term one and vanishes above degree 2g.
var NumeratorIntegerCoefficients = numeratorIntegerCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "NumeratorIntegerCoefficients",
	Key:  "prop_96c63070ca617714",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "(∀n:num. real_of_int(«integerNumerator»(n)) = «numerator»(n)) ∧ " +
			"«integerNumerator»(0) = 1 ∧ " +
			"vec⟨suc(2 * «genus»)⟩(&0, «integerNumerator»)",
	}, func(
		a *Argument,
		x Fact,
	) {
		rationality := GroupPremises(curve_zeta.ZetaNumeratorRationality.Read(x))
		represented := a.Have(
			"embedding the integer coefficients recovers the real numerator",
			"∀n:num. real_of_int(«integerNumerator»(n)) = «numerator»(n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				z, coefficient := b.ObtainAs[Int](
					"the coefficient belongs to the image of the integers",
					"∃z:int. «numerator»(n) = real_of_int(z)",
					By(
						rationality,
						polynomial.CoefficientIn.At(b.TermAs[Real]("real_of_num(0)"),
							b.TermAs[Set[Real]]("image(real_of_int, 𝕌)"), b.TermAs[Fun[Nat, Real]]("«numerator»"), n),
						set_image.InRange.At(b.TermAs[Fun[Int, Real]]("real_of_int"), b.TermAs[Real]("«numerator»(n)"))))
				b.Show(
					"the retraction recovers z from its representative",
					Unfold(CurveIntegerNumeratorDef),
					By(coefficient, At(int_construction.IntDef.Retraction, z)))
			}))
		a.Show(
			"the integer coefficients inherit the constant term and the support bound",
			SplitConjAll(
				Case(
					"each integer coefficient represents the real coefficient",
					By(represented)),
				Case(
					"the constant coefficient represents one",
					By(
						rationality,
						represented.At(a.TermAs[Nat]("0")),
						int_construction.OfNumBridge.At(a.TermAs[Nat]("1")),
						int_construction.RepresentativeInjective.At(
							a.TermAs[Int]("«integerNumerator»(0)"), a.TermAs[Int]("1")))),
				Case(
					"the integer coefficients vanish above twice the genus",
					Unfold(vec_space.VecDef),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						past := b.Assume()
						vanishes := b.Have(
							"the real coefficient vanishes at this index",
							"«numerator»(i) = real_of_num(0)",
							By(rationality, past, nat_order.SucLessEqIffLessThan.At(b.TermAs[Nat]("2 * «genus»"), i)))
						b.Show(
							"only the integer zero represents zero",
							By(
								vanishes,
								represented.At(i),
								int_construction.OfNumBridge.At(b.TermAs[Nat]("0")),
								int_construction.RepresentativeInjective.At(
									b.TermAs[Int]("«integerNumerator»(i)"), b.TermAs[Int]("0"))))
					}))))
	}),
	Reading: "The curve is smooth over a finite field k inside a function field " +
		"K, itself inside an algebraically closed M, as in curve_zeta. The third " +
		"conjunct says the integer polynomial has degree at most twice the genus.",
})}

// integerNumeratorAtOne — Evaluation at one gives the order of the degree-zero class group.
var integerNumeratorAtOne = integerNumeratorAtOneThm{family.Add(registry.ProofEntry{
	Name: "integerNumeratorAtOne",
	Key:  "prop_21a6b2d76ec62342",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "polynomial_eval(int_add, &0, int_mul, &1, «integerNumerator», &1) = " +
			"int_of_num(card(«picZero»))",
	},
		func(a *Argument, x Fact) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			h := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth)
			coefficients := a.Have(
				"the integer coefficients recover the real numerator and have finite support",
				"(∀u:num. real_of_int(«integerNumerator»(u)) = «numerator»(u)) ∧ "+
					"vec⟨suc(2 * «genus»)⟩(&0, «integerNumerator»)",
				By(M, h, NumeratorIntegerCoefficients.Read(x)),
			)
			realValue := a.Have(
				"zeta rationality evaluates the real numerator at the class number",
				"polynomial_eval(real_add, &0, real_mul, &1, «numerator», &1) = &card(«picZero»)",
				By(M, h, curve_zeta.ZetaNumeratorRationality.Read(x)),
			)
			mapped := a.Have(
				"the embedded coefficient sequence is the real numerator",
				"(λu:num. real_of_int(«integerNumerator»(u))) = «numerator»",
				Funext(),
				StripQuant(),
				By(coefficients),
			)
			over := a.Have(
				"the integer coefficient sequence lies in the polynomial ring",
				"polynomial_over(int_ring.zero, int_ring.carrier, «integerNumerator»)",
				By(
					coefficients,
					polynomial.PolynomialOverDef.At(
						a.TermAs[Int]("int_ring.zero"),
						a.TermAs[Set[Int]]("int_ring.carrier"),
						a.TermAs[Fun[Nat, Int]]("«integerNumerator»")),
					int_real_lift.IntRingDef,
					int_real_lift.IntegerRingCarrierUniversal),
			)
			evaluation := a.Have(
				"the coefficient embedding preserves evaluation at one",
				"real_of_int(polynomial_eval(int_add, &0, int_mul, &1, «integerNumerator», &1)) = "+
					"polynomial_eval(real_add, &0, real_mul, &1, «numerator», &1)",
				By(
					int_real_lift.RealOfIntRingHom,
					over,
					mapped,
					polynomial_evaluation.EvalAlongHomomorphism.At(
						a.TermAs[RingOps[Int]]("int_ring"),
						a.TermAs[RingOps[Real]]("real_ring"),
						a.TermAs[Fun[Int, Real]]("real_of_int"),
						a.TermAs[Fun[Nat, Int]]("«integerNumerator»"),
						a.TermAs[Int]("1")),
					int_construction.OfNumBridge.At(a.TermAs[Nat]("1")),
					int_real_lift.IntegerRingCarrierUniversal,
					int_real_lift.IntRingDef,
					real_ring.RealRingDef),
			)
			a.Show(
				"injectivity of the integer embedding recovers the class number",
				By(
					evaluation,
					realValue,
					int_construction.OfNumBridge.At(a.TermAs[Nat]("card(«picZero»)")),
					int_construction.RepresentativeInjective.At(
						a.TermAs[Int]("polynomial_eval(int_add, &0, int_mul, &1, «integerNumerator», &1)"),
						a.TermAs[Int]("int_of_num(card(«picZero»))"))),
			)
		}),
})}

// NumeratorCompanionTraces — The companion matrix has the integer numerator as its reciprocal polynomial, determinant q^g, and q^m + 1 − N(m) as the trace of its m-th power.
var NumeratorCompanionTraces = numeratorCompanionTracesThm{family.Add(registry.ProofEntry{
	Name: "NumeratorCompanionTraces",
	Key:  "prop_29c38ed3c34e71b0",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "matrix_over(int_ring, 2 * «genus», «companion») ∧ " +
			"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companion») = «integerNumerator» ∧ " +
			"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus» ∧ " +
			"(∀m:num. " +
			"    0 < m ⇒ " +
			"    matrix_trace(int_ring, 2 * «genus», «companionPower»(m)) = " +
			"    «integerQ» ^ m + 1 - int_of_num(«count»(m)))",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		k, A0, A1, A01 := curveX.Constants, curveX.Chart0, curveX.Chart1, curveX.Overlap
		closed, subfield, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		R := a.TermAs[RingOps[A]]("«functionRing»")
		integers := a.TermAs[RingOps[Int]]("int_ring")
		reals := a.TermAs[RingOps[Real]]("real_ring")
		complexes := a.TermAs[RingOps[complex_field.Complex]]("complex_ring")
		d := a.TermAs[Nat]("2 * «genus»")
		genus := a.TermAs[Nat]("«genus»")
		q := a.TermAs[Nat]("card(X.constants)")
		p := a.TermAs[Fun[Nat, Int]]("«integerNumerator»")
		C := a.MatAt[Int](d, d, "«companion»")
		coefficients := GroupPremises(NumeratorIntegerCoefficients.Read(x))
		ops := a.Have(
			"the integer ring uses the usual integer operations",
			"int_ring.one = 1 ∧ int_ring.zero = 0 ∧ int_ring.neg = int_neg ∧ int_ring.mul = int_mul",
			Simp(
				Fwd(int_real_lift.IntRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef),
				Fwd(module_record.RingNegDef),
				Fwd(module_record.RingMulDef)),
			Basic())
		companion := a.Have(
			"the companion realizes the numerator and has signed leading coefficient as determinant",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companion») = «integerNumerator» ∧ "+
				"determinant(int_ring, 2 * «genus», «companion») = "+
				"int_ring.mul(monoid_pow(int_ring.mul, int_ring.one, int_ring.neg(int_ring.one), 2 * «genus»), "+
				"    «integerNumerator»(2 * «genus»))",
			By(
				coefficients,
				ops,
				CurveNumeratorMatrixDef.At(R, k, A0, A1, A01),
				characteristic_polynomial.CompanionReciprocalPolynomial.Read(int_real_lift.CommRingOn).At(d, p),
				int_real_lift.IntegerRingCarrierUniversal))
		top := a.TermAs[Int]("«integerNumerator»(2 * «genus»)")
		qg := a.TermAs[Int]("«integerQ» ^ «genus»")
		leading := a.Have(
			"the functional equation gives the leading integer coefficient",
			"«integerNumerator»(2 * «genus») = «integerQ» ^ «genus»",
			By(
				closed,
				subfield,
				curve,
				coefficients,
				curve_zeta.CurveZetaFunctionalEquation.Read(x),
				int_construction.RepresentativeInjective.At(top, qg),
				int_construction.OfNumBridge.At(a.TermAs[Nat]("card(X.constants) ^ «genus»")),
				real_pow.OfNumPow.At(q, genus),
				int_pow.OfNumPow.At(q, genus)))
		sign := a.Have(
			"the sign factor (−1)^(2g) is one",
			"monoid_pow(int_ring.mul, int_ring.one, int_ring.neg(int_ring.one), 2 * «genus») = int_ring.one",
			By(
				ops,
				comm_ring.NegPowEven.Read(int_real_lift.CommRing).At(a.TermAs[Int]("int_ring.one"), genus),
				comm_monoid.IdentityPow.Read(int_real_lift.MulMonoid).At(d)))
		det := a.Have(
			"the determinant is q to the genus",
			"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus»",
			By(sign, leading, ops, companion, comm_monoid.LeftIdentity.Read(int_real_lift.MulMonoid).At(top)))
		_, tDef := a.LetAs[Fun[Nat, Int]](
			"T", "λm:num. matrix_trace(int_ring, 2 * «genus», «companionPower»(m))")
		traceCounts, traceCountsDef := a.LetAs[Fun[Nat, Int]]("b", "λm:num. COND(m = 0, &0, -T(m))")
		traceRecurrence := a.Have(
			"the integer numerator has the negative traces as its recurrence counts",
			"series_recurrence(int_ring, «integerNumerator», b)",
			By(
				companion,
				ops,
				tDef,
				traceCountsDef,
				characteristic_polynomial.ReciprocalPolynomialTraces.Read(int_real_lift.CommRingOn).At(d, C)))
		realNumerator := a.TermAs[Fun[Nat, Real]]("«numerator»")
		realCounts := a.TermAs[Fun[Nat, Real]]("λm:num. real_of_int(b(m))")
		realRecurrence := a.Have(
			"embedding the integer coefficients gives the real numerator recurrence",
			"series_recurrence(real_ring, «numerator», λm:num. real_of_int(b(m)))",
			By(
				coefficients,
				int_real_lift.RealOfIntRingHom,
				traceRecurrence,
				int_real_lift.CommRingOn,
				real_ring.CommRingOn,
				formal_series.RecurrenceRingMap.At(
					integers, reals, a.TermAs[Fun[Int, Real]]("real_of_int"), p, traceCounts)))
		complexRecurrence := a.Have(
			"the same recurrence holds after embedding in the complex numbers",
			"series_recurrence(complex_ring, "+
				"    λj:num. complex_of_real(«numerator»(j)), "+
				"    λm:num. complex_of_real(real_of_int(b(m))))",
			By(
				realRecurrence,
				real_ring.CommRingOn,
				complex_field.CommRingOn,
				complex_field.OfRealRingHomomorphism,
				formal_series.RecurrenceRingMap.At(
					reals,
					complexes,
					a.TermAs[Fun[Real, complex_field.Complex]]("complex_of_real"),
					realNumerator,
					realCounts)))
		roots, reciprocalRoots := a.ObtainAs[Fun[Nat, complex_field.Complex]](
			"choose the reciprocal roots of the numerator",
			"∃a:(num → complex). "+
				"    curve_reciprocal_roots(«functionRing», X.constants, X.chart0, X.chart1, X.overlap, a)",
			By(curve_zeta.CurveReciprocalRootsExist.Read(x)))
		rootRecurrence := a.Have(
			"the reciprocal product has negative root power sums as its recurrence counts",
			"series_recurrence(complex_ring, "+
				"    λj:num. complex_of_real(«numerator»(j)), "+
				"    λm:num. "+
				"        COND(m = 0, "+
				"            complex_of_real(real_of_num(0)), "+
				"            complex_neg(finite_power_sum(2 * «genus», a, m))))",
			By(
				reciprocalRoots,
				curve_zeta.CurveReciprocalRootsDef.At(R, k, A0, A1, A01, roots),
				finite_spectrum.ReciprocalProductRecurrence.At(d, roots)))
		equal := a.Have(
			"the numerator determines one sequence of recurrence counts",
			"(λm:num. complex_of_real(real_of_int(b(m)))) = "+
				"(λm:num. "+
				"    COND(m = 0, "+
				"        complex_of_real(real_of_num(0)), "+
				"        complex_neg(finite_power_sum(2 * «genus», a, m))))",
			By(
				complexRecurrence,
				rootRecurrence,
				formal_series.RecurrenceDeterminesCounts.Read(complex_field.CommRingOn).At(
					a.TermAs[Fun[Nat, complex_field.Complex]]("λj:num. complex_of_real(«numerator»(j))"),
					a.TermAs[Fun[Nat, complex_field.Complex]]("λm:num. complex_of_real(real_of_int(b(m)))"),
					a.TermAs[Fun[Nat, complex_field.Complex]](
						"λm:num. "+
							"    COND(m = 0, "+
							"        complex_of_real(real_of_num(0)), "+
							"        complex_neg(finite_power_sum(2 * «genus», a, m)))"))))
		traces := a.Have(
			"positive powers have trace given by the point-count formula",
			"∀m:num. 0 < m ⇒ T(m) = «integerQ» ^ m + 1 - int_of_num(«count»(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				positive := b.Assume()
				nonzero := b.Have(
					"the positive exponent is nonzero",
					"m ≠ 0",
					ByArith(positive))
				signed := b.Have(
					"at a positive exponent the signed trace equals the negative power sum",
					"complex_of_real(real_of_int(-T(m))) = complex_neg(finite_power_sum(2 * «genus», a, m))",
					By(equal, traceCountsDef, nonzero))
				powerSum := b.TermAs[complex_field.Complex]("finite_power_sum(2 * «genus», a, m)")
				trace := b.TermAs[Int]("T(m)")
				realPart := b.Have(
					"the real part of the power sum is the trace",
					"real_of_int(T(m)) = re(finite_power_sum(2 * «genus», a, m))",
					By(
						signed,
						int_construction.NegBridge.At(trace),
						complex_field.PartsOfReal.At(b.TermAs[Real]("real_of_int(-T(m))")),
						complex_field.PartsNeg.At(powerSum),
						real_ring.NegNeg))
				count := b.TermAs[Nat]("«count»(m)")
				points := b.Have(
					"taking real parts expresses the point count by the same power sum",
					"real_of_num(«count»(m)) = "+
						"real_of_num(card(X.constants) ^ m + 1) - re(finite_power_sum(2 * «genus», a, m))",
					By(
						closed,
						subfield,
						curve,
						reciprocalRoots,
						positive,
						curve_zeta.PointCountPowerSum.Read(x).At(roots, m),
						complex_field.PartsSub.At(
							b.TermAs[complex_field.Complex]("complex_of_real(real_of_num(card(X.constants) ^ m + 1))"),
							powerSum),
						complex_field.PartsOfReal.At(b.TermAs[Real]("real_of_num(«count»(m))")),
						complex_field.PartsOfReal.At(b.TermAs[Real]("real_of_num(card(X.constants) ^ m + 1)"))))
				value := b.Have(
					"subtract the point count to recover the trace",
					"real_of_int(T(m)) = real_of_num(card(X.constants) ^ m + 1) - real_of_num(«count»(m))",
					ByArith(realPart, points))
				qm := b.TermAs[Nat]("card(X.constants) ^ m")
				b.Show(
					"integer representatives give the trace equality in the integers",
					By(
						value,
						int_construction.RepresentativeInjective.At(
							trace, b.TermAs[Int]("«integerQ» ^ m + 1 - int_of_num(«count»(m))")),
						int_construction.SubBridge.At(
							b.TermAs[Int]("«integerQ» ^ m + 1"), b.TermAs[Int]("int_of_num(«count»(m))")),
						int_construction.AddBridge.At(
							b.TermAs[Int]("«integerQ» ^ m"), b.TermAs[Int]("1")),
						int_pow.OfNumPow.At(q, m),
						int_construction.OfNumBridge.At(qm),
						int_construction.OfNumBridge.At(b.TermAs[Nat]("1")),
						int_construction.OfNumBridge.At(count),
						real_construction.OfNumAdd.At(qm, b.TermAs[Nat]("1"))))
			}))
		a.Show(
			"the companion has the stated reciprocal polynomial, determinant and traces",
			By(tDef, traces, companion, det))
	}),
	Reading: "N(m) is curve_extension_count, the number of points over the extension of degree " +
		"m of the constants. The matrix was built from the zeta function, so the trace formula is " +
		"a statement about the zeta function and says nothing yet of a Frobenius acting on a " +
		"module. At genus zero the matrix is empty, its determinant one and its traces zero. The " +
		"trace formula asks m positive: at m = 0 the trace is 2g and the right side would be 2.",
})}

// ExtensionClassNumberDeterminant — The class number over an extension of the constants is the determinant of I − Cʳ.
var ExtensionClassNumberDeterminant = extensionClassNumberDeterminantThm{family.Add(registry.ProofEntry{
	Name: "ExtensionClassNumberDeterminant", Key: "prop_193ddd00a4b19edf",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "int_of_num(card(«extendedPicZero»(r))) = " +
			"determinant(int_ring, " +
			"    2 * «genus», " +
			"    matrix_sub(int_ring, matrix_identity(int_ring, 2 * «genus»), «companionPower»(r)))",
		Abbrev: Abbrev{
			{Name: "tracePower", Text: "λd:num. λP:(num → num → int). λm:num. " +
				"    matrix_trace(int_ring, d, matrix_pow(int_ring, d, P, m))"},
		},
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		given Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		h := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth, given)
		ext := a.Have(
			"extending the constants gives a smooth curve with q to the r constants",
			"subfield(X.ambient, «composite»(r)) ∧ "+
				"«extendedCurve»(r) ∧ "+
				"card(«constants»(r)) = card(X.constants) ^ r",
			By(M, h, curve_constant_extension.ConstantExtensionCurve.Read(x).At(r)))
		original := a.Have(
			"positive power traces of the companion recover the point counts",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"(∀m:num. "+
				"    0 < m ⇒ "+
				"    «tracePower»(2 * «genus», «companion», m) = «integerQ» ^ m + 1 - int_of_num(«count»(m)))",
			By(M, h, NumeratorCompanionTraces.Read(x)))
		extendedCurve := a.Have(
			"the curve over the constants of q^r elements is a geometric curve",
			"geometric_curve_on(mk_curve(X.ambient, "+
				"        «composite»(r), "+
				"        «constants»(r), "+
				"        «constantChart»(r, X.chart0), "+
				"        «constantChart»(r, X.chart1), "+
				"        «constantChart»(r, X.overlap), "+
				"        X.coordinate))",
			By(h, At(Read(curve_constant_extension.GeometricCurveConstantExtension, x), r)))
		extended := a.Have(
			"the extended companion realizes the extended numerator and gives its point counts",
			"matrix_over(int_ring, 2 * «extendedGenus»(r), «extendedCompanion»(r)) ∧ "+
				"matrix_reciprocal_polynomial(int_ring, 2 * «extendedGenus»(r), «extendedCompanion»(r)) = "+
				"«extendedIntegerNumerator»(r) ∧ "+
				"(∀m:num. "+
				"    0 < m ⇒ "+
				"    «tracePower»(2 * «extendedGenus»(r), «extendedCompanion»(r), m) = "+
				"    int_of_num(card(«constants»(r))) ^ m + 1 - int_of_num(«extendedCount»(r)(m)))",
			By(NumeratorCompanionTraces.Read(extendedCurve)))
		n := a.TermAs[Nat]("2 * «genus»")
		C := a.TermAs[Fun2[Nat, Nat, Int]]("«companion»")
		U := a.TermAs[Fun2[Nat, Nat, Int]]("«companionPower»(r)")
		over := a.Have(
			"the r-th power is an integer matrix",
			"matrix_over(int_ring, 2 * «genus», «companionPower»(r))",
			By(original, matrix.MatrixPowerOver.Read(int_real_lift.CommRingOn).At(n, C, r)))
		counts := a.Have(
			"a further extension of degree m counts the points of degree r times m",
			"∀m:num. 0 < m ⇒ «extendedCount»(r)(m) = «count»(r * m)",
			By(M, h, At(curve_point_count.ExtensionCountBaseChange.Read(x), r)))
		sizes := a.Have(
			"the sizes of the further constant fields agree",
			"∀m:num. int_of_num(card(«constants»(r))) ^ m = «integerQ» ^ (r * m)",
			By(
				ext,
				int_pow.OfNumPow.At(a.TermAs[Nat]("card(X.constants)"), r),
				At(int_pow.PowPow, a.TermAs[Int]("«integerQ»"), r)))
		pos := a.Have(
			"positive extension degrees have positive product",
			"∀m:num. 0 < m ⇒ 0 < r * m",
			ByArith(h, At(nat_order.LessThanMulCancel, r, a.TermAs[Nat]("0")), nat_arith.MulZero.At(r)))
		traces := a.Have(
			"the powered and the extended companions have equal traces at every positive power",
			Statement{
				Binders:    "∀m:num.",
				Hypotheses: []string{"0 < m"},
				Conclusion: "«tracePower»(2 * «genus», «companionPower»(r), m) = " +
					"«tracePower»(2 * «extendedGenus»(r), «extendedCompanion»(r), m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Show(
					"both traces are q to the rm plus one minus the same count",
					By(
						original,
						extended,
						sizes.At(m),
						counts.At(m),
						pos.At(m),
						matrix.MatrixPowerMultiply.Read(int_real_lift.CommRingOn).At(n, C, r, m)))
			}))
		reciprocal := a.Have(
			"trace uniqueness identifies the reciprocal polynomial with the extended numerator",
			"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companionPower»(r)) = "+
				"«extendedIntegerNumerator»(r)",
			By(
				characteristic_zero.IntegerRingCharacteristicZero,
				over,
				extended,
				traces,
				characteristic_polynomial.ReciprocalDeterminedByTraces.Read(int_real_lift.IntegralDomainOn).At(
					n,
					a.TermAs[Nat]("2 * «extendedGenus»(r)"),
					U,
					a.TermAs[Fun2[Nat, Nat, Int]]("«extendedCompanion»(r)"))))
		value := a.Have(
			"the numerator at one gives the extended class number",
			"polynomial_eval(int_add, &0, int_mul, &1, «extendedIntegerNumerator»(r), &1) = "+
				"int_of_num(card(«extendedPicZero»(r)))",
			By(integerNumeratorAtOne.Read(extendedCurve)))
		a.Show(
			"evaluation at one of the same polynomial gives the determinant",
			By(
				value,
				reciprocal,
				over,
				int_real_lift.IntRingDef,
				characteristic_polynomial.ReciprocalPolynomialAtOne.Read(int_real_lift.CommRingOn).At(n, U)))
	}),
	Reading: "The class number is the number of classes of invertible lattice pairs of degree zero, " +
		"card of curve_pic_zero, of the curve with its constants extended; both sides are positive " +
		"integers. r = 0 is excluded: there is no extension of degree zero, and I − C⁰ is the zero matrix.",
})}

// ClassNumberGrowth — For a prime ℓ not dividing q the class number over the extension of degree b·m·ℓ^j has ℓ-adic valuation c + 2g·j, for every b prime to ℓ.
var ClassNumberGrowth = classNumberGrowthThm{family.Add(registry.ProofEntry{
	Name: "ClassNumberGrowth",
	Key:  "prop_71c11a9af027233a",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "∃m c:num. " +
			"    0 < m ∧ " +
			"    (∀j b:num. " +
			"        0 < b ∧ ¬(l ∣ b) ⇒ " +
			"        nat_multiplicity(l, card(«extendedPicZero»(b * m * l ^ j))) = c + 2 * «genus» * j)",
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		given Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		h := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth, given)
		C := a.TermAs[Fun2[Nat, Nat, Int]]("«companion»")
		d := a.TermAs[Nat]("2 * «genus»")
		g := a.TermAs[Nat]("«genus»")
		q := a.TermAs[Nat]("card(X.constants)")
		qg := a.TermAs[Nat]("card(X.constants) ^ «genus»")
		companion := a.Have(
			"the companion is an integer matrix of determinant q to the genus",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus»",
			By(M, h, NumeratorCompanionTraces.Read(x)))
		notDivides := a.Have(
			"the prime does not divide the determinant, which is q to the genus",
			"¬(l ∣ determinant(int_ring, 2 * «genus», «companion»))",
			By(
				h,
				companion,
				nat_prime.PrimeDividesPower.At(l, q, g),
				int_divides.OfNumDivides.At(l, qg),
				int_pow.OfNumPow.At(q, g)))
		sizes := a.Have(
			"positive extension degrees have positive class numbers given by the determinants",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"0 < n",
				},
				Conclusion: "0 < card(«extendedPicZero»(n)) ∧ " +
					"int_of_num(card(«extendedPicZero»(n))) = " +
					"determinant(int_ring, " +
					"    2 * «genus», " +
					"    matrix_sub(int_ring, matrix_identity(int_ring, 2 * «genus»), «companionPower»(n)))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				positiveDegree := b.Assume()
				ext := b.Have(
					"extending the constants gives a subfield and a smooth curve",
					"subfield(X.ambient, «composite»(n)) ∧ «extendedCurve»(n)",
					By(M, h, positiveDegree, curve_constant_extension.ConstantExtensionCurve.Read(x).At(n)))
				extendedField := b.Have(
					"the extended function field is a field",
					"field_on(restrict_field(X.ambient, «composite»(n)))",
					By(ext, field.SubfieldFieldOn.Read(M).At(b.TermAs[Set[A]]("«composite»(n)"))))
				b.Show(
					"the degree-zero class group and the determinant describe this extension",
					By(
						M,
						h,
						positiveDegree,
						ext,
						ExtensionClassNumberDeterminant.Read(x).At(n),
						smooth_curve_riemann_roch.DegreeZeroClassGroupFinite.Read(extendedField).At(
							b.TermAs[Set[A]]("«constants»(n)"),
							b.TermAs[Set[A]]("«constantChart»(n, X.chart0)"),
							b.TermAs[Set[A]]("«constantChart»(n, X.chart1)"),
							b.TermAs[Set[A]]("«constantChart»(n, X.overlap)"),
							t),
						field.RestrictFieldRing))
			}))
		a.Show(
			"apply the determinant growth formula at dimension twice the genus",
			By(
				h,
				companion,
				notDivides,
				sizes,
				characteristic_polynomial.IntegerDeterminantMultiplicityGrowth.At(
					C,
					a.TermAs[Fun[Nat, Nat]]("λn:num. card(«extendedPicZero»(n))"),
					d,
					l)))
	}),
	Reading: "nat_multiplicity(ℓ, n) is the exponent of ℓ in the positive number n. The number m " +
		"depends on the curve and on ℓ; b = 1 gives the growth along the tower of degrees m·ℓ^j, and a " +
		"general b says that the ℓ-part of the class number over a degree prime-to-ℓ times larger is " +
		"the same. At genus zero every class number is one and c = 0. ℓ prime to the number of " +
		"constants cannot be dropped: for a supersingular elliptic curve over the field of p elements " +
		"with p + 1 points every class number is 1 modulo p, so at ℓ = p the exponent is constantly zero.",
})}
