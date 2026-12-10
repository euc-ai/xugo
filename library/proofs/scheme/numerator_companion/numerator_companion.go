// numerator_companion.go — the companion matrix C of the numerator of the zeta
// function, whose powers carry the point counts in their traces; the class
// number over the extension of degree r of the constants as det(I − Cʳ); and
// the growth of its ℓ-adic valuation along the extensions of degree m·ℓʲ.

package numerator_companion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve_riemann_roch"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NumeratorCompanionTraces — the companion matrix realizes the numerator, has determinant q^g, and has the point
// counts in the traces of its powers: the numerator has constant term one and vanishes past 2g, so its companion
// realizes it with determinant its top coefficient, which the functional equation makes q^g. Newton's identities
// make the negative traces a counting sequence of the numerator; the numerator is (1 − T)(1 − qT) times the zeta
// series, so −1 − q^m + N(m) is a counting sequence as well, and a series with constant term one has one counting
// sequence only.
var NumeratorCompanionTraces = numeratorCompanionTracesThm{family.Add(registry.ProofEntry{
	Name: "NumeratorCompanionTraces",
	Key:  "prop_15eccea0fedeca60",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "matrix_over(int_ring, 2 * «genus», «companion») ∧ " +
			"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companion») = «numerator» ∧ " +
			"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus» ∧ " +
			"(∀m:num. " +
			"    0 < m ⇒ " +
			"    matrix_trace(int_ring, 2 * «genus», «companionPower»(m)) = " +
			"    «integerQ» ^ m + 1 - int_of_num(«count»(m)))",
		Abbrev: Abbrev{
			{Name: "zeta", Text: "λn:num. " +
				"    curve_effective_count(«functionRing», " +
				"        X.constants, " +
				"        X.chart0, " +
				"        X.chart1, " +
				"        X.overlap, " +
				"        int_of_num(n))"},
			{Name: "1−T", Text: "vec_sub(int_sub, " +
				"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"    basis_vector(int_of_num(0), int_of_num(1), 1))"},
			{Name: "1−qT", Text: "vec_sub(int_sub, " +
				"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"    vec_scalar_mul(int_mul, «integerQ», basis_vector(int_of_num(0), int_of_num(1), 1)))"},
			{Name: "numeratorCounts", Text: "λm:num. " +
				"    COND(m = 0, int_of_num(0), -int_of_num(1)) + " +
				"    COND(m = 0, int_of_num(0), -(«integerQ» ^ m)) + " +
				"    int_of_num(«count»(m))"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		k, A0, A1, A01 := curveX.Constants, curveX.Chart0, curveX.Chart1, curveX.Overlap
		R := a.TermAs[RingOps[A]]("«functionRing»")
		d := a.TermAs[Nat]("2 * «genus»")
		genus := a.TermAs[Nat]("«genus»")
		p := a.TermAs[Fun[Nat, Int]]("«numerator»")
		C := a.MatAt[Int](d, d, "«companion»")
		minusOne := a.TermAs[Int]("-1")
		one := a.TermAs[Int]("int_of_num(1)")
		q := a.TermAs[Int]("«integerQ»")
		rational := a.Conjuncts(
			curve_zeta.ZetaNumeratorRationality.Read(x),
			"the numerator has constant term one",
			"it is a polynomial",
			"it vanishes past twice the genus",
			"its value at one is the class number")
		bounded := a.Have(
			"the numerator is a vector of length 2g + 1",
			"vec⟨suc(2 * «genus»)⟩(int_of_num(0), «numerator»)",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"an index of at least 2g + 1 lies past twice the genus",
					By(rational[2], past, nat_order.SucLessEqIffLessThan.At(d, i)))
			}))
		companion := a.Have(
			"the companion realizes the numerator and has the signed top coefficient as determinant",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companion») = «numerator» ∧ "+
				"determinant(int_ring, 2 * «genus», «companion») = (-1) ^ (2 * «genus») * «numerator»(2 * «genus»)",
			By(
				int_ring.IntegerRingCarrierUniversal,
				rational[0],
				bounded,
				CurveNumeratorMatrixDef.At(R, k, A0, A1, A01),
				characteristic_polynomial.CompanionReciprocalPolynomial.Read(int_ring.CommRingOn).At(d, p),
				int_pow.IntPowDef.At(minusOne, d)))
		sign := a.Have(
			"the sign (−1)^(2g) is one",
			"(-1) ^ (2 * «genus») = int_of_num(1)",
			By(
				int_pow.IntPowDef.At(minusOne, d),
				comm_ring.NegPowEven.Read(int_ring.CommRing).At(one, genus),
				comm_monoid.IdentityPow.Read(int_ring.MulMonoid).At(d)))
		det := a.Have(
			"the determinant is the top coefficient, which the functional equation makes q to the genus",
			"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus»",
			By(
				sign,
				companion,
				curve_zeta.CurveZetaFunctionalEquation.Read(x),
				int_ring.MulLeftIdentity.At(a.TermAs[Int]("«numerator»(2 * «genus»)"))))
		_, traceDef := a.LetAs[Fun[Nat, Int]](
			"τ", "λm:num. matrix_trace(int_ring, 2 * «genus», «companionPower»(m))")
		negativeTraces, negativeTracesDef := a.LetAs[Fun[Nat, Int]]("β", "λm:num. COND(m = 0, &0, -τ(m))")
		traceRecurrence := a.Have(
			"the numerator has the negative traces as its counting sequence",
			"series_recurrence(int_ring, «numerator», β)",
			By(
				companion,
				traceDef,
				negativeTracesDef,
				characteristic_polynomial.ReciprocalPolynomialTraces.Read(int_ring.CommRingOn).At(d, C)))
		linearFactor := formal_series.RecurrenceLinearFactor.Read(int_ring.CommRingOn)
		factors := a.Conjuncts(
			a.Have(
				"the linear factor 1 − cT has the counting sequence −cᵐ past zero, read at c = 1 and at c = q",
				"series_recurrence(int_ring, «1−T», λm:num. COND(m = 0, int_of_num(0), -int_of_num(1))) ∧ "+
					"series_recurrence(int_ring, «1−qT», λm:num. COND(m = 0, int_of_num(0), -(«integerQ» ^ m)))",
				By(
					a.Simplified(
						linearFactor.At(a.MemberOf[on.Any](one, int_ring.IntegerRingCarrierUniversal.At(one))),
						Fwd(vec_space.SmulOne.Read(int_ring.CommRing)),
						Fwd(comm_monoid.IdentityPow.Read(int_ring.MulMonoid))),
					a.Simplified(
						linearFactor.At(a.MemberOf[on.Any](q, int_ring.IntegerRingCarrierUniversal.At(q))),
						Rev(int_pow.IntPowDef)))),
			"1 − T has the counting sequence −1 past zero",
			"1 − qT has the counting sequence −qᵐ past zero")
		pointRecurrence := a.Have(
			"(1 − T)(1 − qT) times the zeta series is the numerator, so its "+
				"counting sequence adds those of 1 − T and 1 − qT to the point counts",
			"series_recurrence(int_ring, «numerator», «numeratorCounts»)",
			Unfold(curve_zeta.CurveZetaNumeratorDef),
			By(
				factors[0],
				factors[1],
				curve_zeta.ZetaEulerProductAndLogDerivative.Read(x),
				formal_series.RecurrenceProduct.Read(int_ring.CommRingOn).At(
					a.TermAs[Fun[Nat, Int]]("«1−T»"),
					a.TermAs[Fun[Nat, Int]]("«1−qT»"),
					a.TermAs[Fun[Nat, Int]]("λm:num. COND(m = 0, int_of_num(0), -int_of_num(1))"),
					a.TermAs[Fun[Nat, Int]]("λm:num. COND(m = 0, int_of_num(0), -(«integerQ» ^ m))")),
				formal_series.RecurrenceProduct.Read(int_ring.CommRingOn).At(
					a.TermAs[Fun[Nat, Int]]("polynomial_mul(int_add, int_of_num(0), int_mul, «1−T», «1−qT»)"),
					a.TermAs[Fun[Nat, Int]]("«zeta»"),
					a.TermAs[Fun[Nat, Int]](
						"λm:num. "+
							"    COND(m = 0, int_of_num(0), -int_of_num(1)) + COND(m = 0, int_of_num(0), -(«integerQ» ^ m))"),
					a.TermAs[Fun[Nat, Int]]("λm:num. int_of_num(«count»(m))"))))
		equal := a.Have(
			"the numerator determines one counting sequence",
			"β = «numeratorCounts»",
			By(
				traceRecurrence,
				pointRecurrence,
				formal_series.RecurrenceDeterminesCounts.Read(int_ring.CommRingOn).At(
					p, negativeTraces, a.TermAs[Fun[Nat, Int]]("«numeratorCounts»"))))
		traces := a.Have(
			"positive powers have trace given by the point-count formula",
			"∀m:num. 0 < m ⇒ τ(m) = «integerQ» ^ m + 1 - int_of_num(«count»(m))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("m")
				positive := b.Assume()
				nonzero := b.Have(
					"the positive exponent is nonzero",
					"m ≠ 0",
					ByArith(positive))
				signed := b.Have(
					"at a positive exponent the negative trace is the point count less one and less q to the m",
					"-τ(m) = -int_of_num(1) + -(«integerQ» ^ m) + int_of_num(«count»(m))",
					By(equal, negativeTracesDef, nonzero))
				b.Show(
					"so the trace is q to the m plus one less the point count",
					ByArith(signed))
			}))
		a.Show(
			"the companion has the stated reciprocal polynomial, determinant and traces",
			By(traceDef, traces, companion, det))
	}),
	Reading: "N(m) is curve_extension_count, the number of points over the extension of " +
		"degree m of the constants. The matrix was built from the zeta function, so the trace " +
		"formula is a statement about the zeta function and says nothing of a Frobenius acting on " +
		"a module. At genus zero the matrix is empty, its determinant one and its traces zero. " +
		"The trace formula asks m positive: at m = 0 the trace is 2g and the right side would be 2.",
})}

// ExtensionClassNumberDeterminant — the class number of the curve over the extension of degree r of its constants is
// det(I − Cʳ): the traces of the powers of Cʳ are the point counts of the extended curve, and so are the traces of
// the powers of the extended curve's own companion; over ℤ the traces determine the reciprocal polynomial
// (ReciprocalDeterminedByTraces), so the reciprocal polynomial of Cʳ is the numerator of the extended curve. The
// value at one of that numerator is the extended class number, and the value at one of the reciprocal polynomial of
// Cʳ is det(I − Cʳ).
var ExtensionClassNumberDeterminant = extensionClassNumberDeterminantThm{family.Add(registry.ProofEntry{
	Name: "ExtensionClassNumberDeterminant",
	Key:  "prop_193ddd00a4b19edf",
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
		positive Fact,
	) {
		ext := a.Have(
			"extending the constants gives a smooth curve with q to the r constants",
			"subfield(X.ambient, «composite»(r)) ∧ "+
				"«extendedCurve»(r) ∧ "+
				"card(«constants»(r)) = card(X.constants) ^ r",
			By(positive, curve_constant_extension.ConstantExtensionCurve.Read(x).At(r)))
		original := a.Have(
			"positive power traces of the companion recover the point counts",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"(∀m:num. "+
				"    0 < m ⇒ "+
				"    «tracePower»(2 * «genus», «companion», m) = «integerQ» ^ m + 1 - int_of_num(«count»(m)))",
			By(NumeratorCompanionTraces.Read(x)))
		extendedCurve := a.Have(
			"the curve over the constants of q^r elements is a geometric curve",
			"geometric_curve_on(mk_curve(X.ambient, "+
				"        «composite»(r), "+
				"        «constants»(r), "+
				"        «constantChart»(r, X.chart0), "+
				"        «constantChart»(r, X.chart1), "+
				"        «constantChart»(r, X.overlap), "+
				"        X.coordinate))",
			By(positive, curve_constant_extension.GeometricCurveConstantExtension.Read(x).At(r)))
		extended := a.Have(
			"the extended companion realizes the extended numerator and gives its point counts",
			"matrix_over(int_ring, 2 * «extendedGenus»(r), «extendedCompanion»(r)) ∧ "+
				"matrix_reciprocal_polynomial(int_ring, 2 * «extendedGenus»(r), «extendedCompanion»(r)) = "+
				"«extendedNumerator»(r) ∧ "+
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
			By(original, matrix.MatrixPowerOver.Read(int_ring.CommRingOn).At(n, C, r)))
		counts := a.Have(
			"a further extension of degree m counts the points of degree r times m",
			"∀m:num. 0 < m ⇒ «extendedCount»(r)(m) = «count»(r * m)",
			By(positive, At(curve_point_count.ExtensionCountBaseChange.Read(x), r)))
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
			ByArith(positive, At(nat_order.LessThanMulCancel, r, a.TermAs[Nat]("0")), nat_arith.MulZero.At(r)))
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
						matrix.MatrixPowerMultiply.Read(int_ring.CommRingOn).At(n, C, r, m)))
			}))
		reciprocal := a.Have(
			"trace uniqueness identifies the reciprocal polynomial with the extended numerator",
			"matrix_reciprocal_polynomial(int_ring, 2 * «genus», «companionPower»(r)) = «extendedNumerator»(r)",
			By(
				characteristic_zero.IntegerRingCharacteristicZero,
				over,
				extended,
				traces,
				characteristic_polynomial.ReciprocalDeterminedByTraces.Read(int_ring.IntegralDomainOn).At(
					n,
					a.TermAs[Nat]("2 * «extendedGenus»(r)"),
					U,
					a.TermAs[Fun2[Nat, Nat, Int]]("«extendedCompanion»(r)"))))
		value := a.Have(
			"the numerator at one gives the extended class number",
			"polynomial_eval(int_add, &0, int_mul, &1, «extendedNumerator»(r), &1) = "+
				"int_of_num(card(«extendedPicZero»(r)))",
			By(curve_zeta.ZetaNumeratorRationality.Read(extendedCurve)))
		a.Show(
			"evaluation at one of the same polynomial gives the determinant",
			By(
				value,
				reciprocal,
				over,
				int_ring.IntRingDef,
				characteristic_polynomial.ReciprocalPolynomialAtOne.Read(int_ring.CommRingOn).At(n, U)))
	}),
	Reading: "The class number is the number of classes of invertible lattice pairs of degree zero, " +
		"card of curve_pic_zero, of the curve with its constants extended; both sides are positive " +
		"integers. r = 0 is excluded: there is no extension of degree zero, and I − C⁰ is the zero matrix.",
})}

// ClassNumberGrowth — for a prime ℓ not dividing q the class number over the extension of degree b·m·ℓ^j has ℓ-adic
// valuation c + 2g·j, for every b prime to ℓ: ℓ does not divide det C = q^g, the class numbers over the extensions are
// the positive integers det(I − Cʳ), and the growth of the ℓ-adic valuation of such determinants
// (IntegerDeterminantMultiplicityGrowth) applies to them.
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
		primeToQ Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		C := a.TermAs[Fun2[Nat, Nat, Int]]("«companion»")
		d := a.TermAs[Nat]("2 * «genus»")
		g := a.TermAs[Nat]("«genus»")
		q := a.TermAs[Nat]("card(X.constants)")
		qg := a.TermAs[Nat]("card(X.constants) ^ «genus»")
		companion := a.Have(
			"the companion is an integer matrix of determinant q to the genus",
			"matrix_over(int_ring, 2 * «genus», «companion») ∧ "+
				"determinant(int_ring, 2 * «genus», «companion») = «integerQ» ^ «genus»",
			By(NumeratorCompanionTraces.Read(x)))
		notDivides := a.Have(
			"the prime does not divide the determinant, which is q to the genus",
			"¬(l ∣ determinant(int_ring, 2 * «genus», «companion»))",
			By(
				primeToQ,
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
					By(positiveDegree, curve_constant_extension.ConstantExtensionCurve.Read(x).At(n)))
				extendedField := b.Have(
					"the extended function field is a field",
					"field_on(restrict_field(X.ambient, «composite»(n)))",
					By(ext, field.SubfieldFieldOn.Read(M).At(b.TermAs[Set[A]]("«composite»(n)"))))
				b.Show(
					"the degree-zero class group and the determinant describe this extension",
					By(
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
				primeToQ,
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
