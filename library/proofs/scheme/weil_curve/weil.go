// weil.go — the Weil conjectures assembled: for a smooth curve over a finite field,
// for a smooth projective equation curve through its presentation by two charts,
// and for one over every finite field, carried into a closed field holding a
// transcendental point.

package weil_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_zeta"
	"github.com/euc-ai/xugo/library/proofs/scheme/projective_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/projective_presentation"
	"github.com/euc-ai/xugo/library/proofs/scheme/projective_transfer"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// WeilConjecturesOfAgreeingCounts — the predicate weil_conjectures reads its
// count function at positive m only: two count functions N and N₁ that agree
// past 0 satisfy it together, with the same q, g and P. The proof moves each
// clause through the agreement: the four coefficient clauses do not read the
// counts; the coefficient sequences N(m)/m and N₁(m)/m are one function, both
// zero at 0, so the exponential identity is read through that equation; and
// the power sums and the Hasse-Weil bound are stated at positive m, where the
// counts coincide.
var WeilConjecturesOfAgreeingCounts = weilConjecturesOfAgreeingCountsThm{family.Add(registry.ProofEntry{
	Name: "WeilConjecturesOfAgreeingCounts",
	Key:  "prop_5214f4e257eb8e9a",
	Build: family.Theorem(Statement{
		Binders: "∀q g:num. ∀N N₁:(num → num). ∀P:(num → int).",
		Hypotheses: []string{
			"weil_conjectures(q, g, N, P)",
			"∀m:num. 0 < m ⇒ N₁(m) = N(m)",
		},
		Conclusion: "weil_conjectures(q, g, N₁, P)",
		Abbrev: Abbrev{
			{Name: "denominator", Text: "polynomial_mul(real_add, " +
				"    real_of_num(0), " +
				"    real_mul, " +
				"    vec_sub(real_sub, " +
				"        basis_vector(real_of_num(0), real_of_num(1), 0), " +
				"        basis_vector(real_of_num(0), real_of_num(1), 1)), " +
				"    vec_sub(real_sub, " +
				"        basis_vector(real_of_num(0), real_of_num(1), 0), " +
				"        vec_scalar_mul(real_mul, " +
				"            real_of_num(q), " +
				"            basis_vector(real_of_num(0), real_of_num(1), 1))))"},
		},
	}, func(
		a *Argument,
		q, g *Expr[Nat],
		N, N1 *Expr[Fun[Nat, Nat]],
		P *Expr[Fun[Nat, Int]],
		holds, agree Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(holds, WeilConjecturesDef),
			"P is an integer polynomial",
			"with constant term 1",
			"of degree 2g",
			"with leading coefficient q^g",
			"(1 − T)(1 − qT) times the formal exponential of the counts N is P read in ℝ",
			"the coefficients are reciprocal",
			"the reciprocal roots have modulus √q and power sums the counts N",
			"the counts N satisfy the Hasse-Weil bound")
		sameCoefficients := a.Have(
			"the two coefficient sequences agree",
			"(λm:num. COND(m = 0, real_of_num(0), real_of_num(N₁(m)) / real_of_num(m))) = "+
				"(λm:num. COND(m = 0, real_of_num(0), real_of_num(N(m)) / real_of_num(m)))",
			Funext(),
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]()
				b.Cases(b.Term("m = 0"))
				b.When(
					"at 0 both are zero",
					func(c *Argument, zero Fact) {
						c.Show(
							"the conditional takes its first branch on both sides",
							By(zero))
					})
				b.Otherwise(
					"past 0 the counts agree",
					func(c *Argument, nonzero Fact) {
						c.Show(
							"normalized at m ≠ 0, both conditionals take their "+
								"second branch, where the numerators are one count",
							By(Normalized, nonzero, nat_order.PosIffNonzero.At(m), agree.At(m)))
					})
			}))
		roots := a.Have(
			"the power sums of the reciprocal roots give the counts N₁",
			"∃a:(num → complex). "+
				"    (λn:num. complex_of_real(real_of_int(P(n)))) = reciprocal_product(2 * g, a) ∧ "+
				"    (∀i:num. i < 2 * g ⇒ complex_abs(a(i)) = real_sqrt(real_of_num(q))) ∧ "+
				"    (∀m:num. "+
				"        0 < m ⇒ "+
				"        complex_of_real(real_of_num(N₁(m))) = "+
				"        complex_sub(complex_of_real(real_of_num(q ^ m + 1)), finite_power_sum(2 * g, a, m)))",
			Derive(func(b *Argument) {
				spectrum, onRoots := b.UnpackAs[Fun[Nat, Complex]](parts[6], "a")
				rootParts := b.Conjuncts(
					onRoots,
					"P is the product of the 2g factors 1 − a(i)T",
					"each reciprocal root has modulus √q",
					"their power sums give the counts N")
				powerSums := b.Have(
					"the same power sums give the counts N₁",
					Statement{
						Binders:    "∀m:num.",
						Hypotheses: []string{"0 < m"},
						Conclusion: "complex_of_real(real_of_num(N₁(m))) = " +
							"complex_sub(complex_of_real(real_of_num(q ^ m + 1)), finite_power_sum(2 * g, a, m))",
					},
					By(agree, rootParts[2]))
				b.Take(spectrum)
				b.Show(
					"the roots keep their first two properties",
					By(rootParts[0], rootParts[1], powerSums))
			}))
		bound := a.Have(
			"the counts N₁ satisfy the Hasse-Weil bound",
			Statement{
				Binders:    "∀m:num.",
				Hypotheses: []string{"0 < m"},
				Conclusion: "real_abs(real_of_num(N₁(m)) - real_of_num(q ^ m + 1)) ≤ " +
					"real_of_num(2 * g) * real_sqrt(real_of_num(q ^ m))",
			},
			By(agree, parts[7]))
		zeta := a.Have(
			"(1 − T)(1 − qT) times the formal exponential of N₁(m)/m is P read "+
				"in ℝ, the identity for N read through the coefficient sequences",
			"polynomial_mul(real_add, "+
				"    real_of_num(0), "+
				"    real_mul, "+
				"    «denominator», "+
				"    formal_exp_zero(real_ring, "+
				"        λm:num. COND(m = 0, real_of_num(0), real_of_num(N₁(m)) / real_of_num(m)))) = "+
				"(λn:num. real_of_int(P(n)))",
			Simp(Fwd(sameCoefficients)),
			By(parts[4]))
		a.Show(
			"each clause holds at N₁: four never read the counts, the "+
				"rest read them past 0 or through the coefficient sequences",
			Simp(Fwd(WeilConjecturesDef)),
			By(parts[0], parts[1], parts[2], parts[3], zeta, parts[5], roots, bound))
	}),
})}

// FullWeilConjecturesCurves — the Weil conjectures for a smooth curve over a
// finite field k of q elements: its point counts N(m) over the extensions of
// degree m, its genus g and the numerator P of its zeta function satisfy
// weil_conjectures (WeilConjecturesDef), and the series of effective-divisor
// counts, read in ℝ, is the formal exponential of N(m)/m. Rationality and the
// functional equation give the coefficient facts in ℤ, P a polynomial among
// them. The embedding of ℤ in ℝ is a ring homomorphism: it carries the integer
// recurrence of the effective counts to ℝ, where, ℝ having characteristic zero,
// it gives the exponential (formal_series.FormalExpOfCounts read at
// real_field.FieldOn), and the integer product (1 − T)(1 − qT)·Z(T) that defines
// P to the real one. The trace formula supplies the reciprocal roots and the
// Riemann hypothesis their moduli, and the predicate is closed from its
// definition.
var FullWeilConjecturesCurves = fullWeilConjecturesCurvesThm{family.Add(registry.ProofEntry{
	Name: "FullWeilConjecturesCurves",
	Key:  "prop_6ec2119dfbe52d1c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "weil_conjectures(card(X.constants), «genus», «count», «numerator») ∧ " +
			"(λn:num. real_of_int(«effective»(int_of_num(n)))) = " +
			"formal_exp_zero(real_ring, " +
			"    λm:num. COND(m = 0, real_of_num(0), real_of_num(«count»(m)) / real_of_num(m)))",
		Abbrev: Abbrev{
			{Name: "integerBinomial", Text: "λr:int. " +
				"    vec_sub(int_sub, " +
				"        basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"        vec_scalar_mul(int_mul, r, basis_vector(int_of_num(0), int_of_num(1), 1)))"},
			{Name: "realBinomial", Text: "λr:real. " +
				"    vec_sub(real_sub, " +
				"        basis_vector(real_of_num(0), real_of_num(1), 0), " +
				"        vec_scalar_mul(real_mul, r, basis_vector(real_of_num(0), real_of_num(1), 1)))"},
			{Name: "integerDenominator", Text: "polynomial_mul(int_add, " +
				"    int_of_num(0), " +
				"    int_mul, " +
				"    vec_sub(int_sub, " +
				"        basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"        basis_vector(int_of_num(0), int_of_num(1), 1)), " +
				"    «integerBinomial»(int_of_num(card(X.constants))))"},
			{Name: "realDenominator", Text: "polynomial_mul(real_add, " +
				"    real_of_num(0), " +
				"    real_mul, " +
				"    vec_sub(real_sub, " +
				"        basis_vector(real_of_num(0), real_of_num(1), 0), " +
				"        basis_vector(real_of_num(0), real_of_num(1), 1)), " +
				"    «realBinomial»(«q»))"},
		},
	}, func(
		arg *Argument,
		x Fact,
	) {
		rationality := arg.Conjuncts(
			curve_zeta.ZetaNumeratorRationality.Read(x),
			"P has constant term one",
			"P is a polynomial over ℤ",
			"P vanishes past 2g",
			"P at one is the order of the degree-zero class group")
		functional := arg.Conjuncts(
			curve_zeta.CurveZetaFunctionalEquation.Read(x),
			"P has degree exactly 2g",
			"its top coefficient is q^g",
			"its coefficients are reciprocal")
		logarithm := arg.Conjuncts(
			curve_zeta.ZetaEulerProductAndLogDerivative.Read(x),
			"over ℤ the effective-divisor series solves the "+
				"recurrence with the point counts as its counting sequence",
			"its coefficients are those of the Euler product")
		realRing := arg.TermAs[module_record.RingOps[Real]]("real_ring")
		embedding := arg.TermAs[Fun[Int, Real]]("real_of_int")
		carried := arg.Have(
			"the embedding of ℤ in ℝ, a ring homomorphism, carries that recurrence to ℝ",
			"series_recurrence(real_ring, "+
				"    λn:num. real_of_int(«effective»(int_of_num(n))), "+
				"    λm:num. real_of_int(int_of_num(«count»(m))))",
			By(
				logarithm[0],
				real_ring.CommRingOn,
				real_int.RealOfIntRingHom,
				formal_series.RecurrenceRingMap.Read(int_ring.CommRingOn).At(
					realRing,
					embedding,
					arg.TermAs[Fun[Nat, Int]]("λn:num. «effective»(int_of_num(n))"),
					arg.TermAs[Fun[Nat, Int]]("λm:num. int_of_num(«count»(m))"))))
		series := arg.TermAs[Fun[Nat, Real]]("λn:num. real_of_int(«effective»(int_of_num(n)))")
		counts := arg.TermAs[Fun[Nat, Real]]("λm:num. real_of_num(«count»(m))")
		exponential := arg.Have(
			"ℝ having characteristic zero, that series is the formal exponential "+
				"of N(m)/m, a natural count cast to ℝ through ℤ being its cast to ℝ",
			"(λn:num. real_of_int(«effective»(int_of_num(n)))) = "+
				"formal_exp_zero(real_ring, "+
				"    λm:num. COND(m = 0, real_of_num(0), real_of_num(«count»(m)) / real_of_num(m)))",
			By(
				arg.Simplified(carried, Fwd(real_int.OfNumBridge)),
				real_field.RealCharacteristicZero,
				arg.Simplified(
					formal_series.FormalExpOfCounts.Read(real_field.FieldOn).At(series, counts),
					Fwd(real_field.RealFieldRing),
					Fwd(real_ring.AddPowOne))))
		convolution := arg.Have(
			"the embedding carries an integer convolution to the real one",
			"∀u v:(num → int). "+
				"    (λn:num. real_of_int(polynomial_mul(int_add, int_of_num(0), int_mul, u, v, n))) = "+
				"    polynomial_mul(real_add, "+
				"        real_of_num(0), "+
				"        real_mul, "+
				"        λn:num. real_of_int(u(n)), "+
				"        λn:num. real_of_int(v(n)))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Int]]("u")
				v := b.FixAs[Fun[Nat, Int]]("v")
				b.Show(
					"a ring homomorphism on ℤ, whose carrier holds every coefficient, "+
						"carries the convolution of u and v to that of their images",
					By(
						int_ring.IntegerRingCarrierUniversal,
						real_ring.CommRingOn,
						real_int.RealOfIntRingHom,
						polynomial.ConvolutionRingMap.Read(int_ring.CommRingOn).At(realRing, embedding, u, v)))
			}))
		binomial := arg.Have(
			"and the integer binomial 1 − rT to the real binomial at r",
			"∀r:int. (λn:num. real_of_int(«integerBinomial»(r, n))) = «realBinomial»(real_of_int(r))",
			Derive(func(b *Argument) {
				b.FixAs[Int]("r")
				b.Do(Funext())
				b.FixAs[Nat]("n")
				b.Do(Simp(
					Fwd(vec_space.VecSubDef),
					Fwd(vec_space.VecScalarMulDef),
					Fwd(vec_space.BasisVectorDef),
					Fwd(real_int.SubBridge),
					Fwd(real_int.MulBridge)))
				one := real_int.OfNumBridge.At(b.TermAs[Nat]("1"))
				zero := real_int.OfNumBridge.At(b.TermAs[Nat]("0"))
				notZero := b.Unless(
					b.TermAs[Bool]("n = 0"),
					"the constant coefficients are both one",
					Given(func(c *Argument, isZero Fact) {
						c.Do(ByArith(isZero, one, zero))
					}))
				notOne := b.Unless(
					b.TermAs[Bool]("n = 1"),
					"the linear coefficients are both −r",
					Given(func(c *Argument, isOne Fact) {
						c.Do(ByArith(notZero, isOne, one, zero))
					}))
				b.Show(
					"all higher coefficients vanish",
					ByArith(notZero, notOne, zero))
			}))
		unitBinomial := arg.Simplified(
			binomial.At(arg.TermAs[Int]("int_of_num(1)")),
			Fwd(vec_space.SmulOne.Read(int_ring.CommRing)),
			Fwd(real_int.OfNumBridge),
			Fwd(vec_space.SmulOne.Read(real_ring.CommRing)))
		qBinomial := arg.Simplified(
			binomial.At(arg.TermAs[Int]("int_of_num(card(X.constants))")),
			Fwd(real_int.OfNumBridge))
		denominator := arg.Have(
			"so it carries the integer (1 − T)(1 − qT) to the real one",
			"(λn:num. real_of_int(«integerDenominator»(n))) = «realDenominator»",
			By(
				unitBinomial,
				qBinomial,
				convolution.At(
					arg.TermAs[Fun[Nat, Int]](
						"vec_sub(int_sub, "+
							"    basis_vector(int_of_num(0), int_of_num(1), 0), "+
							"    basis_vector(int_of_num(0), int_of_num(1), 1))"),
					arg.TermAs[Fun[Nat, Int]]("«integerBinomial»(int_of_num(card(X.constants)))"))))
		product := arg.Have(
			"read in ℝ, P is (1 − T)(1 − qT) times the effective-divisor "+
				"series: the embedding carries the integer product that defines P",
			"polynomial_mul(real_add, "+
				"    real_of_num(0), "+
				"    real_mul, "+
				"    «realDenominator», "+
				"    λn:num. real_of_int(«effective»(int_of_num(n)))) = "+
				"(λn:num. real_of_int(«numerator»(n)))",
			Unfold(curve_zeta.CurveZetaNumeratorDef),
			By(
				denominator,
				convolution.At(
					arg.TermAs[Fun[Nat, Int]]("«integerDenominator»"),
					arg.TermAs[Fun[Nat, Int]]("λn:num. «effective»(int_of_num(n))"))))
		zeta := arg.Have(
			"so (1 − T)(1 − qT) times the formal exponential of N(m)/m is P read in ℝ",
			"polynomial_mul(real_add, "+
				"    real_of_num(0), "+
				"    real_mul, "+
				"    «realDenominator», "+
				"    formal_exp_zero(real_ring, "+
				"        λm:num. COND(m = 0, real_of_num(0), real_of_num(«count»(m)) / real_of_num(m)))) = "+
				"(λn:num. real_of_int(«numerator»(n)))",
			Simp(Rev(exponential)),
			By(product))
		trace := arg.Conjuncts(
			curve_zeta.CurvePointCountTraceFormula.Read(x),
			"P has a family of 2g reciprocal roots",
			"and every such family computes the point counts and the base changes of P")
		roots := arg.Have(
			"take such a family: P read in ℂ is its product, the Riemann "+
				"hypothesis gives its moduli and the trace formula its power sums",
			"∃a:(num → complex). "+
				"    (λn:num. complex_of_real(real_of_int(«numerator»(n)))) = "+
				"    reciprocal_product(2 * «genus», a) ∧ "+
				"    (∀i:num. i < 2 * «genus» ⇒ complex_abs(a(i)) = real_sqrt(«q»)) ∧ "+
				"    (∀m:num. "+
				"        0 < m ⇒ "+
				"        complex_of_real(real_of_num(«count»(m))) = "+
				"        complex_sub(complex_of_real(real_of_num(card(X.constants) ^ m + 1)), "+
				"            finite_power_sum(2 * «genus», a, m)))",
			Derive(func(b *Argument) {
				a, reciprocal := b.UnpackAs[Fun[Nat, Complex]](trace[0], "a")
				factors := b.Conjuncts(
					b.Unfolded(reciprocal, curve_zeta.CurveReciprocalRootsDef),
					"no reciprocal root is zero",
					"P is the product of the 2g factors 1 − a(i)T")
				moduli := b.Conjuncts(
					GroupPremises(
						reciprocal, RiemannHypothesisGeneralCurves.Read(x).At(a)),
					"each reciprocal root has modulus √q",
					"each zero of P has modulus 1/√q")
				counting := b.Conjuncts(
					GroupPremises(reciprocal, trace[1].At(a)),
					"the point counts are q^m + 1 less the power sums",
					"the product of the roots is q^g",
					"over each extension the numerator has their powers as reciprocal roots",
					"their reversed polynomial vanishes at each of them")
				b.Take(a)
				b.Show(
					"these roots have all three properties",
					By(factors[1], moduli[0], counting[0]))
			}))
		weil := arg.Have(
			"these facts, with the bound in every extension, are the Weil conjectures for the curve",
			"weil_conjectures(card(X.constants), «genus», «count», «numerator»)",
			Simp(Fwd(WeilConjecturesDef)),
			By(
				rationality[1],
				rationality[0],
				functional[0],
				functional[1],
				zeta,
				functional[2],
				roots,
				HasseWeilAllExtensions.Read(x)))
		arg.Show(
			"the conjectures, and the effective-divisor series as the exponential of the counts",
			By(weil, exponential))
	}),
})}

// FullWeilProjectiveEquationCurves — the Weil conjectures for a smooth
// projective curve cut out by equations over a finite field k: the curve has
// a presentation by two charts, of the curve's genus, whose counts are the
// numbers of projective points over the finite extensions of k, and the
// curve's own genus and projective counts satisfy weil_conjectures with the
// presentation's zeta numerator. The presentation's charts carry the
// projective points injectively onto their evaluation points, which the
// presentation counts, so each count of the theorem for the presentation
// reads as a number of projective points; the predicate reads its counts at
// positive degrees only, so it passes from the presentation's data to the
// curve's through that equality of counts and the equality of genera.
var FullWeilProjectiveEquationCurves = fullWeilProjectiveEquationCurvesThm{family.Add(registry.ProofEntry{
	Name: "FullWeilProjectiveEquationCurves",
	Key:  "prop_94c80590c0a3e32",
	Reading: "The transcendental point is the presentation's own need: the function " +
		"field X.functions sits inside M at transcendence degree one over k, so M must " +
		"not be algebraic over k. WeilConjecturesOverFiniteFields discharges it.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀n:num. ∀E:set((num → num) → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"∃u:A. u ∈ M.carrier ∧ ¬algebraic_over(M, k, u)",
			"smooth_projective_equation_curve(M, k, n, E)",
		},
		Conclusion: "∃X:geometric_curve_on(A). " +
			"    X.ambient = M ∧ " +
			"    X.constants = k ∧ " +
			"    curve_genus(restrict_ring(field_ring(M), X.functions), k, X.chart0, X.chart1, X.overlap) = " +
			"    projective_equation_genus(field_ring(M), k, n, E) ∧ " +
			"    (∀m:num. " +
			"        0 < m ⇒ " +
			"        card(«points»(m)) = " +
			"        curve_extension_count(field_ring(M), k, X.chart0, X.chart1, X.overlap, m)) ∧ " +
			"    weil_conjectures(card(k), " +
			"        projective_equation_genus(field_ring(M), k, n, E), " +
			"        λm:num. card(«points»(m)), " +
			"        curve_zeta_numerator(restrict_ring(field_ring(M), X.functions), " +
			"            k, " +
			"            X.chart0, " +
			"            X.chart1, " +
			"            X.overlap))",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(M), card(k))"},
			{Name: "points", Text: "λr:num. " +
				"    projective_equation_points(field_ring(M), k, «constants»(r), n, E)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		n *Expr[Nat],
		E *Expr[Set[Fun[Fun[Nat, Nat], A]]],
		closed, transcendental, curve Fact,
	) {
		// The claim keeps of the presentation what this proof reads.
		X, presented := a.ObtainAs[smooth_curve.CurveModel[A]](
			"the presentation of the curve is a geometric curve X in M over k",
			"∃X:geometric_curve_on(A). "+
				"    X.ambient = M ∧ "+
				"    X.constants = k ∧ "+
				"    curve_genus(restrict_ring(field_ring(M), X.functions), k, X.chart0, X.chart1, X.overlap) = "+
				"    projective_equation_genus(field_ring(M), k, n, E) ∧ "+
				"    (∀r:num. "+
				"        0 < r ⇒ "+
				"        ∃f:((num → A) → prod(bool, A → A)). "+
				"            injective_on(«points»(r), f) ∧ "+
				"            image(f, «points»(r)) = "+
				"            curve_evaluation_points(M, k, «constants»(r), X.coordinate, X.chart0, X.chart1))",
			By(
				closed,
				transcendental,
				curve,
				projective_presentation.SmoothProjectiveBiaffinePresentation.Read(M).At(k, n, E)),
			Named("X"))
		data := a.Conjuncts(
			presented,
			"X is a geometric curve",
			"its ambient field is M",
			"its constants are k",
			"of the curve's genus",
			"and its evaluation points are the curve's projective points")
		x, ambientM, constantsK, genus, carried := data[0], data[1], data[2], data[3], data[4]
		parts := smooth_curve.ReadGeometricCurve(a, x)
		K, A0, A1, A01, t := parts.Functions, parts.Chart0, parts.Chart1, parts.Overlap, parts.Coordinate
		subK := a.Simplified(parts.Subfield, Fwd(ambientM))
		smooth := a.Simplified(parts.Smooth, Fwd(ambientM), Fwd(constantsK))
		smoothDatum := a.Unfolded(smooth, smooth_curve.SmoothFiniteFieldCurveDef)
		count := a.Have(
			"over each extension the curve counts the projective points",
			Statement{
				Binders: "∀m:num.",
				Hypotheses: []string{
					"0 < m",
				},
				Conclusion: "card(«points»(m)) = " +
					"curve_extension_count(field_ring(M), k, X.chart0, X.chart1, X.overlap, m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]()
				positive := b.Assume()
				l := b.TermAs[Set[A]]("«constants»(m)")
				points := b.TermAs[Set[Fun[Nat, A]]]("«points»(m)")
				extension := b.Have(
					"the constants of degree m are a finite subfield of M containing k",
					"subfield(M, «constants»(m)) ∧ k ⊆ «constants»(m) ∧ has_size(«constants»(m), card(k) ^ m)",
					By(
						closed,
						projective_curve.CurveConstantsSubfield.Read(curve),
						projective_curve.CurveConstantsFinite.Read(curve),
						positive,
						finite_field.FiniteConstantsSubfield.Read(M).At(k, m)))
				evaluation := b.Conjuncts(
					b.Have(
						"the charts count the evaluation points",
						"finite(curve_evaluation_points(M, k, «constants»(m), X.coordinate, X.chart0, X.chart1)) ∧ "+
							"card(curve_evaluation_points(M, k, «constants»(m), X.coordinate, X.chart0, X.chart1)) = "+
							"curve_rational_point_count(field_ring(M), k, «constants»(m), X.chart0, X.chart1, X.overlap)",
						By(
							subK,
							smoothDatum,
							extension,
							cardinality.HasSizeDef,
							curve_point_count.EvaluationPointsCount.Read(M).At(K, k, A0, A1, A01, t, l))),
					"the evaluation points are finite",
					"and the charts count them")
				f, bijection := b.UnpackAs[Fun[Fun[Nat, A], Prod[Bool, Fun[A, A]]]](
					GroupPremises(positive, carried.At(m)), "f")
				transport := b.Conjuncts(
					bijection,
					"f is injective on the projective points",
					"and carries them onto the evaluation points")
				finitePoints := b.Have(
					"the projective points are finite, as their injective image is",
					"finite(«points»(m))",
					By(transport[0], transport[1], evaluation[0], finite_set.FiniteImageInjEq.At(f, points)))
				b.Show(
					"the injection keeps the count, and the evaluation points give the curve's",
					CalcEq(
						Leg(
							b.TermAs[Nat]("card(image(f, «points»(m)))"),
							"an injective image has as many points",
							By(transport[0], finitePoints, cardinality.CardImageInj.At(f, points))),
						Leg(
							b.TermAs[Nat](
								"card(curve_evaluation_points(M, k, «constants»(m), X.coordinate, X.chart0, X.chart1))"),
							"which are the evaluation points",
							transport[1].Rw(),
							Basic()),
						Leg(
							b.TermAs[Nat](
								"curve_rational_point_count(field_ring(M), k, «constants»(m), X.chart0, X.chart1, X.overlap)"),
							"which the charts count",
							By(evaluation[1])),
						FinalLeg(
							"which is the count over the extension of degree m",
							ByArith(
								positive,
								curve_point_count.CurveExtensionCountDef.At(
									b.TermAs[module_record.RingOps[A]]("field_ring(M)"), k, A0, A1, A01, m))),
					))
			}))
		weil := a.Conjuncts(
			a.Simplified(FullWeilConjecturesCurves.Read(x), Fwd(ambientM), Fwd(constantsK)),
			"the presentation satisfies the Weil conjectures",
			"and its effective-divisor series is the formal exponential of its counts")
		weilCurve := a.Have(
			"the curve's genus and projective counts satisfy the Weil conjectures "+
				"with the presentation's numerator: the counts agree past 0",
			"weil_conjectures(card(k), "+
				"    projective_equation_genus(field_ring(M), k, n, E), "+
				"    λm:num. card(«points»(m)), "+
				"    curve_zeta_numerator(restrict_ring(field_ring(M), X.functions), "+
				"        k, "+
				"        X.chart0, "+
				"        X.chart1, "+
				"        X.overlap))",
			genus.RwRev(),
			By(weil[0], count, WeilConjecturesOfAgreeingCounts))
		a.Take(X)
		a.Show(
			"the presentation carries the conjectures to the curve",
			By(x, ambientM, constantsK, genus, count, weilCurve))
	}),
})}

// _Fraction is a rational function over a field M on A, a class of pairs of
// polynomials: an element of M(x), whose algebraic closure
// rational_function_field.FunctionFieldClosure builds.
type _Fraction = Set[Prod[Fun[Nat, A], Fun[Nat, A]]]

// WeilConjecturesOverFiniteFields — the Weil conjectures for every smooth
// projective curve over every finite field: a smooth projective equation
// curve over a finite subfield k of an algebraically closed field M
// satisfies weil_conjectures at its own genus and its numbers of projective
// points over the fields of q^m elements, q = |k|, for some numerator P. M
// may be algebraic over k, so the curve is carried along the embedding ι of
// M into the algebraic closure Ω of M(x)
// (rational_function_field.FunctionFieldClosure), whose variable x is
// transcendental over ι(M) and so over ι(k): over Ω the carried curve is
// smooth (projective_transfer.CarriedSmoothCurve) and
// FullWeilProjectiveEquationCurves gives it a numerator P. ι keeps the size
// of k, the genus and every count (projective_transfer.CarriedPointCount,
// projective_transfer.CarriedHilbertFunction), and weil_conjectures reads
// the counts at positive degrees only (WeilConjecturesOfAgreeingCounts), so
// P serves the curve over M.
var WeilConjecturesOverFiniteFields = weilConjecturesOverFiniteFieldsThm{family.Add(registry.ProofEntry{
	Name: "WeilConjecturesOverFiniteFields",
	Key:  "prop_aa06e25edbbedd0f",
	Reading: "M is any algebraically closed field and k any finite subfield of it, so every finite " +
		"field is covered: it embeds in its algebraic closure. k finite and a subfield are conjuncts " +
		"of the curve predicate, smooth_projective_equation_curve: the equations are forms over k, and " +
		"the geometric conditions — a prime ideal, a point, the Jacobian rank — are read over M.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀n:num. ∀E:set((num → num) → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"smooth_projective_equation_curve(M, k, n, E)",
		},
		Conclusion: "∃P:(num → int). " +
			"    weil_conjectures(card(k), " +
			"        projective_equation_genus(field_ring(M), k, n, E), " +
			"        λm:num. " +
			"            card(projective_equation_points(field_ring(M), " +
			"                    k, " +
			"                    finite_constants(field_ring(M), card(k), m), " +
			"                    n, " +
			"                    E)), " +
			"        P)",
		Abbrev: Abbrev{
			{Name: "carriedForms", Text: "λι:(A → B). image(λP:((num → num) → A). λm:(num → num). ι(P(m)), E)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		n *Expr[Nat],
		E *Expr[Set[Fun[Fun[Nat, Nat], A]]],
		closed, curve Fact,
	) {
		Ω, ι, x, closure := a.Unpack3As[
			FieldOps[algebraic_closure.ClosurePoint[_Fraction]],
			Fun[A, algebraic_closure.ClosurePoint[_Fraction]],
			algebraic_closure.ClosurePoint[_Fraction],
		](
			rational_function_field.FunctionFieldClosure.Read(M),
			"Ω",
			"ι",
			"x")
		host := a.Conjuncts(
			closure,
			"Ω is a field",
			"Ω is algebraically closed",
			"ι carries M into Ω as rings",
			"x lies in Ω",
			"x is transcendental over ι(M)")
		fieldΩ, closedΩ, hom, xInΩ, transcendentalOverM := host[0], host[1], host[2], host[3], host[4]
		subK := projective_curve.CurveConstantsSubfield.Read(curve)
		carriedK := a.TermAs[Set[algebraic_closure.ClosurePoint[_Fraction]]]("image(ι, k)")
		carriedE := a.TermAs[Set[Fun[Fun[Nat, Nat], algebraic_closure.ClosurePoint[_Fraction]]]](
			"«carriedForms»(ι)")
		transcendental := a.Have(
			"x is transcendental over ι(k) as well",
			"x ∈ Ω.carrier ∧ ¬algebraic_over(Ω, image(ι, k), x)",
			Derive(func(b *Argument) {
				inside := b.Have(
					"ι(k) is a part of ι(M), k being a subfield of M",
					"image(ι, k) ⊆ image(ι, M.carrier)",
					By(subK, field.SubfieldSubset, set_image.ImageSubset.At(ι, k, b.TermAs[Set[A]]("M.carrier"))))
				b.Show(
					"algebraic over ι(k), x would be algebraic over ι(M)",
					By(
						xInΩ,
						transcendentalOverM,
						inside,
						algebraic_element.AlgebraicOverMono.Read(fieldΩ).At(
							carriedK,
							b.TermAs[Set[algebraic_closure.ClosurePoint[_Fraction]]](
								"image(ι, M.carrier)"),
							x)))
			}))
		smooth := a.Have(
			"carried along ι, the curve is a smooth projective equation curve over Ω, with constants ι(k)",
			"smooth_projective_equation_curve(Ω, image(ι, k), n, «carriedForms»(ι))",
			By(
				closed,
				closedΩ,
				fieldΩ,
				hom,
				curve,
				subK,
				projective_curve.CurveEquationsForms.Read(curve),
				projective_transfer.CarriedSmoothCurve.Read(M).At(Ω, ι, k, n, E)))
		weilΩ := a.Have(
			"over Ω, where x is transcendental over ι(k), the carried curve satisfies the Weil conjectures",
			"∃P:(num → int). "+
				"    weil_conjectures(card(image(ι, k)), "+
				"        projective_equation_genus(field_ring(Ω), image(ι, k), n, «carriedForms»(ι)), "+
				"        λm:num. "+
				"            card(projective_equation_points(field_ring(Ω), "+
				"                    image(ι, k), "+
				"                    finite_constants(field_ring(Ω), card(image(ι, k)), m), "+
				"                    n, "+
				"                    «carriedForms»(ι))), "+
				"        P)",
			By(
				closedΩ,
				transcendental,
				smooth,
				FullWeilProjectiveEquationCurves.Read(fieldΩ).At(carriedK, n, carriedE)))
		polynomials := a.Have(
			"the equations are polynomials over k",
			"E ⊆ polynomial_algebra_ring(restrict_ring(field_ring(M), k), {i:num | i ≤ n}).carrier",
			BySets(curve, projective_curve.CurveEquationsForms, homogeneous_polynomial.FormPolynomial))
		transfer := a.Conjuncts(
			GroupPremises(
				fieldΩ,
				closed,
				hom,
				subK,
				projective_curve.CurveConstantsFinite.Read(curve),
				polynomials,
				projective_transfer.CarriedPointCount.Read(M).At(Ω, ι, k, n, E)),
			"ι keeps the size q of k",
			"and over the field of q^m elements the carried curve has as many points as the curve")
		genus := a.Have(
			"ι keeps the Hilbert function, and with it the genus",
			"projective_equation_genus(field_ring(Ω), image(ι, k), n, «carriedForms»(ι)) = "+
				"projective_equation_genus(field_ring(M), k, n, E)",
			By(
				fieldΩ,
				hom,
				subK,
				polynomials,
				projective_transfer.CarriedHilbertFunction.Read(M).At(Ω, ι, k, n, E)))
		P, carriedWeil := a.UnpackAs[Fun[Nat, Int]](weilΩ, "P")
		sameData := a.Have(
			"ι keeps q and the genus, so P satisfies the conjectures "+
				"at q = |k|, the curve's genus and the counts over Ω",
			"weil_conjectures(card(k), "+
				"    projective_equation_genus(field_ring(M), k, n, E), "+
				"    λm:num. "+
				"        card(projective_equation_points(field_ring(Ω), "+
				"                image(ι, k), "+
				"                finite_constants(field_ring(Ω), card(k), m), "+
				"                n, "+
				"                «carriedForms»(ι))), "+
				"    P)",
			Simp(Rev(transfer[0]), Rev(genus)),
			By(carriedWeil))
		a.Take(P)
		a.Show(
			"the counts over Ω and over M agree past 0, so P serves the curve over M",
			By(sameData, transfer[1], WeilConjecturesOfAgreeingCounts))
	}),
})}
