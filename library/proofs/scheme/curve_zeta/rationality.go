// rationality.go — the numerator of the zeta series, from the class-count tail,
// its functional equation, from the canonical pairing of classes, and its
// counting sequence, the point counts less one and less the powers of q.

package curve_zeta

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/closed_divisor"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve_riemann_roch"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ZetaNumeratorRationality — the numerator of the zeta function of a smooth curve
// over a finite field, the integer series (1 − T)(1 − qT)·Z(T), has constant term
// one, vanishes past degree 2g, so is a polynomial over the integers, and takes
// the class number as its value at one. The effective counts start at one and, the
// divisor index being one, follow the Riemann–Roch tail in every degree from
// 2g − 1 on; these are the hypotheses of the numerator law over the integers, an
// integral domain in which q is not one.
var ZetaNumeratorRationality = zetaNumeratorRationalityThm{family.Add(registry.ProofEntry{
	Name: "ZetaNumeratorRationality",
	Key:  "prop_71d76acca887e4b1",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A).",
		Hypotheses: []string{},
		Conclusion: "«numerator»(0) = int_of_num(1) ∧ " +
			"polynomial_over(int_of_num(0), 𝕌, «numerator») ∧ " +
			"(∀n:num. 2 * «genus» < n ⇒ «numerator»(n) = int_of_num(0)) ∧ " +
			"polynomial_eval(int_add, int_of_num(0), int_mul, int_of_num(1), «numerator», int_of_num(1)) = " +
			"int_of_num(card(«picZero»))",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		inField, curve := curveX.Subfield, curveX.Smooth
		functionField := a.Have(
			"K is a field under M's operations",
			"field_on(restrict_field(X.ambient, X.functions))",
			By(inField, field.SubfieldFieldOn.Read(M).At(K)))
		atLeastTwo := a.Have(
			"k is a finite subfield of M, so it has more than one element",
			"1 < card(X.constants)",
			By(curve, ConstantsAtLeastTwo.Read(functionField).At(k, A0, A1, A01, t)))
		notOne := a.Have(
			"so q is not one",
			"«q» ≠ int_of_num(1)",
			ByArith(atLeastTwo))
		startsAtOne := a.Have(
			"the series of effective counts starts at one",
			"«effective»(int_of_num(0)) = int_of_num(1)",
			By(
				ZetaEulerProductAndLogDerivative.Read(x),
				formal_series.SeriesRecurrenceDef,
				int_ring.IntRingDef))
		riemannRochTail := a.Have(
			"from degree 2g − 1 on the effective counts follow the Riemann–Roch tail",
			Statement{
				Binders:    "∀n:num.",
				Hypotheses: []string{"2 * «genus» ≤ n + 1"},
				Conclusion: "(«q» - int_of_num(1)) * «effective»(int_of_num(n)) = " +
					"int_of_num(card(«picZero»)) * («q» ^ (n + 1 - «genus») - int_of_num(1))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				past := b.Assume()
				multiple := b.Have(
					"the divisor index is one, which divides n",
					"«index» ∣ n",
					By(DegreeOneDivisorExists.Read(x), nat_divides.OneDivides.At(n)))
				b.Show(
					"at a multiple of the index the effective count follows the tail of its h classes",
					By(
						curve,
						multiple,
						past,
						b.Simplified(
							EffectiveCountTail.Read(functionField).At(k, A0, A1, A01, t, n),
							curve_constant_extension.InAmbient)))
			}))
		q := a.TermAs[Int]("«q»")
		h := a.TermAs[Int]("int_of_num(card(«picZero»))")
		numeratorLaw := a.Simplified(
			formal_series.RiemannRochNumerator.Read(int_ring.IntegralDomainOn).At(
				a.MemberOf[on.Any](q, int_ring.IntegerRingCarrierUniversal.At(q)),
				a.MemberOf[on.Any](h, int_ring.IntegerRingCarrierUniversal.At(h)),
				a.TermAs[Nat]("«genus»"),
				a.TermAs[Fun[Nat, Int]]("«zeta»")),
			Rev(int_pow.IntPowDef),
			Fwd(set_basic.InUniv),
			Rev(CurveZetaNumeratorDef))
		numerator := a.Conjuncts(
			a.Have(
				"so the numerator law over the integers applies: the numerator "+
					"vanishes past 2g, has constant term one and takes the value h at one",
				"(∀n:num. 2 * «genus» < n ⇒ «numerator»(n) = int_of_num(0)) ∧ "+
					"«numerator»(0) = int_of_num(1) ∧ "+
					"polynomial_eval(int_add, int_of_num(0), int_mul, int_of_num(1), «numerator», int_of_num(1)) = "+
					"int_of_num(card(«picZero»))",
				By(notOne, startsAtOne, riemannRochTail, numeratorLaw)),
			"it vanishes past 2g",
			"its constant term is one",
			"its value at one is the class number")
		bounded := a.Have(
			"so it is a vector of length 2g + 1",
			"vec⟨suc(2 * «genus»)⟩(int_of_num(0), «numerator»)",
			By(numerator[0], vec_space.VecDef, nat_order.SucLessEqIffLessThan))
		over := a.Have(
			"and so a polynomial over the integers",
			"polynomial_over(int_of_num(0), 𝕌, «numerator»)",
			By(bounded, set_basic.InUniv, polynomial.PolynomialOverDef))
		a.Show(
			"these are the four clauses of the statement",
			By(numerator[1], over, numerator[0], numerator[2]))
	}),
})}

// CanonicalClassCountingSymmetry — for every natural n the class sums
// S(d) = (q − 1)·#eff(d) + h in degrees n − 1 and 2g − 1 − n satisfy
// q^g·S(n − 1) = q^n·S(2g − 1 − n). The divisor index is one, so every degree has
// h classes and S(d) is the sum, over the classes of degree d, of
// (q − 1)·#eff(c) + 1, which on the class of a closed divisor D is q^ℓ(D). The
// complement in the canonical class κ carries the classes of degree n − 1
// one-to-one onto those of degree 2g − 1 − n, the class of D to that of κ − D,
// and Riemann–Roch, ℓ(D) + g = n + ℓ(κ − D), gives q^g·q^ℓ(D) = q^n·q^ℓ(κ − D)
// class by class; summing over the classes is the statement.
var CanonicalClassCountingSymmetry = canonicalClassCountingSymmetryThm{family.Add(registry.ProofEntry{
	Name: "CanonicalClassCountingSymmetry",
	Key:  "prop_35063aad2a46b9bc",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{},
		Conclusion: "«q» ^ «genus» * «classPowerSum»(int_of_num(n) - int_of_num(1)) = " +
			"«q» ^ n * «classPowerSum»(int_of_num(2 * «genus») - int_of_num(1) - int_of_num(n))",
		Abbrev: Abbrev{
			{Name: "lowered", Text: "int_of_num(n) - int_of_num(1)"},
			{Name: "reflected", Text: "int_of_num(2 * «genus») - int_of_num(1) - int_of_num(n)"},
			{Name: "canonical", Text: "curve_canonical_divisor(restrict_field(X.ambient, X.functions), " +
				"    X.constants, " +
				"    X.coordinate, " +
				"    X.chart0, " +
				"    X.chart1, " +
				"    X.overlap)"},
			{Name: "complement", Text: "λc:set(prod(set(A), set(A))). " +
				"    curve_class_mul(«functionRing», " +
				"        X.chart0, " +
				"        X.chart1, " +
				"        «class»(«canonical»), " +
				"        curve_class_inverse(«functionRing», X.chart0, X.chart1, c))"},
			{Name: "inClass", Text: "λc:set(prod(set(A), set(A))). card(«effectiveInClass»(c))"},
			{Name: "classTerm", Text: "λc:set(prod(set(A), set(A))). " +
				"    (card(X.constants) - 1) * card(«effectiveInClass»(c)) + 1"},
			{Name: "complementTerm", Text: "λc:set(prod(set(A), set(A))). «classTerm»(«complement»(c))"},
			{Name: "canonicalMinus", Text: "λD:(prod(set(A), set(A)) → int). λP:prod(set(A), set(A)). " +
				"    «canonical»(P) - D(P)"},
		},
	},
		func(
			a *Argument,
			x Fact,
			n *Expr[Nat],
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			inField, curve := curveX.Subfield, curveX.Smooth
			functionField := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(X.ambient, X.functions))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			dedekind := a.Simplified(
				GroupPremises(curve, closed_divisor.SmoothCurveDedekind.Read(functionField).At(k, A0, A1, A01, t)),
				curve_constant_extension.InAmbient)
			canonical := a.TermAs[_Divisor]("«canonical»")
			model := a.Conjuncts(
				a.Simplified(
					GroupPremises(
						curve, smooth_curve_riemann_roch.CanonicalDivisorModel.Read(functionField).At(k, A0, A1, A01, t)),
					curve_constant_extension.InAmbient),
				"the canonical divisor κ is a closed divisor",
				"its pair is a dualizing model",
				"of degree 2g − 2",
				"and the dual of a closed divisor D has the dimension of the sections of κ − D")
			atLeastTwo := a.Have(
				"the constants are a finite subfield, of at least two elements",
				"1 < card(X.constants)",
				By(curve, ConstantsAtLeastTwo.Read(functionField).At(k, A0, A1, A01, t)))
			sized := a.Have(
				"the divisor index is one, so every degree has h classes",
				"∀d:int. finite(«classes»(d)) ∧ card(«classes»(d)) = card(«picZero»)",
				Derive(func(b *Argument) {
					d := b.FixAs[Int]("d")
					divides := b.Have(
						"the index, one, divides d",
						"int_of_num(«index») ∣ d",
						Simp(Fwd(int_divides.IntDividesDef)),
						Witness(d),
						ByArith(DegreeOneDivisorExists.Read(x)))
					b.Show(
						"and a degree the index divides has h classes",
						By(
							divides,
							b.Simplified(
								GroupPremises(curve, DivisorDegreeClasses.Read(functionField).At(k, A0, A1, A01, t)),
								curve_constant_extension.InAmbient)))
				}))
			counted := a.Have(
				"q − 1 times the effective divisors in the class of a closed divisor E, plus one, is q^ℓ(E)",
				Statement{
					Binders:    "∀E:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{"«divisor»(E)"},
					Conclusion: "«classTerm»(«class»(E)) = card(X.constants) ^ «sections»(E)",
				},
				Derive(func(b *Argument) {
					E := b.FixAs[_Divisor]("E")
					divisor := b.Assume()
					b.Show(
						"the lines of sections count them, and q^ℓ(E) is at least one",
						ByArith(
							atLeastTwo,
							curve,
							divisor,
							b.Simplified(
								EffectiveDivisorsInClass.Read(functionField).At(k, A0, A1, A01, t, E),
								curve_constant_extension.InAmbient),
							nat_order.PowPositive.At(b.TermAs[Nat]("card(X.constants)"), b.TermAs[Nat]("«sections»(E)"))))
				}))
			lowered := a.TermAs[Int]("«lowered»")
			pointwise := a.Have(
				"q^g times the term of a class of degree n − 1 is q^n times the term of its complement",
				Statement{
					Binders:    "∀c:set(prod(set(A), set(A))).",
					Hypotheses: []string{"c ∈ «classes»(«lowered»)"},
					Conclusion: "card(X.constants) ^ «genus» * «classTerm»(c) = " +
						"card(X.constants) ^ n * «complementTerm»(c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[_Class]("c")
					D, represented := b.ObtainAs[_Divisor](
						"c is the class of a closed divisor D of degree n − 1",
						"∃D:prod(set(A), set(A)) → int. «divisor»(D) ∧ «degree»(D) = «lowered» ∧ «class»(D) = c",
						By(
							b.Assume(),
							b.Simplified(
								GroupPremises(curve, InDegreeClasses.Read(functionField).At(k, A0, A1, A01, t, lowered, c)),
								curve_constant_extension.InAmbient)))
					given := b.Conjuncts(
						represented,
						"D is a closed divisor",
						"of degree n − 1",
						"c is its class")
					canonicalMinusD := b.TermAs[_Divisor]("«canonicalMinus»(D)")
					divisorCanonicalMinusD := b.Have(
						"κ − D is a closed divisor",
						"«divisor»(«canonicalMinus»(D))",
						By(
							model[0],
							given[0],
							dedekind,
							b.Simplified(
								closed_divisor.ClosedDivisorSub.Read(functionField).At(k, A0, A1, A01, t, canonical, D),
								curve_constant_extension.InAmbient)))
					complementary := b.Have(
						"the complement of c is the class of κ − D",
						"«complement»(c) = «class»(«canonicalMinus»(D))",
						given[2].RwRev(),
						By(
							curve,
							model[0],
							given[0],
							b.Simplified(
								smooth_curve_riemann_roch.ClassOfDifference.Read(functionField).At(k, A0, A1, A01, t, canonical, D),
								curve_constant_extension.InAmbient)))
					atD := b.Have(
						"so the term of c is q^ℓ(D)",
						"«classTerm»(c) = card(X.constants) ^ «sections»(D)",
						By(counted.At(D), given[2], given[0]))
					atComplement := b.Have(
						"and the term of its complement is q^ℓ(κ − D)",
						"«complementTerm»(c) = card(X.constants) ^ «sections»(«canonicalMinus»(D))",
						By(counted.At(canonicalMinusD), complementary, divisorCanonicalMinusD))
					riemannRoch := b.Have(
						"Riemann–Roch for D, of degree n − 1: ℓ(D) − ℓ(κ − D) = n − g",
						"«genus» + «sections»(D) = n + «sections»(«canonicalMinus»(D))",
						ByArith(
							given[1],
							curve,
							given[0],
							b.Simplified(
								smooth_curve_riemann_roch.RiemannRochClosedDivisors.Read(functionField).At(k, A0, A1, A01, t, D),
								curve_constant_extension.InAmbient)))
					size := b.TermAs[Nat]("card(X.constants)")
					b.Show(
						"so both sides are q^(g + ℓ(D))",
						By(
							atD,
							atComplement,
							riemannRoch,
							nat_arith.PowAdd.At(size, b.TermAs[Nat]("«genus»"), b.TermAs[Nat]("«sections»(D)")),
							nat_arith.PowAdd.At(size, n, b.TermAs[Nat]("«sections»(«canonicalMinus»(D))"))))
				}))
			reflection := a.Have(
				"κ has degree 2g − 2, so κ less a divisor of degree n − 1 has degree 2g − 1 − n",
				"«degree»(«canonical») - «lowered» = «reflected»",
				ByArith(model[2]))
			bijection := a.Conjuncts(
				a.Have(
					"the complement in κ carries the classes of degree "+
						"n − 1 one-to-one onto those of degree 2g − 1 − n",
					"injective_on(«classes»(«lowered»), «complement») ∧ "+
						"image(«complement», «classes»(«lowered»)) = «classes»(«reflected»)",
					By(
						reflection,
						curve,
						model[0],
						a.Simplified(
							ClassComplementBijection.Read(functionField).At(k, A0, A1, A01, t, canonical, lowered),
							curve_constant_extension.InAmbient))),
				"the complement is one-to-one on the classes of degree n − 1",
				"its image is the classes of degree 2g − 1 − n")
			classesBelow := a.TermAs[Set[_Class]]("«classes»(«lowered»)")
			complement := a.TermAs[Fun[_Class, _Class]]("«complement»")
			classTerm := a.TermAs[Fun[_Class, Nat]]("«classTerm»")
			complementTerm := a.TermAs[Fun[_Class, Nat]]("«complementTerm»")
			throughImage := a.Have(
				"a sum over the image of a one-to-one map runs over its source",
				"sum(image(«complement», «classes»(«lowered»)), «classTerm») = "+
					"sum(«classes»(«lowered»), «classTerm» ∘ «complement»)",
				By(bijection[0], nat_sum.Image.At(classesBelow, complement, classTerm)))
			reindexed := a.Have(
				"so the classes of degree 2g − 1 − n sum their terms "+
					"as the complements of the classes of degree n − 1",
				"sum(«classes»(«reflected»), «classTerm») = sum(«classes»(«lowered»), «complementTerm»)",
				bijection[1].RwRev(),
				throughImage.Rw(),
				Unfold(functions.ComposeApply))
			inClass := a.TermAs[Fun[_Class, Nat]]("«inClass»")
			lessOne := a.Have(
				"q is more than one, so the natural number q − 1 casts to the integer q − 1",
				"int_of_num(card(X.constants) - 1) = «q» - int_of_num(1)",
				ByArith(atLeastTwo, int_embed.OfNumSub.At(a.TermAs[Nat]("1"), a.TermAs[Nat]("card(X.constants)"))))
			classSums := a.Have(
				"in every degree d, (q − 1)·a(d) + h is the sum over the classes "+
					"of degree d of (q − 1)·#eff(c) + 1, the q^ℓ of each class",
				"∀d:int. «classPowerSum»(d) = int_of_num(sum(«classes»(d), «classTerm»))",
				Derive(func(b *Argument) {
					d := b.FixAs[Int]("d")
					classes := b.TermAs[Set[_Class]]("«classes»(d)")
					counts := b.Conjuncts(
						sized.At(d),
						"finitely many classes have degree d",
						"namely h")
					split := b.Have(
						"each term is q − 1 times the effective divisors in its class, plus one",
						"sum(«classes»(d), «classTerm») = "+
							"(card(X.constants) - 1) * sum(«classes»(d), «inClass») + card(«picZero»)",
						ByArith(
							counts[0],
							counts[1],
							nat_sum.ScalarLeft.At(b.TermAs[Nat]("card(X.constants) - 1"), inClass, classes),
							nat_sum.Add.At(
								b.TermAs[Fun[_Class, Nat]]("λc:set(prod(set(A), set(A))). (card(X.constants) - 1) * «inClass»(c)"),
								b.TermAs[Fun[_Class, Nat]]("λc:set(prod(set(A), set(A))). 1"),
								classes),
							nat_sum.SumOfOnes.At(classes)))
					b.Show(
						"and the effective count of degree d is the sum of the effective divisors over its classes",
						split.Rw(),
						By(
							b.Simplified(
								GroupPremises(curve, EffectiveCountOverClasses.Read(functionField).At(k, A0, A1, A01, t, d)),
								curve_constant_extension.InAmbient),
							int_embed.OfNumAdd.At(
								b.TermAs[Nat]("(card(X.constants) - 1) * sum(«classes»(d), «inClass»)"),
								b.TermAs[Nat]("card(«picZero»)")),
							int_embed.OfNumMul.At(
								b.TermAs[Nat]("card(X.constants) - 1"),
								b.TermAs[Nat]("sum(«classes»(d), «inClass»)")),
							lessOne))
				}))
			below := a.Conjuncts(
				sized.At(lowered),
				"finitely many classes have degree n − 1",
				"namely h")
			genus := a.TermAs[Nat]("«genus»")
			size := a.TermAs[Nat]("card(X.constants)")
			summed := a.Have(
				"summed over the classes of degree n − 1, q^g times their terms "+
					"is q^n times the terms of the classes of degree 2g − 1 − n",
				"card(X.constants) ^ «genus» * sum(«classes»(«lowered»), «classTerm») = "+
					"card(X.constants) ^ n * sum(«classes»(«reflected»), «classTerm»)",
				CalcEq(
					Leg(
						a.TermAs[Nat]("sum(«classes»(«lowered»), "+
							"    λc:set(prod(set(A), set(A))). card(X.constants) ^ «genus» * «classTerm»(c))"),
						"q^g enters the sum",
						By(
							below[0],
							nat_sum.ScalarLeft.At(a.TermAs[Nat]("card(X.constants) ^ «genus»"), classTerm, classesBelow))),
					Leg(
						a.TermAs[Nat]("sum(«classes»(«lowered»), "+
							"    λc:set(prod(set(A), set(A))). card(X.constants) ^ n * «complementTerm»(c))"),
						"class by class, by Riemann–Roch",
						By(
							pointwise,
							nat_sum.Congruence.At(
								classesBelow,
								a.TermAs[Fun[_Class, Nat]]("λc:set(prod(set(A), set(A))). "+
									"    card(X.constants) ^ «genus» * «classTerm»(c)"),
								a.TermAs[Fun[_Class, Nat]]("λc:set(prod(set(A), set(A))). "+
									"    card(X.constants) ^ n * «complementTerm»(c)")))),
					Leg(
						a.TermAs[Nat]("card(X.constants) ^ n * sum(«classes»(«lowered»), «complementTerm»)"),
						"q^n leaves the sum",
						By(
							below[0],
							nat_sum.ScalarLeft.At(a.TermAs[Nat]("card(X.constants) ^ n"), complementTerm, classesBelow))),
					FinalLeg(
						"and the complements are the classes of degree 2g − 1 − n",
						By(reindexed))))
			a.Show(
				"the two class sums are these sums, cast to the integers",
				classSums.At(lowered).Rw(),
				classSums.At(a.TermAs[Int]("«reflected»")).Rw(),
				By(
					summed,
					int_embed.OfNumMul.At(
						a.TermAs[Nat]("card(X.constants) ^ «genus»"),
						a.TermAs[Nat]("sum(«classes»(«lowered»), «classTerm»)")),
					int_embed.OfNumMul.At(
						a.TermAs[Nat]("card(X.constants) ^ n"),
						a.TermAs[Nat]("sum(«classes»(«reflected»), «classTerm»)")),
					int_pow.OfNumPow.At(size, genus),
					int_pow.OfNumPow.At(size, n)))
		}),
})}

// CurveZetaFunctionalEquation — the numerator of the zeta function of a smooth
// curve over a finite field has degree exactly 2g, its top coefficient is q^g,
// and its coefficients pair across 2g by powers of q. The sums σ(m) =
// (q − 1)·#eff(m − 1) + h, with σ(0) = h, are the class sums in degree m − 1,
// negative degrees holding no effective divisor, so the canonical class-count
// symmetry gives q^g·σ(m) = q^m·σ(2g − m) for every m; that is the hypothesis of
// coefficient reciprocity over the integers, which gives the pairing. At n = 0
// the constant term one makes the top coefficient q^g, which does not vanish.
// Vanishing past 2g, the numerator is a vector of length 2g + 1, and a polynomial
// of that length whose coefficient at 2g is not zero has degree exactly 2g, the
// genus-zero case included.
var CurveZetaFunctionalEquation = curveZetaFunctionalEquationThm{family.Add(registry.ProofEntry{
	Name: "CurveZetaFunctionalEquation",
	Key:  "prop_b3610779bfb31d0a",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A).",
		Hypotheses: []string{},
		Conclusion: "polynomial_degree(int_of_num(0), «numerator») = 2 * «genus» ∧ " +
			"«numerator»(2 * «genus») = «q» ^ «genus» ∧ " +
			"(∀n:num. " +
			"    n ≤ 2 * «genus» ⇒ «q» ^ «genus» * «numerator»(n) = «q» ^ n * «numerator»(2 * «genus» - n))",
		Abbrev: Abbrev{
			{Name: "σ", Text: "λm:num. " +
				"    COND(m = 0, " +
				"        int_of_num(card(«picZero»)), " +
				"        («q» - int_of_num(1)) * «effective»(int_of_num(m - 1)) + int_of_num(card(«picZero»)))"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		inField, curve := curveX.Subfield, curveX.Smooth
		rational := a.Conjuncts(
			GroupPremises(ZetaNumeratorRationality.Read(x)),
			"the numerator has constant term one",
			"it is a polynomial over the integers",
			"it vanishes past 2g",
			"its value at one is the class number")
		functionField := a.Have(
			"K is a field under M's operations",
			"field_on(restrict_field(X.ambient, X.functions))",
			By(inField, field.SubfieldFieldOn.Read(M).At(K)))
		atLeastTwo := a.Have(
			"k is a finite subfield of M, so it has more than one element",
			"1 < card(X.constants)",
			By(curve, ConstantsAtLeastTwo.Read(functionField).At(k, A0, A1, A01, t)))
		noNegative := a.Have(
			"no effective divisor has negative degree",
			"∀d:int. d < int_of_num(0) ⇒ «effective»(d) = int_of_num(0)",
			By(CurveEffectiveCountDef))
		shifted := a.Have(
			"σ(m) is the class sum in degree m − 1",
			"∀m:num. «σ»(m) = «classPowerSum»(int_of_num(m) - int_of_num(1))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Cases(b.Term("m = 0"))
				b.When(
					"at m = 0 both sides are h, no effective divisor having degree −1",
					func(c *Argument, zero Fact) {
						c.Show(
							"σ(0) is h, and the class sum in degree −1 counts no effective divisor",
							ByArith(zero, noNegative.At(c.TermAs[Int]("int_of_num(m) - int_of_num(1)"))))
					})
				b.Otherwise(
					"past zero the subtraction of one is exact",
					func(c *Argument, positive Fact) {
						cast := c.Have(
							"m − 1 casts to the integer m − 1",
							"int_of_num(m - 1) = int_of_num(m) - int_of_num(1)",
							ByArith(positive, int_embed.OfNumSub.At(c.TermAs[Nat]("1"), m)))
						c.Show(
							"so σ(m) is the class sum at m − 1",
							By(positive, cast))
					})
			}))
		reflected := a.Have(
			"σ(2g − m) is the class sum in degree 2g − 1 − m",
			"∀m:num. "+
				"    «σ»(2 * «genus» - m) = "+
				"    «classPowerSum»(int_of_num(2 * «genus») - int_of_num(1) - int_of_num(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Cases(b.Term("2 * «genus» < m"))
				b.When(
					"past 2g both sides are h",
					func(c *Argument, past Fact) {
						c.Show(
							"2g − m is 0, where σ is h, and 2g − 1 − m is a negative degree",
							ByArith(
								past,
								noNegative.At(c.TermAs[Int]("int_of_num(2 * «genus») - int_of_num(1) - int_of_num(m)"))))
					})
				b.Otherwise(
					"up to 2g the subtraction 2g − m is exact",
					func(c *Argument, within Fact) {
						c.Show(
							"so σ(2g − m) is the class sum at 2g − m − 1",
							ByArith(
								within,
								shifted.At(c.TermAs[Nat]("2 * «genus» - m")),
								int_embed.OfNumSub.At(m, c.TermAs[Nat]("2 * «genus»"))))
					})
			}))
		symmetric := a.Have(
			"so the canonical class-count symmetry pairs σ across 2g",
			"∀m:num. «q» ^ «genus» * «σ»(m) = «q» ^ m * «σ»(2 * «genus» - m)",
			a.ForEach(func(m *Expr[Nat]) Action {
				return By(shifted.At(m), reflected.At(m), CanonicalClassCountingSymmetry.Read(x).At(m))
			}))
		nonzero := a.Have(
			"q is not zero",
			"«q» ≠ int_of_num(0)",
			ByArith(atLeastTwo))
		notOne := a.Have(
			"nor one",
			"«q» ≠ int_of_num(1)",
			ByArith(atLeastTwo))
		q := a.TermAs[Int]("«q»")
		h := a.TermAs[Int]("int_of_num(card(«picZero»))")
		genus := a.TermAs[Nat]("«genus»")
		reciprocity := a.Have(
			"coefficient reciprocity over the integers pairs the coefficients of the numerator across 2g",
			"∀n:num. n ≤ 2 * «genus» ⇒ «q» ^ «genus» * «numerator»(n) = «q» ^ n * «numerator»(2 * «genus» - n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				low := b.Assume()
				b.Show(
					"its hypotheses are the symmetry of σ, q being neither zero nor one, and n ≤ 2g",
					By(
						nonzero,
						notOne,
						symmetric,
						low,
						b.Simplified(
							formal_series.RiemannRochReciprocity.Read(int_ring.IntegralDomainOn).At(
								b.MemberOf[on.Any](q, int_ring.IntegerRingCarrierUniversal.At(q)),
								b.MemberOf[on.Any](h, int_ring.IntegerRingCarrierUniversal.At(h)),
								genus,
								b.TermAs[Fun[Nat, Int]]("«zeta»"),
								n),
							Rev(int_pow.IntPowDef),
							Fwd(set_basic.InUniv),
							Rev(CurveZetaNumeratorDef))))
			}))
		top := a.Have(
			"at n = 0 the constant term one makes the top coefficient q^g",
			"«numerator»(2 * «genus») = «q» ^ «genus»",
			ByArith(reciprocity.At(a.TermAs[Nat]("0")), rational[0]))
		positive := a.Have(
			"which is a positive power, so it does not vanish",
			"«numerator»(2 * «genus») ≠ int_of_num(0)",
			ByArith(top, atLeastTwo, int_pow.PowPos.At(q, genus)))
		bounded := a.Have(
			"the numerator vanishes past 2g, so it is a vector of length 2g + 1",
			"vec⟨suc(2 * «genus»)⟩(int_of_num(0), «numerator»)",
			By(rational[2], vec_space.VecDef, nat_order.SucLessEqIffLessThan))
		degree := a.Have(
			"hence 2g is the index of its last nonzero coefficient",
			"polynomial_degree(int_of_num(0), «numerator») = 2 * «genus»",
			By(rational[1], bounded, positive, polynomial.DegreeExact))
		a.Show(
			"these are the three clauses of the statement",
			By(degree, top, reciprocity))
	}),
})}

// NumeratorCountingSequence — the numerator of the zeta function has the counting
// sequence N(m) − 1 − q^m past zero: it is (1 − T)(1 − qT) times the zeta series,
// whose counting sequence is the point counts, and each linear factor 1 − cT adds
// −c^m. At zero all three sequences vanish, there being no points over an extension
// of degree zero.
var NumeratorCountingSequence = numeratorCountingSequenceThm{family.Add(registry.ProofEntry{
	Name: "NumeratorCountingSequence",
	Key:  "prop_c951ec3e8b6be5c9",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "series_recurrence(int_ring, " +
			"    «numerator», " +
			"    λm:num. COND(m = 0, int_of_num(0), int_of_num(«count»(m)) - int_of_num(1) - «q» ^ m))",
		Abbrev: Abbrev{
			{Name: "1−T", Text: "vec_sub(int_sub, " +
				"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"    basis_vector(int_of_num(0), int_of_num(1), 1))"},
			{Name: "1−qT", Text: "vec_sub(int_sub, " +
				"    basis_vector(int_of_num(0), int_of_num(1), 0), " +
				"    vec_scalar_mul(int_mul, «q», basis_vector(int_of_num(0), int_of_num(1), 1)))"},
			{Name: "productCounts", Text: "λm:num. " +
				"    COND(m = 0, int_of_num(0), -int_of_num(1)) + " +
				"    COND(m = 0, int_of_num(0), -(«q» ^ m)) + " +
				"    int_of_num(«count»(m))"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		k, A0, A1, A01 := curveX.Constants, curveX.Chart0, curveX.Chart1, curveX.Overlap
		one := a.TermAs[Int]("int_of_num(1)")
		q := a.TermAs[Int]("«q»")
		linearFactor := formal_series.RecurrenceLinearFactor.Read(int_ring.CommRingOn)
		factors := a.Conjuncts(
			a.Have(
				"the linear factor 1 − cT has the counting sequence −cᵐ past zero, read at c = 1 and at c = q",
				"series_recurrence(int_ring, «1−T», λm:num. COND(m = 0, int_of_num(0), -int_of_num(1))) ∧ "+
					"series_recurrence(int_ring, «1−qT», λm:num. COND(m = 0, int_of_num(0), -(«q» ^ m)))",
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
		oneFactor, qFactor := factors[0], factors[1]
		pointRecurrence := a.Have(
			"(1 − T)(1 − qT) times the zeta series is the numerator, so its "+
				"counting sequence adds those of 1 − T and 1 − qT to the point counts",
			"series_recurrence(int_ring, «numerator», «productCounts»)",
			Unfold(CurveZetaNumeratorDef),
			By(
				oneFactor,
				qFactor,
				ZetaEulerProductAndLogDerivative.Read(x),
				formal_series.RecurrenceProduct.Read(int_ring.CommRingOn).At(
					a.TermAs[Fun[Nat, Int]]("«1−T»"),
					a.TermAs[Fun[Nat, Int]]("«1−qT»"),
					a.TermAs[Fun[Nat, Int]]("λm:num. COND(m = 0, int_of_num(0), -int_of_num(1))"),
					a.TermAs[Fun[Nat, Int]]("λm:num. COND(m = 0, int_of_num(0), -(«q» ^ m))")),
				formal_series.RecurrenceProduct.Read(int_ring.CommRingOn).At(
					a.TermAs[Fun[Nat, Int]]("polynomial_mul(int_add, int_of_num(0), int_mul, «1−T», «1−qT»)"),
					a.TermAs[Fun[Nat, Int]]("«zeta»"),
					a.TermAs[Fun[Nat, Int]](
						"λm:num. COND(m = 0, int_of_num(0), -int_of_num(1)) + COND(m = 0, int_of_num(0), -(«q» ^ m))"),
					a.TermAs[Fun[Nat, Int]]("λm:num. int_of_num(«count»(m))"))))
		fieldRing := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		combined := a.Have(
			"the three sequences add to N(m) − 1 − q^m",
			"«productCounts» = "+
				"λm:num. COND(m = 0, int_of_num(0), int_of_num(«count»(m)) - int_of_num(1) - «q» ^ m)",
			Funext(),
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Cases(b.TermAs[Bool]("m = 0"))
				b.When(
					"at zero all three vanish",
					func(c *Argument, zero Fact) {
						c.Show(
							"there are no points over an extension of degree zero",
							ByArith(zero, curve_point_count.CurveExtensionCountDef.At(fieldRing, k, A0, A1, A01, m)))
					})
				b.Otherwise(
					"past zero the point count is reduced by one and by q^m",
					func(c *Argument, nonzero Fact) {
						c.Show(
							"so the sum is N(m) − 1 − q^m",
							ByArith(nonzero))
					})
			}))
		a.Show(
			"so the numerator has the counting sequence N(m) − 1 − q^m",
			By(pointRecurrence, combined))
	}),
})}
