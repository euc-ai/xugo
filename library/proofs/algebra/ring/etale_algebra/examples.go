package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardEtaleExamples — two standard étale extensions of a subring S of the
// field: S with a nonzero element a of S inverted, and S[θ] for θ with θⁿ and
// n·1 units of S, an n-th root of a unit when n is a unit. The first adjoins
// the root 0 of x and inverts a, x′ = 1 being a unit; the second adjoins θ as
// a root of xⁿ − θⁿ, whose derivative n·θⁿ⁻¹ at θ is a unit of S[θ].
var StandardEtaleExamples = standardEtaleExamplesThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleExamples",
	Key:  "prop_1029a054b3465508",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀S:set(A). ∀a θ:A. ∀n:num.",
		Hypotheses: []string{
			"subring(field_ring(F), S)",
		},
		Conclusion: "(a ∈ S ∧ a ≠ F.zero ⇒ " +
			"    standard_etale_extension(F, S, ring_away(field_ring(F), S, a))) ∧ " +
			"(θ ∈ F.carrier ∧ " +
			"    ring_unit(restrict_ring(field_ring(F), S), monoid_pow(F.mul, F.one, θ, n)) ∧ " +
			"    ring_unit(restrict_ring(field_ring(F), S), monoid_pow(F.add, F.zero, F.one, n)) ⇒ " +
			"    standard_etale_extension(F, S, polynomial_image(field_ring(F), S, θ)))",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		S *Expr[Set[A]],
		a, θ *Expr[A],
		n *Expr[Nat],
		base Fact,
	) {
		arg.Do(SplitConj(
			Case(
				"invert a nonzero element",
				Derive(func(b *Argument) {
					standardEtaleLocalization(b, F, S, a, base)
				})),
			Case(
				"adjoin a root of a unit",
				Derive(func(b *Argument) {
					standardEtaleRoot(b, F, S, θ, n, base)
				})),
		))
	}),
})}

func standardEtaleLocalization(
	arg *Argument,
	F field.FieldFact[on.F],
	S *Expr[Set[A]],
	a *Expr[A],
	base Fact,
) {
	conditions := arg.Conjuncts(
		arg.Assume(),
		"the denominator lies in S",
		"the denominator is nonzero")
	ring := field.RingOn.Read(F)
	fieldRing := arg.TermAs[RingOps[A]]("field_ring(F)")
	zero, one := arg.TermAs[A]("F.zero"), arg.TermAs[A]("F.one")
	zeroIndex, oneIndex := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")
	zeroIn := comm_ring.ZeroIn.Read(ring)
	ringS := arg.Have(
		"S carries the restricted ring operations",
		"comm_ring_on(restrict_ring(field_ring(F), S))",
		By(base, comm_ring.SubringRingOn.Read(ring).At(S)))
	imageZero := arg.Have(
		"adjoining zero leaves S",
		"polynomial_image(field_ring(F), S, F.zero) = S",
		BySets(
			base,
			ringS,
			zeroIn,
			comm_ring.SubringZero.At(fieldRing, S),
			algebraic_element.PolynomialImageLeast.Read(F).At(S, S, zero),
			algebraic_element.PolynomialImageSubring.Read(F).AsFact().At(S, zero)))
	ringAway := arg.Have(
		"the localization carries the restricted ring operations",
		"comm_ring_on(restrict_ring(field_ring(F), ring_away(field_ring(F), S, a)))",
		By(
			base,
			conditions[0],
			ring,
			ring_away.RingAwaySubring.At(fieldRing, S, a),
			comm_ring.SubringRingOn.Read(ring).At(arg.TermAs[Set[A]]("ring_away(field_ring(F), S, a)"))))
	derivativeValue := arg.Have(
		"the derivative of x is 1·x⁰, whose value at zero is one",
		"polynomial_eval(polynomial_derivative(basis_vector(1)), F.zero) = F.one",
		ByArith(
			F,
			zeroIn,
			comm_ring.OneIn.Read(ring),
			comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(ring)).AsFact().At(one, oneIndex),
			comm_monoid.MonoidPowDef,
			polynomial.DerivativeBasisVector.Read(ring).At(oneIndex),
			polynomial.BasisVectorOver.Read(ring).At(zeroIndex),
			At(
				polynomial_evaluation.EvalScalar.Read(ring),
				arg.TermAs[A]("monoid_pow(F.add, F.zero, F.one, 1)"),
				zero,
				arg.TermAs[Fun[Nat, A]]("basis_vector(0)")),
			At(polynomial_evaluation.EvalBasisVector.Read(ring), zeroIndex, zero)))
	arg.Do(Unfold(StandardEtaleExtensionDef), SplitConj(
		Case(
			"the base is S",
			By(base)),
		Case(
			"use zero as the root and invert a",
			Derive(func(b *Argument) {
				b.Take(zero)
				b.Take(b.TermAs[Fun[Nat, A]]("basis_vector(1)"))
				b.Take(a)
				b.Do(SplitConjAll(
					Case(
						"zero is in F",
						By(zeroIn)),
					Case(
						"x has coefficients in S",
						By(polynomial.BasisVectorOver.Read(ringS).At(oneIndex))),
					Case(
						"x is monic",
						Derive(func(c *Argument) {
							degree := c.Have(
								"x has degree one",
								"polynomial_degree(basis_vector(1)) = 1",
								By(field.OneNotZeroOn.Read(F), polynomial.DegreeBasisVector.Read(ring).At(oneIndex)))
							c.Show(
								"its leading coefficient is one",
								Unfold(polynomial.PolynomialMonicDef),
								ByArith(degree, vec_space.BasisVectorDef.At(zero, one, oneIndex, oneIndex)))
						})),
					Case(
						"x vanishes at zero",
						ByArith(
							F,
							zeroIn,
							At(polynomial_evaluation.EvalBasisVector.Read(ring), oneIndex, zero),
							comm_monoid.MonoidPowDef)),
					Case(
						"a lies in S with zero adjoined",
						By(Normalized, imageZero, conditions[0])),
					Case(
						"a is nonzero",
						By(conditions[1])),
					Case(
						"adjoining zero before localization leaves the same ring",
						By(Normalized, imageZero)),
					Case(
						"the derivative is a unit in the localization",
						By(derivativeValue, ring_ideal.OneUnit.Read(ringAway))),
				))
			})),
	))
}

func standardEtaleRoot(
	arg *Argument,
	F field.FieldFact[on.F],
	S *Expr[Set[A]],
	θ *Expr[A],
	n *Expr[Nat],
	base Fact,
) {
	hyp := arg.Conjuncts(
		arg.Assume(),
		"θ is in F",
		"θⁿ is a unit in S",
		"n times one is a unit in S")
	ring := field.RingOn.Read(F)
	fieldRing := arg.TermAs[RingOps[A]]("field_ring(F)")
	zero := arg.TermAs[A]("F.zero")
	one := arg.TermAs[A]("F.one")
	zeroIndex := arg.TermAs[Nat]("0")
	u, uDef := arg.LetAs[A]("u", "monoid_pow(F.mul, F.one, θ, n)")
	c, cDef := arg.LetAs[A]("c", "monoid_pow(F.add, F.zero, F.one, n)")
	B, bDef := arg.LetAs[Set[A]]("B", "polynomial_image(field_ring(F), S, θ)")
	uUnit := arg.Conjuncts(
		arg.Unfolded(hyp[1], ring_ideal.RingUnitDef),
		"u lies in S",
		"u is invertible")
	cUnit := arg.Conjuncts(
		arg.Unfolded(hyp[2], ring_ideal.RingUnitDef),
		"c lies in S",
		"c is invertible")
	ui, uiEq := arg.UnpackAs[A](uUnit[1], "v")
	ci, ciEq := arg.UnpackAs[A](cUnit[1], "w")
	insideField := arg.Have(
		"S lies in the field",
		"S ⊆ F.carrier",
		By(base, comm_ring.SubringSubset.At(fieldRing, S)))
	uInF := arg.Have(
		"u is a field element",
		"u ∈ F.carrier",
		BySets(insideField, uUnit[0]))
	cInF := arg.Have(
		"c is a field element",
		"c ∈ F.carrier",
		BySets(insideField, cUnit[0]))
	ciInF := arg.Have(
		"the inverse of c in S lies in F",
		"w ∈ F.carrier",
		BySets(insideField, ciEq))
	positive := arg.Have(
		"a unit sum of ones has positive length",
		"0 < n",
		ByArith(F, ciInF, cDef, ciEq, field.OneNotZeroOn.Read(F), comm_monoid.MonoidPowDef))
	adjoin := arg.Conjuncts(
		arg.Have(
			"B is the subring obtained by adjoining θ",
			"subring(field_ring(F), B) ∧ S ⊆ B ∧ θ ∈ B",
			By(
				Normalized,
				bDef,
				base,
				hyp[0],
				algebraic_element.PolynomialImageSubring.Read(F).AsFact().At(S, θ))),
		"B is a subring",
		"S lies in B",
		"θ lies in B")
	ringS := arg.Have(
		"S carries the restricted ring operations",
		"comm_ring_on(restrict_ring(field_ring(F), S))",
		By(base, comm_ring.SubringRingOn.Read(ring).At(S)))
	ringB := arg.Have(
		"B carries the restricted ring operations",
		"comm_ring_on(restrict_ring(field_ring(F), B))",
		By(adjoin[0], comm_ring.SubringRingOn.Read(ring).At(B)))
	oneIn := arg.Have(
		"B contains one",
		"F.one ∈ B",
		By(adjoin[0], comm_ring.SubringOne.At(fieldRing, B)))
	p, pDef := arg.LetAs[Fun[Nat, A]]("p", "basis_vector(n) - u • basis_vector(0)")
	linearTerm := arg.TermAs[Fun[Nat, A]]("basis_vector(n)")
	constTerm := arg.TermAs[Fun[Nat, A]]("u • basis_vector(0)")
	unitPoly := arg.TermAs[Fun[Nat, A]]("basis_vector(0)")
	over := arg.Have(
		"both terms are polynomials over S",
		"polynomial_over(S, p)",
		By(
			Normalized,
			pDef,
			uUnit[0],
			polynomial.BasisVectorOver.Read(ringS).At(n),
			polynomial.BasisVectorOver.Read(ringS).At(zeroIndex),
			At(module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(ringS)), u, unitPoly),
			At(comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(ringS)), linearTerm, constTerm)))
	coefficients := Simp(
		Fwd(pDef),
		Fwd(vec_space.VecSubDef),
		Fwd(vec_space.VecScalarMulDef),
		Fwd(vec_space.BasisVectorDef))
	leading := arg.Have(
		"the coefficient of xⁿ is one",
		"p(n) = F.one",
		coefficients,
		ByArith(F, positive, uInF))
	vanishes := arg.Have(
		"p vanishes past n",
		"vec⟨suc(n)⟩(p)",
		Unfold(vec_space.VecDef),
		Derive(func(b *Argument) {
			b.FixAs[Nat]("i")
			past := b.Assume()
			b.Show(
				"both terms have zero coefficient here",
				coefficients,
				ByArith(F, past, positive, uInF))
		}))
	degree := arg.Have(
		"p has degree n",
		"polynomial_degree(p) = n",
		By(over, leading, vanishes, field.OneNotZeroOn.Read(F), polynomial.DegreeExact.At(zero, S, p, n)))
	powerValue := arg.Have(
		"the xⁿ term has value u at θ",
		"polynomial_eval(basis_vector(n), θ) = u",
		By(hyp[0], uDef, At(polynomial_evaluation.EvalBasisVector.Read(ring), n, θ)))
	constantValue := arg.Have(
		"the constant term also has value u",
		"polynomial_eval(u • basis_vector(0), θ) = u",
		ByArith(
			F,
			uInF,
			hyp[0],
			polynomial.BasisVectorOver.Read(ring).At(zeroIndex),
			comm_monoid.MonoidPowDef,
			At(polynomial_evaluation.EvalBasisVector.Read(ring), zeroIndex, θ),
			At(polynomial_evaluation.EvalScalar.Read(ring), u, θ, unitPoly)))
	difference := arg.Have(
		"the value of p is the difference of these two values",
		"polynomial_eval(p, θ) = u - u",
		By(
			pDef,
			uInF,
			hyp[0],
			powerValue,
			constantValue,
			polynomial.BasisVectorOver.Read(ring).At(n),
			polynomial.BasisVectorOver.Read(ring).At(zeroIndex),
			At(module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(ring)), u, unitPoly),
			At(polynomial_evaluation.EvalSub.Read(ring), linearTerm, constTerm, θ)))
	selfDifference := arg.Have(
		"the two values cancel",
		"u - u = F.zero",
		ByArith(F, uInF))
	root := arg.Have(
		"θ is a root of p",
		"polynomial_eval(p, θ) = F.zero",
		By(difference, selfDifference))
	predecessor := arg.Have(
		"the derivative exponent is the predecessor of n",
		"suc(n - 1) = n",
		ByArith(positive))
	m := arg.TermAs[Nat]("n - 1")
	terms := arg.Have(
		"the coefficients of xⁿ and of u·x⁰ lie in F",
		"∀i:num. basis_vector(n, i) ∈ F.carrier ∧ (u • basis_vector(0))(i) ∈ F.carrier",
		By(
			uInF,
			polynomial.BasisVectorOver.Read(ring).At(n),
			polynomial.BasisVectorOver.Read(ring).At(zeroIndex),
			polynomial.PolynomialOverDef,
			vec_space.VecScalarMulDef,
			comm_ring.MulIn.Read(ring)))
	derivative := arg.Have(
		"the derivative is c times x to the preceding power",
		"polynomial_derivative(p) = c • basis_vector(n - 1)",
		CalcEq(
			Leg(
				arg.Term("c • basis_vector(n - 1) - vec_zero"),
				"the derivative of the difference: xⁿ gives n·xⁿ⁻¹, the constant nothing",
				By(
					pDef,
					cDef,
					terms,
					polynomial.DerivativeSub.Read(ring).At(linearTerm, constTerm),
					polynomial.DerivativeBasisVector.Read(ring).At(n),
					polynomial.DerivativeConstant.Read(ring).At(arg.MemberOf[on.F](u, uInF)))),
			FinalLeg(
				"less the zero polynomial",
				By(
					cInF,
					polynomial.BasisVectorOver.Read(ring).At(m),
					polynomial.PolynomialOverDef,
					vec_space.VecScalarMulDef,
					comm_ring.MulIn.Read(ring),
					vec_space.SubZeroOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("c • basis_vector(n - 1)"))))))
	derivativePower := arg.TermAs[A]("monoid_pow(F.mul, F.one, θ, n - 1)")
	derivativeValue := arg.Have(
		"the derivative at θ is c times the preceding power of θ",
		"polynomial_eval(polynomial_derivative(p), θ) = c * monoid_pow(F.mul, F.one, θ, n - 1)",
		By(
			derivative,
			cInF,
			hyp[0],
			polynomial.BasisVectorOver.Read(ring).At(m),
			At(polynomial_evaluation.EvalBasisVector.Read(ring), m, θ),
			At(
				polynomial_evaluation.EvalScalar.Read(ring), c, θ, arg.TermAs[Fun[Nat, A]]("basis_vector(n - 1)"))))
	oneMore := arg.Have(
		"one more factor θ gives u",
		"θ * monoid_pow(F.mul, F.one, θ, n - 1) = u",
		By(predecessor, uDef, comm_monoid.MonoidPowDef))
	previousPowerInB := arg.Have(
		"the preceding power stays in B",
		"monoid_pow(F.mul, F.one, θ, n - 1) ∈ B",
		By(adjoin[2], At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringB)), θ, m)))
	inversesInB := arg.Conjuncts(
		arg.Have(
			"c and both inverses also lie in B",
			"c ∈ B ∧ w ∈ B ∧ v ∈ B",
			BySets(adjoin[1], cUnit[0], ciEq, uiEq)),
		"c lies in B",
		"its inverse lies in B",
		"the inverse of u lies in B")
	bInF := arg.Have(
		"B lies in the field",
		"B ⊆ F.carrier",
		By(adjoin[0], comm_ring.SubringSubset.At(fieldRing, B)))
	powerAndInverseInF := arg.Have(
		"the preceding power and the inverse of u lie in F",
		"v ∈ F.carrier ∧ monoid_pow(F.mul, F.one, θ, n - 1) ∈ F.carrier",
		BySets(bInF, inversesInB[2], previousPowerInB))
	product := arg.Have(
		"regroup the derivative and its proposed inverse",
		"c * monoid_pow(F.mul, F.one, θ, n - 1) * (θ * v * w) = "+
			"(c * w) * ((θ * monoid_pow(F.mul, F.one, θ, n - 1)) * v)",
		ByArith(F, cInF, ciInF, hyp[0], powerAndInverseInF))
	pairs := arg.Have(
		"the two products are one",
		"(c * w) * ((θ * monoid_pow(F.mul, F.one, θ, n - 1)) * v) = F.one",
		ByArith(F, ciEq, uiEq, oneMore))
	arg.Do(Simp(Fwd(StandardEtaleExtensionDef)), SplitConj(
		Case(
			"the base is S",
			By(base)),
		Case(
			"use p with no further localization",
			Derive(func(b *Argument) {
				b.Take(θ)
				b.Take(p)
				b.Take(one)
				b.Do(SplitConjAll(
					Case(
						"θ lies in F",
						By(hyp[0])),
					Case(
						"p is over S",
						By(over)),
					Case(
						"p is monic",
						Unfold(polynomial.PolynomialMonicDef),
						By(Normalized, degree, leading)),
					Case(
						"p vanishes at θ",
						By(root)),
					Case(
						"one lies in B",
						By(Normalized, oneIn, bDef)),
					Case(
						"one is nonzero",
						By(field.OneNotZeroOn.Read(F))),
					Case(
						"inverting one leaves B",
						ByArith(F, adjoin[0], oneIn, bDef, ring_away.AwayOfUnit.Read(F).At(B, one, one))),
					Case(
						"the derivative is invertible",
						Derive(func(d *Argument) {
							d.Do(Simp(Fwd(derivativeValue)), Unfold(ring_ideal.RingUnitDef), SplitConj(
								Case(
									"the derivative value lies in B",
									By(inversesInB[0], previousPowerInB, At(comm_ring.MulIn.Read(ringB), c, derivativePower))),
								Case(
									"multiply by θ times the two inverse units",
									Derive(func(e *Argument) {
										e.Take(e.TermAs[A]("θ * v * w"))
										e.Do(SplitConj(
											Case(
												"the product lies in B",
												By(
													adjoin[2],
													inversesInB[1],
													inversesInB[2],
													At(comm_ring.MulIn.Read(ringB), θ, ui),
													At(comm_ring.MulIn.Read(ringB), e.TermAs[A]("θ * v"), ci))),
											Case(
												"the product inverts the derivative",
												By(product, pairs)),
										))
									})),
							))
						})),
				))
			})),
	))
}
