package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerDedekindMultiplier — the unramified half of the Kummer–Dedekind
// criterion: let θ in T be a root of a monic polynomial p over a subring
// S ⊆ T, and let m be a maximal ideal of T over a maximal ideal of S at which
// θ is a simple root of p, p′(θ) ∉ m. Then some c in S[θ] off m multiplies
// S[θ] ∩ m into the ideal of T that m ∩ S generates. Modulo m, the minimal
// polynomial μ of θ over the residue field K of S divides the reduction of
// p, p̄ = μ·r, and r(θ̄) ≠ 0 because p̄′(θ̄) = μ′(θ̄)·r(θ̄); c lifts r. For
// G(θ) in m, μ divides Ḡ = μ·ē, so G·H and p·E reduce alike, and
// c·G(θ) = (G·H − p·E)(θ) lies in the ideal the coefficients of G·H − p·E
// generate, inside (m ∩ S)T.
var KummerDedekindMultiplier = kummerDedekindMultiplierThm{family.Add(registry.ProofEntry{
	Name: "KummerDedekindMultiplier",
	Key:  "prop_24fad15d813ad0c1",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀S T m:set(A). ∀θ:A. ∀p:(num → A).",
		Hypotheses: []string{
			"subring(field_ring(F), S)",
			"subring(field_ring(F), T)",
			"S ⊆ T",
			"θ ∈ T",
			"polynomial_over(S, p)",
			"polynomial_monic(p)",
			"polynomial_eval(p, θ) = F.zero",
			"maximal_ideal(«ringT», m)",
			"maximal_ideal(«ringS», m ∩ S)",
			"polynomial_eval(polynomial_derivative(p), θ) ∉ m",
		},
		Conclusion: "∃c:A. " +
			"    c ∈ polynomial_image(field_ring(F), S, θ) ∧ " +
			"    c ∉ m ∧ " +
			"    (∀x:A. " +
			"        x ∈ polynomial_image(field_ring(F), S, θ) ∧ x ∈ m ⇒ c * x ∈ ideal_span(«ringT», m ∩ S))",
		Abbrev: Abbrev{
			{Name: "ringS", Text: "restrict_ring(field_ring(F), S)"},
			{Name: "ringT", Text: "restrict_ring(field_ring(F), T)"},
			// The residue field T/m, the projection onto it, and the image of S
			// there, the residue field of m ∩ S.
			{Name: "κ", Text: "ideal_quotient_field(«ringT», m)"},
			{Name: "π", Text: "ideal_quotient_projection(«ringT», m)"},
			{Name: "K", Text: "image(«π», S)"},
			// Reduction of a polynomial modulo m, evaluation at the residue of θ,
			// and the minimal polynomial of that residue over K.
			{Name: "red", Text: "λq:(num → A). λi:num. «π»(q(i))"},
			{Name: "at", Text: "λq:(num → set(A)). " +
				"    polynomial_eval(«κ».add, «κ».zero, «κ».mul, «κ».one, q, «π»(θ))"},
			{Name: "μ", Text: "minimal_polynomial(«κ», «K», «π»(θ))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		S, T, m *Expr[Set[A]],
		θ *Expr[A],
		p *Expr[Fun[Nat, A]],
		h Fact,
	) {
		g := a.Conjuncts(
			h,
			"S is a subring",
			"T is a subring",
			"S lies in T",
			"θ lies in T",
			"p is over S",
			"p is monic",
			"θ is a root of p",
			"m is maximal in T",
			"m ∩ S is maximal in S",
			"θ is a simple root modulo m")
		subringS, subringT, sInT, θInT, pOverS, monic, root, maximalT, maximalS, simple :=
			g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8], g[9]
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		ringT := a.TermAs[RingOps[A]]("«ringT»")
		residueRing := a.TermAs[RingOps[Set[A]]]("field_ring(«κ»)")
		residueField := a.TermAs[FieldOps[Set[A]]]("«κ»")
		projection := a.TermAs[Fun[A, Set[A]]]("«π»")
		residues := a.TermAs[Set[Set[A]]]("«K»")
		θBar := a.TermAs[Set[A]]("«π»(θ)")
		μ := a.TermAs[Fun[Nat, Set[A]]]("«μ»")
		rings := a.Conjuncts(
			a.Have(
				"S and T are commutative rings",
				"comm_ring_on(«ringT») ∧ comm_ring_on(«ringS»)",
				By(subringS, subringT, comm_ring.SubringRingOn.Read(field.RingOn.Read(F)))),
			"T is a commutative ring",
			"S is a commutative ring")
		commT, commS := rings[0], rings[1]
		θm := a.MemberOf[on.Any](θ, θInT)

		// The residue field of m and the projection onto it.
		ideal := a.Have(
			"m is an ideal of T",
			"ring_ideal(«ringT», m)",
			By(maximalT, ring_ideal.MaximalIdealIdeal))
		κField := a.Have(
			"T/m is a field",
			"field_on(«κ»)",
			By(maximalT, commT, quotient_ring.QuotientFieldOn))
		κRing := field.RingOn.Read(κField)
		homT := a.Have(
			"the projection onto T/m is a ring homomorphism",
			"ring_homomorphism(«ringT», field_ring(«κ»), «π»)",
			By(ideal, commT, quotient_ring.ProjectionHomomorphism, quotient_ring.IdealQuotientFieldRing))
		zerosT := a.Have(
			"the projection vanishes on T exactly at m",
			"∀x:A. x ∈ T ⇒ («π»(x) = «κ».zero ⇔ x ∈ m)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"the coset of x is m exactly when x lies in m",
					By(
						Normalized,
						xIn,
						ideal,
						commT,
						quotient_ring.IdealQuotientProjectionDef.At(ringT, m, x),
						quotient_ring.CosetEqIdealIff.Read(commT).At(m, b.MemberOf[on.Any](x, xIn))))
			}))
		inT := a.Have(
			"S is a subring of T",
			"subring(«ringT», S)",
			By(subringS, sInT, comm_ring.SubringRestrict.At(fieldRing, S, T)))
		homS := a.Have(
			"so is the projection restricted to S",
			"ring_homomorphism(«ringS», field_ring(«κ»), «π»)",
			By(
				Normalized,
				homT,
				inT,
				ring_homomorphism.RingHomRestrictSource.At(ringT, residueRing, projection, S),
				module_record.RestrictRingTwice.At(fieldRing, T, S)))
		zerosS := a.Have(
			"and it vanishes on S exactly at m ∩ S",
			"∀x:A. x ∈ S ⇒ («π»(x) = «κ».zero ⇔ x ∈ m ∩ S)",
			BySets(zerosT, sInT))
		residueSubfield := a.Have(
			"the image K of S is a subfield of T/m, the residue field of m ∩ S",
			"subfield(«κ», «K»)",
			By(
				κField,
				homS,
				maximalS,
				zerosS,
				ring_homomorphism.MaximalKernelImageSubfield.Read(commS).At(
					residueField, projection, a.TermAs[Set[A]]("m ∩ S"))))
		θBarIn := a.Have(
			"the residue of θ lies in T/m",
			"«π»(θ) ∈ «κ».carrier",
			By(homT, θInT, ring_homomorphism.MapIn))
		θBarm := a.MemberOf[on.Any](θBar, θBarIn)
		pOverT := a.Have(
			"p is over T",
			"polynomial_over(T, p)",
			By(pOverS, sInT, polynomial.PolynomialOverMono))

		// The reduction of p is a nonzero polynomial over K with the root θ̄.
		pK := a.Have(
			"the reduction of p is over K",
			"polynomial_over(«κ».zero, «K», «red»(p))",
			By(
				homS,
				pOverS,
				polynomial_evaluation.CoefficientMapOverImage.Read(commS).At(residueRing, projection, p)))
		pRoot := a.Have(
			"and vanishes at θ̄",
			"«at»(«red»(p)) = «κ».zero",
			By(
				homT,
				pOverT,
				θInT,
				root,
				polynomial_evaluation.EvalAlongHomomorphism.At(ringT, residueRing, projection, p, θ),
				ring_homomorphism.MapZero))
		pNonzero := a.Have(
			"and is not zero, its leading coefficient reducing to one",
			"«red»(p) ≠ vec_zero(«κ».zero)",
			By(
				monic,
				homT,
				κField,
				polynomial.PolynomialMonicDef,
				ring_homomorphism.MapOne,
				field.OneNotZeroOn.Read(κField),
				vec_space.VecZeroDef))
		algebraic := a.Have(
			"so θ̄ is algebraic over K",
			"algebraic_over(«κ», «K», «π»(θ))",
			By(pK, pNonzero, pRoot, algebraic_element.AlgebraicOverDef.At(residueField, residues, θBar)))
		minimal := a.Conjuncts(
			GroupPremises(
				residueSubfield,
				algebraic,
				algebraic_element.MinimalPolynomialSpec.Read(κField).At(residues, θBarm)),
			"μ is over K",
			"μ is monic",
			"θ̄ is a root of μ",
			"μ has the least degree")
		μOverK, μRoot := minimal[0], minimal[2]
		r, factor := a.ObtainAs[Fun[Nat, Set[A]]](
			"μ divides the reduction of p",
			"∃r:(num → set(A)). "+
				"    polynomial_over(«κ».zero, «K», r) ∧ "+
				"    «red»(p) = polynomial_mul(«κ».add, «κ».zero, «κ».mul, «μ», r)",
			By(
				residueSubfield,
				algebraic,
				pK,
				pRoot,
				algebraic_element.MinimalPolynomialDivides.Read(κField).At(
					residues, θBarm, a.TermAs[Fun[Nat, Set[A]]]("«red»(p)")),
				polynomial_division.PolynomialDividesDef))
		rParts := a.Conjuncts(
			factor,
			"r is over K",
			"the reduction of p is μ r")
		rOverK, pFactor := rParts[0], rParts[1]

		// r does not vanish at θ̄: θ̄ is a simple root of the reduction of p.
		derivativeOverT := a.Have(
			"p′ is over T",
			"polynomial_over(T, polynomial_derivative(p))",
			By(pOverT, polynomial.DerivativeOverCarrier.Read(commT)))
		pDerivative := a.TermAs[Fun[Nat, A]]("polynomial_derivative(p)")
		derivative := a.Have(
			"the projection carries p′(θ) to the derivative of the reduction at θ̄",
			"«π»(polynomial_eval(polynomial_derivative(p), θ)) = "+
				"«at»(polynomial_derivative(«κ».add, «κ».zero, «κ».mul, «κ».one, «red»(p)))",
			By(
				homT,
				pOverT,
				derivativeOverT,
				θInT,
				polynomial_evaluation.EvalAlongHomomorphism.At(ringT, residueRing, projection, pDerivative, θ),
				polynomial_evaluation.CoefficientMapDerivative.At(ringT, residueRing, projection, p)))
		simpleBar := a.Have(
			"p′(θ) lies off m, so its residue is not zero",
			"«π»(polynomial_eval(polynomial_derivative(p), θ)) ≠ «κ».zero",
			By(
				simple,
				zerosT,
				derivativeOverT,
				θInT,
				polynomial_evaluation.EvalIn.Read(commT).At(pDerivative, θm)))
		overκ := a.Have(
			"μ and r are polynomials over T/m",
			"polynomial_over(«κ».zero, «κ».carrier, «μ») ∧ polynomial_over(«κ».zero, «κ».carrier, r)",
			By(μOverK, rOverK, residueSubfield, field.SubfieldSubset, polynomial.PolynomialOverMono))
		atRoot := a.Have(
			"at the root θ̄ of μ the derivative of μ r is μ′(θ̄) r(θ̄)",
			"«at»(polynomial_derivative(«κ».add, "+
				"        «κ».zero, "+
				"        «κ».mul, "+
				"        «κ».one, "+
				"        polynomial_mul(«κ».add, «κ».zero, «κ».mul, «μ», r))) = "+
				"«κ».mul(«at»(polynomial_derivative(«κ».add, «κ».zero, «κ».mul, «κ».one, «μ»)), «at»(r))",
			By(overκ, μRoot, polynomial_evaluation.ProductDerivativeAtRoot.Read(κRing).At(μ, r, θBarm)))
		μDerivative := a.TermAs[Fun[Nat, Set[A]]](
			"polynomial_derivative(«κ».add, «κ».zero, «κ».mul, «κ».one, «μ»)")
		rNonzero := a.Have(
			"so r(θ̄) is not zero",
			"«at»(r) ≠ «κ».zero",
			By(
				simpleBar,
				derivative,
				pFactor,
				atRoot,
				overκ,
				polynomial.DerivativeOverCarrier.Read(κRing).At(μ),
				polynomial_evaluation.EvalIn.Read(κRing).At(μDerivative, θBarm),
				comm_ring.MulRightZeroOn.Read(κRing)))

		// c = H(θ), for H over S lifting r.
		H, lift := a.ObtainAs[Fun[Nat, A]](
			"lift r to a polynomial H over S",
			"∃H:(num → A). polynomial_over(S, H) ∧ «red»(H) = r",
			By(
				homS,
				rOverK,
				polynomial_evaluation.PolynomialLiftAlongHom.Read(commS).At(residueRing, projection, r)))
		hParts := a.Conjuncts(
			lift,
			"H is over S",
			"H reduces to r")
		hOverS, hReduces := hParts[0], hParts[1]
		hOverT := a.Have(
			"H is over T",
			"polynomial_over(T, H)",
			By(hOverS, sInT, polynomial.PolynomialOverMono))
		cInImage := a.Have(
			"c = H(θ) lies in S[θ]",
			"polynomial_eval(H, θ) ∈ polynomial_image(field_ring(F), S, θ)",
			BySets(hOverS, algebraic_element.PolynomialImageDef.At(fieldRing, S, θ)))
		cResidue := a.Have(
			"c lies in T, with residue r(θ̄)",
			"polynomial_eval(H, θ) ∈ T ∧ «π»(polynomial_eval(H, θ)) = «at»(r)",
			By(
				homT,
				hOverT,
				θInT,
				hReduces,
				polynomial_evaluation.EvalIn.Read(commT).At(H, θm),
				polynomial_evaluation.EvalAlongHomomorphism.At(ringT, residueRing, projection, H, θ)))
		cOff := a.Have(
			"so c lies off m",
			"polynomial_eval(H, θ) ∉ m",
			By(cResidue, rNonzero, zerosT))

		// c multiplies S[θ] ∩ m into (m ∩ S)T.
		span := a.TermAs[Set[A]]("ideal_span(«ringT», m ∩ S)")
		spanIdeal := a.Have(
			"m ∩ S spans an ideal of T",
			"ring_ideal(«ringT», ideal_span(«ringT», m ∩ S))",
			BySets(sInT, ring_ideal.SpanIdeal.Read(commT)))
		polynomialRing := a.Have(
			"reduction modulo m is a homomorphism of polynomial rings",
			"ring_homomorphism(polynomial_ring(«ringS»), polynomial_ring(field_ring(«κ»)), «red»)",
			By(homS, polynomial_evaluation.CoefficientMapHomomorphism))
		multiplier := a.Have(
			"c multiplies every member of S[θ] in m into (m ∩ S)T",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ polynomial_image(field_ring(F), S, θ)", "x ∈ m"},
				Conclusion: "polynomial_eval(H, θ) * x ∈ ideal_span(«ringT», m ∩ S)",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in S[θ]",
					"x lies in m")
				xImage, xInM := given[0], given[1]
				G, expressed := b.ObtainAs[Fun[Nat, A]](
					"x is G(θ) for a polynomial G over S",
					"∃G:(num → A). polynomial_over(S, G) ∧ polynomial_eval(G, θ) = x",
					BySets(xImage, algebraic_element.PolynomialImageDef.At(fieldRing, S, θ)))
				gParts := b.Conjuncts(
					expressed,
					"G is over S",
					"G(θ) is x")
				gOverS, gValue := gParts[0], gParts[1]
				gOverT := b.Have(
					"G is over T",
					"polynomial_over(T, G)",
					By(gOverS, sInT, polynomial.PolynomialOverMono))
				gRoot := b.Have(
					"x lies in m, so θ̄ is a root of the reduction of G",
					"«at»(«red»(G)) = «κ».zero",
					By(
						homT,
						gOverT,
						θInT,
						gValue,
						xInM,
						zerosT,
						polynomial_evaluation.EvalIn.Read(commT).At(G, θm),
						polynomial_evaluation.EvalAlongHomomorphism.At(ringT, residueRing, projection, G, θ)))
				gK := b.Have(
					"the reduction of G is over K",
					"polynomial_over(«κ».zero, «K», «red»(G))",
					By(
						homS,
						gOverS,
						polynomial_evaluation.CoefficientMapOverImage.Read(commS).At(residueRing, projection, G)))
				e, gFactor := b.ObtainAs[Fun[Nat, Set[A]]](
					"so μ divides it",
					"∃e:(num → set(A)). "+
						"    polynomial_over(«κ».zero, «K», e) ∧ "+
						"    «red»(G) = polynomial_mul(«κ».add, «κ».zero, «κ».mul, «μ», e)",
					By(
						residueSubfield,
						algebraic,
						gK,
						gRoot,
						algebraic_element.MinimalPolynomialDivides.Read(κField).At(
							residues, θBarm, b.TermAs[Fun[Nat, Set[A]]]("«red»(G)")),
						polynomial_division.PolynomialDividesDef))
				eParts := b.Conjuncts(
					gFactor,
					"e is over K",
					"the reduction of G is μ e")
				E, eLift := b.ObtainAs[Fun[Nat, A]](
					"lift e to a polynomial E over S",
					"∃E:(num → A). polynomial_over(S, E) ∧ «red»(E) = e",
					By(
						homS,
						eParts[0],
						polynomial_evaluation.PolynomialLiftAlongHom.Read(commS).At(residueRing, projection, e)))
				ePartsS := b.Conjuncts(
					eLift,
					"E is over S",
					"E reduces to e")
				eOverS, eReduces := ePartsS[0], ePartsS[1]
				products := b.Have(
					"reduction carries G H and p E to the products of the reductions",
					"«red»(polynomial_mul(G, H)) = polynomial_mul(«κ».add, «κ».zero, «κ».mul, «red»(G), «red»(H)) ∧ "+
						"«red»(polynomial_mul(p, E)) = polynomial_mul(«κ».add, «κ».zero, «κ».mul, «red»(p), «red»(E))",
					By(
						polynomialRing,
						gOverS,
						hOverS,
						eOverS,
						pOverS,
						ring_homomorphism.MapMul.Read(polynomialRing),
						polynomial.PolynomialRingCarrier))
				coefficients := b.Have(
					"μ, e and r have their coefficients in T/m",
					"∀i:num. «μ»(i) ∈ «κ».carrier ∧ e(i) ∈ «κ».carrier ∧ r(i) ∈ «κ».carrier",
					By(
						overκ,
						eParts[0],
						residueSubfield,
						field.SubfieldSubset.At(residueField, residues),
						polynomial.PolynomialOverMono.At(
							b.TermAs[Set[A]]("«κ».zero"), residues, b.TermAs[Set[Set[A]]]("«κ».carrier"), e),
						polynomial.CoefficientIn))
				sameReduction := b.Have(
					"both reduce to μ e r",
					"«red»(polynomial_mul(G, H)) = «red»(polynomial_mul(p, E))",
					By(
						products,
						eParts[1],
						hReduces,
						pFactor,
						eReduces,
						coefficients,
						polynomial.PolynomialMulAssoc.Read(κRing).At(μ, e, r),
						polynomial.PolynomialMulAssoc.Read(κRing).At(μ, r, e),
						polynomial.PolynomialMulComm.Read(κRing).At(e, r)))
				difference := b.TermAs[Fun[Nat, A]]("polynomial_mul(G, H) - polynomial_mul(p, E)")
				inMS := b.Have(
					"so each coefficient of G H − p E lies in m ∩ S",
					"∀i:num. polynomial_mul(G, H)(i) - polynomial_mul(p, E)(i) ∈ m ∩ S",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						inS := c.Have(
							"the coefficients of G H and p E lie in S",
							"polynomial_mul(G, H)(i) ∈ S ∧ polynomial_mul(p, E)(i) ∈ S",
							By(
								gOverS,
								hOverS,
								eOverS,
								pOverS,
								polynomial.PolynomialMulOver.Read(commS).At(G, H),
								polynomial.PolynomialMulOver.Read(commS).At(p, E),
								polynomial.CoefficientIn))
						left := c.TermAs[A]("polynomial_mul(G, H)(i)")
						right := c.TermAs[A]("polynomial_mul(p, E)(i)")
						equal := c.Have(
							"they have the same residue",
							"«π»(polynomial_mul(G, H)(i)) = «π»(polynomial_mul(p, E)(i))",
							By(Normalized, sameReduction))
						vanishes := c.Have(
							"so their difference has residue zero",
							"«π»(polynomial_mul(G, H)(i) - polynomial_mul(p, E)(i)) = «κ».zero",
							By(
								inS,
								equal,
								At(ring_homomorphism.MapSub.Read(homS), left, right),
								At(ring_homomorphism.MapIn.Read(homS), right),
								comm_ring.SubEqZeroIffOn.Read(κRing)))
						c.Show(
							"the difference lies in S, so in m ∩ S",
							By(inS, vanishes, zerosS, comm_ring.SubIn.Read(commS).AsFact().At(left, right)))
					}))
				eOverT := b.Have(
					"E is over T",
					"polynomial_over(T, E)",
					By(eOverS, sInT, polynomial.PolynomialOverMono))
				productsOverT := b.Have(
					"G H and p E are polynomials over T",
					"polynomial_over(T, polynomial_mul(G, H)) ∧ polynomial_over(T, polynomial_mul(p, E))",
					By(gOverT, hOverT, pOverT, eOverT, polynomial.PolynomialMulOver.Read(commT)))
				differenceOver := b.Have(
					"and so is G H − p E",
					"polynomial_over(T, polynomial_mul(G, H) - polynomial_mul(p, E))",
					By(productsOverT, comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(commT))))
				coefficientsInSpan := b.Have(
					"the coefficients of G H − p E lie in (m ∩ S)T",
					"∀i:num. (polynomial_mul(G, H) - polynomial_mul(p, E))(i) ∈ ideal_span(«ringT», m ∩ S)",
					BySets(inMS, vec_space.VecSubDef, ring_ideal.SpanContains))
				inSpan := b.Have(
					"so does its value at θ",
					"polynomial_eval(polynomial_mul(G, H) - polynomial_mul(p, E), θ) ∈ ideal_span(«ringT», m ∩ S)",
					By(
						spanIdeal,
						differenceOver,
						θInT,
						coefficientsInSpan,
						polynomial_evaluation.EvalInIdeal.Read(commT).At(span, difference, θm)))
				gh := b.TermAs[Fun[Nat, A]]("polynomial_mul(G, H)")
				pe := b.TermAs[Fun[Nat, A]]("polynomial_mul(p, E)")
				split := b.Have(
					"the value of G H − p E is G(θ) H(θ) − p(θ) E(θ)",
					"polynomial_eval(polynomial_mul(G, H) - polynomial_mul(p, E), θ) = "+
						"polynomial_eval(polynomial_mul(G, H), θ) - polynomial_eval(polynomial_mul(p, E), θ)",
					By(productsOverT, θInT, polynomial_evaluation.EvalSub.Read(commT).At(gh, pe, θm)))
				first := b.Have(
					"G(θ) H(θ) is x c",
					"polynomial_eval(polynomial_mul(G, H), θ) = x * polynomial_eval(H, θ)",
					By(gOverT, hOverT, θInT, gValue, polynomial_evaluation.EvalMul.Read(commT).At(G, H, θm)))
				second := b.Have(
					"p(θ) E(θ) is zero",
					"polynomial_eval(polynomial_mul(p, E), θ) = F.zero",
					By(pOverT, eOverT, θInT, root, polynomial_evaluation.EvalMulRoot.Read(commT).At(p, E, θm)))
				members := b.Have(
					"x and c lie in F",
					"x ∈ F.carrier ∧ polynomial_eval(H, θ) ∈ F.carrier",
					BySets(xInM, ideal, subringT, cResidue, ring_ideal.IdealSubset, comm_ring.SubringSubset))
				value := b.Have(
					"so the value is c x",
					"polynomial_eval(polynomial_mul(G, H) - polynomial_mul(p, E), θ) = polynomial_eval(H, θ) * x",
					ByArith(F, split, first, second, members))
				b.Show(
					"c x lies in (m ∩ S)T",
					By(inSpan, value))
			}))
		a.Take(a.TermAs[A]("polynomial_eval(H, θ)"))
		a.Show(
			"c = H(θ) witnesses it",
			By(cInImage, cOff, multiplier))
	}),
})}
