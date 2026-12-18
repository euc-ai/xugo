package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialCurve — over an infinite field, a tensor T is priced by every spectral point at most as U
// when a polynomial curve of tensors in T's format starts at T and is a restriction of U at every
// nonzero parameter. A polynomial q in the coefficients that vanishes on the restrictions of U in T's
// format, composed with the curve, is a polynomial Q in the parameter; Q vanishes at every nonzero
// point of the infinite field, so it is zero, and q vanishes at T, the curve's value at zero.
// Degeneration then compares the prices.
var PolynomialCurve = polynomialCurveThm{family.Add(registry.ProofEntry{
	Name: "PolynomialCurve",
	Key:  "prop_cdf8fdebb7ee301e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀J:set(B). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B). " +
			"∀P:((B → num → num) → num → A).",
		Hypotheses: []string{
			"infinite(F.carrier)",
			"J ≠ ∅",
			"site_tensor_on(field_ring(F), J, T)",
			"site_tensor_on(field_ring(F), J, U)",
			"asymptotic_spectrum(field_ring(F), J, f)",
			"∀v:(B → num → num). polynomial_over(F.carrier, P(v)) ∧ polynomial_eval(P(v), F.zero) = T.coeff(v)",
			"∀t:A. " +
				"    t ∈ F.carrier ∧ t ≠ F.zero ⇒ " +
				"    site_restriction(field_ring(F), " +
				"        J, " +
				"        site_tensor_of(T.labels, λv:(B → num → num). polynomial_eval(P(v), t)), " +
				"        U)",
		},
		Conclusion: "f(T) ≤ f(U)",
		Abbrev: Abbrev{
			{Name: "constants", Text: "λa:A. " +
				"    vec_scalar_mul(field_ring(F).mul, a, basis_vector(field_ring(F).zero, field_ring(F).one, 0))"},
			{Name: "curveAt", Text: "λt:A. " +
				"    site_tensor_of(T.labels, λv:(B → num → num). polynomial_eval(P(v), t))"},
		},
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			J *Expr[Set[B]],
			f *Arrow[SiteTensor[A, B], Real],
			T, U *Expr[SiteTensor[A, B]],
			P *Arrow2[Fun2[B, Nat, Nat], Nat, A],
			infiniteField, nonempty, onT, onU, spectral, startsAtT, restrictsU Fact,
		) {
			type word = Fun2[B, Nat, Nat]
			type exponent = Fun[word, Nat]
			ring := field.RingOn.Read(F)
			fieldOps := a.TermAs[FieldOps[A]]("F")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			polynomials := a.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(field_ring(F))")
			constants := a.TermAs[Fun2[A, Nat, A]]("«constants»")
			identity := a.TermAs[Fun[A, A]]("λa:A. a")
			everyWord := a.TermAs[Set[word]]("𝕌")
			zero := a.TermAs[A]("F.zero")
			zeroIn := a.Have(
				"zero lies in F",
				"F.zero ∈ F.carrier",
				By(ring, comm_ring.ZeroIn.At(fieldRing)))
			constantsHomomorphism := a.Have(
				"F embeds in its polynomial ring as the constants",
				"ring_homomorphism(field_ring(F), polynomial_ring(field_ring(F)), «constants»)",
				By(ring, polynomial.ConstantPolynomialHomomorphism.At(fieldRing)))
			identityHomomorphism := a.Have(
				"the identity of F is a ring homomorphism",
				"ring_homomorphism(field_ring(F), field_ring(F), λa:A. a)",
				By(ring, ring_homomorphism.RingHomIdentity.At(fieldRing)))
			coordinatesPolynomial := a.Have(
				"each coordinate of the curve is a polynomial over F",
				"∀v:(B → num → num). P(v) ∈ polynomial_ring(field_ring(F)).carrier",
				Derive(func(b *Argument) {
					v := b.FixAs[word]("v")
					coordinate := b.TermAs[Fun[Nat, A]]("P(v)")
					b.Show(
						"P(v) has F-coefficients and finitely many nonzero ones",
						By(
							startsAtT.At(v),
							polynomial.PolynomialRingCarrier.At(fieldRing, coordinate),
							polynomial.PolynomialOverDef.At(zero, b.TermAs[Set[A]]("F.carrier"), coordinate),
							vec_space.VecDef))
				}))
			curveStartsAtT := a.Have(
				"at zero the curve has T's coefficients",
				"(λv:(B → num → num). polynomial_eval(P(v), F.zero)) = T.coeff",
				Funext(),
				a.ForEach(func(v *Expr[word]) Action { return By(startsAtT.At(v)) }))
			closure := a.Have(
				"a polynomial in the coefficients that vanishes on "+
					"the restrictions of U in T's format vanishes at T",
				Statement{
					Binders: "∀q:(((B → num → num) → num) → A).",
					Hypotheses: []string{
						"finite(fun_support(field_ring(F).zero, q))",
						"∀w:((B → num → num) → num). " +
							"    q(w) ∈ field_ring(F).carrier ∧ (q(w) ≠ field_ring(F).zero ⇒ finite(fun_support(0, w)))",
						"∀X:site_tensor(A, B). " +
							"    X.labels = T.labels ∧ site_restriction(field_ring(F), J, X, U) ⇒ " +
							"    polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, X.coeff, q) = " +
							"    field_ring(F).zero",
					},
					Conclusion: "polynomial_algebra_eval(field_ring(F), field_ring(F), λa:A. a, T.coeff, q) = " +
						"field_ring(F).zero",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Fun[exponent, A]]("q")
					test := b.Conjuncts(
						b.Assume(),
						"q has finitely many nonzero coefficients",
						"its coefficients lie in F, the nonzero ones at finitely supported exponents",
						"it vanishes on every restriction of U in T's format")
					finiteSupport, coefficients, onRestrictions := test[0], test[1], test[2]
					coefficientsIn := b.Have(
						"every coefficient of q lies in F",
						"∀w:((B → num → num) → num). q(w) ∈ field_ring(F).carrier",
						b.ForEach(func(w *Expr[exponent]) Action { return By(coefficients.At(w)) }))
					supportMonomials := b.Have(
						"q is supported on monomials",
						"fun_support(field_ring(F).zero, q) ⊆ monomials(𝕌)",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(c *Argument) {
							w := c.FixAs[exponent]("w")
							inSupport := c.Assume()
							c.Show(
								"an exponent with a nonzero coefficient is finitely supported, hence a monomial",
								By(
									coefficients.At(w),
									inSupport,
									functions.InFunSupport.At(zero, q, w),
									polynomial_algebra.MonomialsMember.At(everyWord, w),
									set_order.SubsetUniv.At(c.TermAs[Set[word]]("fun_support(0, w)"))))
						}))
					inAlgebra := b.Have(
						"q is a polynomial in the coefficient variables",
						"q ∈ polynomial_algebra(field_ring(F), 𝕌)",
						By(
							coefficientsIn,
							supportMonomials,
							finiteSupport,
							polynomial_algebra.PolynomialAlgebraMember.At(fieldRing, everyWord, q)))
					// Q is q composed with the curve: a polynomial in the curve's parameter.
					Q, QDef := b.LetAs[Fun[Nat, A]](
						"Q", "polynomial_algebra_eval(field_ring(F), polynomial_ring(field_ring(F)), «constants», P, q)")
					QPolynomial := b.Have(
						"Q is a polynomial over F",
						"Q ∈ polynomial_ring(field_ring(F)).carrier",
						By(
							Normalized,
							QDef,
							constantsHomomorphism,
							coordinatesPolynomial,
							inAlgebra,
							polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
								fieldRing, polynomials, constants, P, everyWord, q)))
					QOverF := b.Have(
						"so its coefficients lie in F",
						"polynomial_over(F.carrier, Q)",
						BySets(Normalized, QPolynomial))
					substitution := b.Have(
						"evaluating Q at a point of F evaluates q at the curve there",
						Statement{
							Binders: "∀t:A.",
							Hypotheses: []string{
								"t ∈ field_ring(F).carrier",
							},
							Conclusion: "polynomial_eval(field_ring(F).add, " +
								"    field_ring(F).zero, " +
								"    field_ring(F).mul, " +
								"    field_ring(F).one, " +
								"    Q, " +
								"    t) = " +
								"polynomial_algebra_eval(field_ring(F), " +
								"    field_ring(F), " +
								"    λa:A. a, " +
								"    λv:(B → num → num). " +
								"        polynomial_eval(field_ring(F).add, " +
								"            field_ring(F).zero, " +
								"            field_ring(F).mul, " +
								"            field_ring(F).one, " +
								"            P(v), " +
								"            t), " +
								"    q)",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[A]("t")
							inF := c.Assume()
							evaluation := c.TermAs[Fun[Fun[Nat, A], A]](
								"λp:(num → A). " +
									"    polynomial_eval(field_ring(F).add, " +
									"        field_ring(F).zero, " +
									"        field_ring(F).mul, " +
									"        field_ring(F).one, " +
									"        p, " +
									"        t)")
							evaluationHomomorphism := c.Have(
								"evaluation at t is a ring homomorphism",
								"ring_homomorphism(polynomial_ring(field_ring(F)), "+
									"    field_ring(F), "+
									"    λp:(num → A). "+
									"        polynomial_eval(field_ring(F).add, "+
									"            field_ring(F).zero, "+
									"            field_ring(F).mul, "+
									"            field_ring(F).one, "+
									"            p, "+
									"            t))",
								By(ring, inF, polynomial_evaluation.EvalHomomorphism.At(fieldRing, t)))
							constantValue := c.Have(
								"a constant polynomial evaluates to its constant",
								Statement{
									Binders: "∀a:A.",
									Hypotheses: []string{
										"a ∈ field_ring(F).carrier",
									},
									Conclusion: "polynomial_eval(field_ring(F).add, " +
										"    field_ring(F).zero, " +
										"    field_ring(F).mul, " +
										"    field_ring(F).one, " +
										"    «constants»(a), " +
										"    t) = " +
										"a",
								},
								Derive(func(d *Argument) {
									constant := d.FixAs[A]("a")
									inField := d.Assume()
									d.Show(
										"the constant polynomial a takes the value a everywhere",
										By(ring, inF, inField, polynomial_evaluation.EvalConstant.At(fieldRing, constant, t)))
								}))
							c.Show(
								"substitution commutes with evaluation",
								By(
									constantValue,
									coordinatesPolynomial,
									QDef,
									inAlgebra,
									identityHomomorphism,
									constantsHomomorphism,
									evaluationHomomorphism,
									polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural.At(
										fieldRing, polynomials, fieldRing, constants, evaluation, identity, everyWord, P, q)))
						}))
					vanishesOffZero := b.Have(
						"Q vanishes at every nonzero point of F",
						"∀t:A. t ∈ F.carrier ∧ t ≠ F.zero ⇒ polynomial_eval(Q, t) = F.zero",
						Derive(func(c *Argument) {
							t := c.FixAs[A]("t")
							nonzeroPoint := c.Assume()
							curve := c.TermAs[SiteTensor[A, B]]("«curveAt»(t)")
							values := c.TermAs[Fun[word, A]]("λv:(B → num → num). polynomial_eval(P(v), t)")
							labels := c.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
							restriction := c.Have(
								"the curve at t is a restriction of U",
								"site_restriction(field_ring(F), J, «curveAt»(t), U)",
								By(nonzeroPoint, restrictsU.At(t)))
							sameFormat := c.Have(
								"the curve at t has T's format",
								"«curveAt»(t).labels = T.labels",
								By(site_tensor.SiteLabelsDef.At(labels, values)))
							curveRoot := c.Have(
								"so q vanishes at the curve's coefficients at t",
								"polynomial_algebra_eval(field_ring(F), "+
									"    field_ring(F), "+
									"    λa:A. a, "+
									"    λv:(B → num → num). polynomial_eval(P(v), t), "+
									"    q) = "+
									"field_ring(F).zero",
								By(sameFormat, restriction, onRestrictions.At(curve), site_tensor.SiteCoeffDef.At(labels, values)))
							c.Show(
								"which is Q's value at t",
								By(nonzeroPoint, curveRoot, substitution.At(t)))
						}))
					QZero := b.Have(
						"Q vanishes off one point of the infinite field F, so it is the zero polynomial",
						"Q = vec_zero(F.zero)",
						By(
							infiniteField,
							QOverF,
							vanishesOffZero,
							field.FieldIntegralDomain.Read(F),
							At(PolynomialVanishingOffPointIsZero, fieldRing, Q, zero)))
					QAtZero := b.Have(
						"in particular Q vanishes at zero",
						"polynomial_eval(Q, F.zero) = F.zero",
						By(Normalized, QZero, ring, zeroIn, polynomial_evaluation.EvalVecZero.At(fieldRing, zero)))
					b.Show(
						"and Q at zero is q at the curve's start, T",
						By(QAtZero, curveStartsAtT, zeroIn, substitution.At(zero)))
				}))
			a.Show(
				"T lies in the polynomial closure of the restrictions of U in its format, so Degeneration applies",
				By(F, nonempty, closure, spectral, onT, onU, Degeneration.At(fieldRing, J, fieldOps, f, T, U)))
		}),
})}
