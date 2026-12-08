package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateSumPolynomial — a finite sum of coordinates multiplied by
// univariate polynomials in the first coordinate is a polynomial in the tuple.
var CoordinateSumPolynomial = coordinateSumPolynomialThm{family.Add(registry.ProofEntry{
	Name: "CoordinateSumPolynomial",
	Key:  "prop_905bd736ffdc23df",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "weightedLine", Text: "{i:num | i < 1}"},
			{Name: "weightedValue", Text: "λp:(num → A). λx:(num → A). " +
				"    polynomial_eval(R.add, R.zero, R.mul, R.one, p, x(0))"},
			{Name: "weightedRep", Text: "λe:B. λP:((num → num) → A). " +
				"    P ∈ polynomial_algebra(R, «weightedLine») ∧ " +
				"    (∀x:(num → A). x(0) ∈ R.carrier ⇒ polynomial_value(R, P, x) = «weightedValue»(p(e), x))"},
			{Name: "weightedRow", Text: "λH:(B → (num → num) → A). λe:B. " +
				"    polynomial_algebra_ring(R, S).mul(H(e), polynomial_algebra_var(R, j(e)))"},
			{Name: "weightedEval", Text: "λx:(num → A). polynomial_algebra_eval(R, R, λc:A. c, x)"},
			{Name: "weightedOut", Text: "λx:(num → A). λe:B. R.mul(«weightedValue»(p(e), x), x(j(e)))"},
		},
		Binders: "∀R:ring_ops(A). ∀S:set(num). ∀E:set(B). ∀j:(B → num). ∀p:(B → num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(E)",
			"0 ∈ S",
			"∀e:B. e ∈ E ⇒ j(e) ∈ S ∧ polynomial_over(R.zero, R.carrier, p(e))",
		},
		Conclusion: "∃P:((num → num) → A). " +
			"    P ∈ polynomial_algebra(R, S) ∧ " +
			"    (∀x:(num → A). " +
			"        (∀i:num. i ∈ S ⇒ x(i) ∈ R.carrier) ⇒ " +
			"        polynomial_value(R, P, x) = module_sum(R.add, R.zero, E, «weightedOut»(x)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[Nat]],
		E *Expr[Set[B]],
		j *Arrow[B, Nat],
		p *Arrow[B, Fun[Nat, A]],
		ring, finite, origin, data Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		line := a.TermAs[Set[Nat]]("«weightedLine»")
		sub := a.Have(
			"the line's one variable lies in S",
			"«weightedLine» ⊆ S",
			Derive(func(b *Argument) {
				first := b.Have(
					"the only variable below one is zero",
					"∀i:num. i < 1 ⇒ i = 0",
					ByArith())
				b.Show(
					"zero lies in S",
					BySets(origin, first))
			}))
		identity := a.TermAs[Fun[A, A]]("λc:A. c")
		each := a.Have(
			"each univariate coefficient has a representative",
			"∀e:B. e ∈ E ⇒ ∃P:((num → num) → A). «weightedRep»(e, P)",
			a.ForEach(func(e *Expr[B]) Action {
				return By(ring, data.At(e), univariatePolynomialValue.At(R, p.Apply(e)))
			}))
		_, reps := a.ObtainAs[Fun[B, poly]](
			"choose the polynomials representing the coefficients",
			"∃H:(B → (num → num) → A). ∀e:B. e ∈ E ⇒ «weightedRep»(e, H(e))",
			By(each, functions.ChooseOn.At(a.TermAs[Fun[B, Fun[poly, Bool]]]("«weightedRep»"), E)),
			Named("H"))
		carrier := a.Have(
			"the polynomial ring has the prescribed variables",
			"polynomial_algebra_ring(R, S).carrier = polynomial_algebra(R, S)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
			Basic())
		lawful := a.Have(
			"this polynomial ring is commutative",
			"comm_ring_on(polynomial_algebra_ring(R, S))",
			By(ring, polynomial_algebra.PolynomialAlgebraCommRingOn.At(R, S)))
		factors := a.Have(
			"both factors of each row belong to the polynomial ring",
			Statement{
				Binders: "∀e:B.",
				Hypotheses: []string{
					"e ∈ E",
				},
				Conclusion: "H(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ " +
					"polynomial_algebra_var(R, j(e)) ∈ polynomial_algebra_ring(R, S).carrier",
			},
			a.ForEach(func(e *Expr[B]) Action {
				return BySets(
					ring,
					carrier,
					sub,
					reps.At(e),
					data.At(e),
					polynomial_algebra.PolynomialAlgebraSubset.At(R, line, S),
					polynomial_algebra.PolynomialAlgebraVarIn.At(R, S, j.Apply(e)))
			}))
		rows := a.Have(
			"each product belongs to the polynomial ring",
			"∀e:B. e ∈ E ⇒ «weightedRow»(H, e) ∈ polynomial_algebra_ring(R, S).carrier",
			Derive(func(c *Argument) {
				e := c.FixAs[B]("e")
				member := c.Assume()
				c.Show(
					"evaluate the row at this index",
					By(
						member,
						lawful,
						factors.At(e),
						At(
							comm_ring.MulIn,
							c.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, S)"),
							c.TermAs[poly]("H(e)"),
							c.TermAs[poly]("polynomial_algebra_var(R, j(e))"))))
			}))
		term := a.TermAs[Fun[B, poly]]("«weightedRow»(H)")
		P := a.TermAs[poly](
			"module_sum(polynomial_algebra_ring(R, S).add, " +
				"    polynomial_algebra_ring(R, S).zero, " +
				"    E, " +
				"    «weightedRow»(H))")
		a.Take(P)
		inside := a.Have(
			"the finite sum is a polynomial",
			"module_sum(polynomial_algebra_ring(R, S).add, "+
				"    polynomial_algebra_ring(R, S).zero, "+
				"    E, "+
				"    «weightedRow»(H)) ∈ "+
				"polynomial_algebra(R, S)",
			By(
				carrier,
				finite,
				rows,
				finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(lawful)).At(E, term)))
		values := a.Have(
			"evaluating the sum gives the weighted coordinates",
			Statement{
				Binders: "∀x:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ∈ S ⇒ x(i) ∈ R.carrier",
				},
				Conclusion: "polynomial_value(R, " +
					"    module_sum(polynomial_algebra_ring(R, S).add, " +
					"        polynomial_algebra_ring(R, S).zero, " +
					"        E, " +
					"        «weightedRow»(H)), " +
					"    x) = " +
					"module_sum(R.add, R.zero, E, «weightedOut»(x))",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[Fun[Nat, A]]("x")
				coords := d.Assume()
				id := d.Have(
					"the identity is a coefficient homomorphism",
					"ring_homomorphism(R, R, λc:A. c)",
					By(ring, ring_homomorphism.RingHomIdentity.At(R)))
				ev := d.Have(
					"evaluation on these variables is a ring homomorphism",
					"ring_homomorphism(polynomial_algebra_ring(R, S), R, «weightedEval»(x))",
					By(id, coords, polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.At(R, R, identity, x, S)))
				first := d.Have(
					"the first coordinate lies in the carrier",
					"x(0) ∈ R.carrier",
					By(origin, coords))
				same := d.Have(
					"each product evaluates to its coefficient times its coordinate",
					"∀e:B. e ∈ E ⇒ «weightedEval»(x, «weightedRow»(H, e)) = «weightedOut»(x, e)",
					Derive(func(c *Argument) {
						e := c.FixAs[B]("e")
						member := c.Assume()
						c.Show(
							"evaluate the row at this index",
							By(
								member,
								ev,
								id,
								first,
								coords,
								data.At(e),
								factors.At(e),
								reps.At(e),
								PolynomialValueDef.At(R, c.TermAs[poly]("H(e)"), x),
								At(
									ring_homomorphism.MapMul,
									c.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, S)"),
									R,
									c.TermAs[Fun[poly, A]]("«weightedEval»(x)"),
									c.TermAs[poly]("H(e)"),
									c.TermAs[poly]("polynomial_algebra_var(R, j(e))")),
								polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(R, R, identity, x, j.Apply(e))))
					}))
				d.Show(
					"evaluation preserves the sum, and its summands agree",
					By(
						finite,
						rows,
						same,
						PolynomialValueDef.At(R, P, x),
						ring_homomorphism.MapSum.Read(ev).At(E, term),
						finite_sum.ModuleSumCongruence.At(
							d.TermAs[Op[A]]("R.add"),
							d.TermAs[A]("R.zero"),
							E,
							d.TermAs[Fun[B, A]]("λe:B. «weightedEval»(x, «weightedRow»(H, e))"),
							d.TermAs[Fun[B, A]]("«weightedOut»(x)"))))
			}))
		a.Show(
			"the finite polynomial represents the coordinate expression",
			By(inside, values))
	}),
})}

// LinearFormPolynomial — over a commutative ring R, the sum over a finite E of
// the variables X_{j(e)} times the constants c(e) is a polynomial in the
// variables of S, and its value at x is the linear form Σ_{e∈E} x(j(e))·c(e):
// evaluation carries it term by term to the form.
var LinearFormPolynomial = linearFormPolynomialThm{family.Add(registry.ProofEntry{
	Name: "LinearFormPolynomial",
	Key:  "prop_b31df80e4b0fcaa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:set(num). ∀E:set(B). ∀j:(B → num). ∀c:(B → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(E)",
			"∀e:B. e ∈ E ⇒ j(e) ∈ S ∧ c(e) ∈ R.carrier",
		},
		Conclusion: "«linearForm» ∈ polynomial_algebra(R, S) ∧ " +
			"(∀x:(num → A). " +
			"    (∀i:num. i ∈ S ⇒ x(i) ∈ R.carrier) ⇒ " +
			"    polynomial_value(R, «linearForm», x) = " +
			"    module_sum(R.add, R.zero, E, λe:B. R.mul(x(j(e)), c(e))))",
		Abbrev: Abbrev{
			// The term X_{j(e)} · c(e) of the polynomial, and their sum over E.
			{Name: "formTerm", Text: "λe:B. " +
				"    polynomial_algebra_ring(R, S).mul(polynomial_algebra_var(R, j(e)), " +
				"        polynomial_algebra_const(R, c(e)))"},
			{Name: "linearForm", Text: "module_sum(polynomial_algebra_ring(R, S).add, " +
				"    polynomial_algebra_ring(R, S).zero, " +
				"    E, " +
				"    «formTerm»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[Nat]],
		E *Expr[Set[B]],
		j *Arrow[B, Nat],
		c *Arrow[B, A],
		ring, finite, data Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		P := a.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, S)")
		constant := a.TermAs[Fun[A, poly]]("polynomial_algebra_const(R)")
		identity := a.TermAs[Fun[A, A]]("λa:A. a")
		term := a.TermAs[Fun[B, poly]]("«formTerm»")
		carrier := a.Have(
			"the polynomial ring has the polynomials in S as its carrier",
			"polynomial_algebra_ring(R, S).carrier = polynomial_algebra(R, S)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
			Basic())
		lawful := a.Have(
			"it is a commutative ring",
			"comm_ring_on(polynomial_algebra_ring(R, S))",
			By(ring, polynomial_algebra.PolynomialAlgebraCommRingOn.At(R, S)))
		constants := a.Have(
			"the constants embed in it",
			"ring_homomorphism(R, polynomial_algebra_ring(R, S), polynomial_algebra_const(R))",
			By(ring, polynomial_algebra.PolynomialAlgebraConstHom.At(R, S)))
		factors := a.Have(
			"the variable and the constant of each term are polynomials",
			Statement{
				Binders:    "∀e:B.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "polynomial_algebra_var(R, j(e)) ∈ polynomial_algebra_ring(R, S).carrier ∧ " +
					"polynomial_algebra_const(R, c(e)) ∈ polynomial_algebra_ring(R, S).carrier",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				in := b.Assume()
				b.Show(
					"j(e) lies in S and c(e) in R",
					By(
						in,
						data,
						ring,
						carrier,
						constants,
						polynomial_algebra.PolynomialAlgebraVarIn.At(R, S, j.Apply(e)),
						ring_homomorphism.MapIn.At(R, P, constant, c.Apply(e))))
			}))
		terms := a.Have(
			"so each term is a polynomial",
			"∀e:B. e ∈ E ⇒ «formTerm»(e) ∈ polynomial_algebra_ring(R, S).carrier",
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				in := b.Assume()
				b.Show(
					"a product of two polynomials",
					By(
						in,
						lawful,
						factors.At(e),
						comm_ring.MulIn.At(
							P,
							b.TermAs[poly]("polynomial_algebra_var(R, j(e))"),
							b.TermAs[poly]("polynomial_algebra_const(R, c(e))"))))
			}))
		sum := a.TermAs[poly]("«linearForm»")
		inside := a.Have(
			"their finite sum is a polynomial",
			"«linearForm» ∈ polynomial_algebra(R, S)",
			By(
				carrier,
				finite,
				terms,
				finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(lawful)).At(E, term)))
		values := a.Have(
			"evaluation carries the sum to the form",
			Statement{
				Binders:    "∀x:(num → A).",
				Hypotheses: []string{"∀i:num. i ∈ S ⇒ x(i) ∈ R.carrier"},
				Conclusion: "polynomial_value(R, «linearForm», x) = " +
					"module_sum(R.add, R.zero, E, λe:B. R.mul(x(j(e)), c(e)))",
			},
			Derive(func(d *Argument) {
				x := d.FixAs[Fun[Nat, A]]("x")
				coords := d.Assume()
				evaluation := d.TermAs[Fun[poly, A]]("polynomial_algebra_eval(R, R, λa:A. a, x)")
				id := d.Have(
					"the identity is a ring map",
					"ring_homomorphism(R, R, λa:A. a)",
					By(ring, ring_homomorphism.RingHomIdentity.At(R)))
				ev := d.Have(
					"evaluation at x is a ring map",
					"ring_homomorphism(polynomial_algebra_ring(R, S), R, polynomial_algebra_eval(R, R, λa:A. a, x))",
					By(id, coords, polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.At(R, R, identity, x, S)))
				each := d.Have(
					"each term evaluates to its coordinate times its coefficient",
					"∀e:B. e ∈ E ⇒ polynomial_algebra_eval(R, R, λa:A. a, x, «formTerm»(e)) = R.mul(x(j(e)), c(e))",
					Derive(func(b *Argument) {
						e := b.FixAs[B]("e")
						in := b.Assume()
						b.Show(
							"evaluation is multiplicative and fixes variables and constants",
							By(
								in,
								data,
								coords,
								id,
								ev,
								factors.At(e),
								At(
									ring_homomorphism.MapMul,
									P,
									R,
									evaluation,
									b.TermAs[poly]("polynomial_algebra_var(R, j(e))"),
									b.TermAs[poly]("polynomial_algebra_const(R, c(e))")),
								polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(R, R, identity, x, j.Apply(e)),
								polynomial_algebra_evaluation.PolynomialAlgebraEvalConst.At(R, R, identity, x, c.Apply(e))))
					}))
				d.Show(
					"evaluation preserves the finite sum, and its summands agree",
					By(
						finite,
						terms,
						each,
						PolynomialValueDef.At(R, sum, x),
						ring_homomorphism.MapSum.Read(ev).At(E, term),
						finite_sum.ModuleSumCongruence.At(
							d.TermAs[Op[A]]("R.add"),
							d.TermAs[A]("R.zero"),
							E,
							d.TermAs[Fun[B, A]]("λe:B. polynomial_algebra_eval(R, R, λa:A. a, x, «formTerm»(e))"),
							d.TermAs[Fun[B, A]]("λe:B. R.mul(x(j(e)), c(e))"))))
			}))
		a.Show(
			"the sum of the terms is a polynomial with the form as its value",
			By(inside, values))
	}),
})}
