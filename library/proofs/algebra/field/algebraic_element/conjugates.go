// conjugates.go — conjugate elements, algebraic elements with one minimal
// polynomial over K: they are roots of the same polynomials over K, and a
// polynomial over K that does not vanish at an algebraic element has an
// inverse polynomial over K, inverting it there and at every conjugate.

package algebraic_element

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/registry"
)

// MinimalPolynomialConjugateRoot — two algebraic elements with one minimal
// polynomial over a subfield K are roots of the same polynomials over K: the
// minimal polynomial of a divides each r over K that vanishes at a, and, being
// b's too, it vanishes at b.
var MinimalPolynomialConjugateRoot = minimalPolynomialConjugateRootThm{family.Add(registry.ProofEntry{
	Name: "MinimalPolynomialConjugateRoot",
	Key:  "prop_29f9123f950fdde1",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a b:A. ∀r:(num → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"a ∈ L.carrier",
			"b ∈ L.carrier",
			"algebraic_over(L, K, a)",
			"algebraic_over(L, K, b)",
			"minimal_polynomial(L, K, b) = minimal_polynomial(L, K, a)",
			"polynomial_over(K, r)",
			"polynomial_eval(r, a) = L.zero",
		},
		Conclusion: "polynomial_eval(r, b) = L.zero",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K *Expr[Set[A]],
		a, b *Member[A, on.L],
		r *Arrow[Nat, A],
		subfield, aAlgebraic, bAlgebraic, conjugate, rOver, rootA Fact,
	) {
		s, factor := arg.ObtainAs[Fun[Nat, A]](
			"the minimal polynomial m of a divides r over K: r = m s",
			"∃s:(num → A). polynomial_over(K, s) ∧ r = polynomial_mul(minimal_polynomial(L, K, a), s)",
			By(
				rootA,
				subfield,
				aAlgebraic,
				rOver,
				MinimalPolynomialDivides.Read(L).At(K, a, r),
				polynomial_division.PolynomialDividesDef))
		factorParts := arg.Conjuncts(
			factor,
			"s is over K",
			"r = m s")
		atB := arg.Have(
			"b is a root of m, the minimal polynomial of b as well",
			"polynomial_eval(minimal_polynomial(L, K, a), b) = L.zero",
			By(conjugate, subfield, bAlgebraic, MinimalPolynomialSpec.Read(L).At(K, b)))
		overL := arg.Have(
			"m and s are over L, K lying in L",
			"polynomial_over(L.carrier, minimal_polynomial(L, K, a)) ∧ polynomial_over(L.carrier, s)",
			By(
				subfield,
				aAlgebraic,
				factorParts[0],
				MinimalPolynomialSpec.Read(L).At(K, a),
				field.SubfieldSubset,
				polynomial.PolynomialOverMono))
		arg.Show(
			"so r = m s vanishes at b",
			By(
				Normalized,
				atB,
				factorParts[1],
				overL,
				polynomial_evaluation.EvalMulRoot.Read(field.RingOn.Read(L)).At(
					arg.TermAs[Fun[Nat, A]]("minimal_polynomial(L, K, a)"),
					s,
					b)))
	}),
})}

// AdjoinPolynomialInverse — a polynomial p over a subfield K that does not
// vanish at an algebraic element a has an inverse polynomial q over K, one
// with p·q = 1 at a and at every conjugate of a. As a is algebraic, K[a] is
// the field K(a), so the inverse of p(a) is q(a) for some q over K; then
// p q − 1 is over K and vanishes at a, so at every conjugate of a.
var AdjoinPolynomialInverse = adjoinPolynomialInverseThm{family.Add(registry.ProofEntry{
	Name: "AdjoinPolynomialInverse",
	Key:  "prop_6a4c672a7dc2262b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a:A. ∀p:(num → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"a ∈ L.carrier",
			"algebraic_over(L, K, a)",
			"polynomial_over(K, p)",
			"polynomial_eval(p, a) ≠ L.zero",
		},
		Conclusion: "∃q:(num → A). " +
			"    polynomial_over(K, q) ∧ " +
			"    (∀b:A. " +
			"        b ∈ L.carrier ∧ " +
			"        algebraic_over(L, K, b) ∧ " +
			"        minimal_polynomial(L, K, b) = minimal_polynomial(L, K, a) ⇒ " +
			"        polynomial_eval(p, b) * polynomial_eval(q, b) = L.one)",
		Abbrev: Abbrev{
			{Name: "pq−1", Text: "polynomial_mul(p, q) - basis_vector(0)"},
		},
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K *Expr[Set[A]],
		a *Member[A, on.L],
		p *Arrow[Nat, A],
		subfield, algebraic, pOver, nonzero Fact,
	) {
		ring := field.RingOn.Read(L)
		value := arg.Have(
			"p(a) lies in K[a]",
			"polynomial_eval(p, a) ∈ polynomial_image(field_ring(L), K, a)",
			Simp(Fwd(PolynomialImageDef), Fwd(field.FieldRingDef)),
			By(pOver))
		inverse := arg.Have(
			"so does its inverse: a being algebraic, K[a] is the field K(a)",
			"L.inv(polynomial_eval(p, a)) ∈ polynomial_image(field_ring(L), K, a)",
			By(
				value,
				subfield,
				algebraic,
				AdjoinEqImage.Read(L).At(K, a),
				AdjoinElementSubfield.Read(L).At(K, a),
				field.SubfieldInv))
		q, written := arg.UnpackAs[Fun[Nat, A]](
			arg.Simplified(inverse, Fwd(PolynomialImageDef), Fwd(field.FieldRingDef)),
			"q")
		qParts := arg.Conjuncts(
			written,
			"q is over K",
			"q(a) is the inverse of p(a)")
		ringK := arg.Have(
			"K, a subfield of L, is a commutative ring under L's operations",
			"comm_ring_on(restrict_ring(field_ring(L), K))",
			By(subfield, field.SubfieldCommRing.Read(L)))
		relation := arg.Have(
			"p q − 1 is over K",
			"polynomial_over(K, «pq−1»)",
			By(
				pOver,
				qParts[0],
				polynomial.PolynomialMulOver.Read(ringK).At(p, q),
				polynomial.BasisVectorOver.Read(ringK).At(arg.TermAs[Nat]("0")),
				comm_ring.SubIn.Read(polynomial.PolynomialRingOn.Read(ringK))))
		overL := arg.Have(
			"p and q are over L, K lying in L",
			"polynomial_over(L.carrier, p) ∧ polynomial_over(L.carrier, q)",
			By(subfield, pOver, qParts[0], field.SubfieldSubset, polynomial.PolynomialOverMono))
		evaluation := arg.Have(
			"p q − 1 takes the value p(x)·q(x) − 1 at each x of L",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ L.carrier"},
				Conclusion: "polynomial_eval(«pq−1», x) = polynomial_eval(p, x) * polynomial_eval(q, x) - L.one",
			},
			Derive(func(c *Argument) {
				x := c.MemberOf[on.L](c.FixAs[A]("x"), c.Assume())
				c.Show(
					"evaluation keeps differences and products, and takes basis vector 0 to 1",
					By(
						overL,
						polynomial.PolynomialMulOver.Read(ring).At(p, q),
						polynomial.BasisVectorOver.Read(ring).At(c.TermAs[Nat]("0")),
						polynomial_evaluation.EvalSub.Read(ring).At(
							c.TermAs[Fun[Nat, A]]("polynomial_mul(p, q)"),
							c.TermAs[Fun[Nat, A]]("basis_vector(0)"),
							x),
						polynomial_evaluation.EvalMul.Read(ring).At(p, q, x),
						polynomial_evaluation.EvalBasisVector.Read(ring),
						comm_monoid.MonoidPowDef))
			}))
		rootA := arg.Have(
			"p q − 1 vanishes at a, q(a) being the inverse of p(a)",
			"polynomial_eval(«pq−1», a) = L.zero",
			ByArith(
				L,
				a,
				nonzero,
				qParts[1],
				overL,
				evaluation.At(a),
				polynomial_evaluation.EvalIn.Read(ring).At(p, a),
				field.MulRightInverseOn.Read(L).AsFact().At(arg.TermAs[A]("polynomial_eval(p, a)"))))
		conjugates := arg.Have(
			"q inverts p at every conjugate b of a, where p q − 1 vanishes too",
			Statement{
				Binders: "∀b:A.",
				Hypotheses: []string{
					"b ∈ L.carrier",
					"algebraic_over(L, K, b)",
					"minimal_polynomial(L, K, b) = minimal_polynomial(L, K, a)",
				},
				Conclusion: "polynomial_eval(p, b) * polynomial_eval(q, b) = L.one",
			},
			Derive(func(c *Argument) {
				point := c.FixAs[A]("b")
				conjugate := c.Conjuncts(
					c.Assume(),
					"b lies in L",
					"b is algebraic over K",
					"b has the minimal polynomial of a")
				b := c.MemberOf[on.L](point, conjugate[0])
				rootB := c.Have(
					"p q − 1, over K and vanishing at a, vanishes at its conjugate b",
					"polynomial_eval(«pq−1», b) = L.zero",
					By(
						subfield,
						algebraic,
						conjugate[1],
						conjugate[2],
						relation,
						rootA,
						MinimalPolynomialConjugateRoot.Read(L).At(K, a, b, c.TermAs[Fun[Nat, A]]("«pq−1»"))))
				c.Show(
					"so p(b)·q(b) − 1 = 0",
					ByArith(
						L,
						b,
						rootB,
						overL,
						evaluation.At(b),
						polynomial_evaluation.EvalIn.Read(ring).At(p, b),
						polynomial_evaluation.EvalIn.Read(ring).At(q, b)))
			}))
		arg.Take(q)
		arg.Show(
			"q is the inverse polynomial",
			By(qParts[0], conjugates))
	}),
})}
