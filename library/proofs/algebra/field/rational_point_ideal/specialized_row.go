package rational_point_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SpecializedCoordinateRow — a row of affine chart coordinates with
// coefficients in k[t] has one polynomial expression over k, valid above
// all choices of the base coordinate and for every tuple of basis values.
var SpecializedCoordinateRow = specializedCoordinateRowThm{family.Add(registry.ProofEntry{
	Name: "SpecializedCoordinateRow",
	Key:  "prop_a0b2a9b3469f469",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "K", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "B", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "univ", Text: "λp:(num → A). λc:A. polynomial_eval(L.add,L.zero,L.mul,L.one,p,c)"},
			{Name: "good", Text: "λe:B. λp:(num → A). " +
				"    polynomial_over(L.zero,k,p) ∧ " +
				"    (∀c:A. ∀v:(A → A). " +
				"        c ∈ k ∧ ring_homomorphism(«B»,«K»,v) ∧ (∀z:A. z ∈ k ⇒ v(z)=z) ∧ v(t)=c ⇒ " +
				"        v(b(e))=«univ»(p,c))"},
			{Name: "value", Text: "λv:(A → A). λρ:(num → A). " +
				"    module_sum(L.add,L.zero,E,λe:B. L.mul(v(b(e)),ρ(j(e))))"},
		},
		Binders: "∀L:field_on(A). ∀k:set(A). ∀t:A. ∀E:set(B). ∀S:set(num). ∀j:(B → num). ∀b:(B → A).",
		Hypotheses: []string{
			"subfield(L,k)",
			"t ∈ L.carrier",
			"finite(E)",
			"0 ∈ S",
			"∀e:B. e ∈ E ⇒ j(e) ∈ S ∧ b(e) ∈ «line»",
		},
		Conclusion: "∃P:((num → num) → A). " +
			"    P ∈ polynomial_algebra(«K»,S) ∧ " +
			"    (∀ρ:(num → A). ∀v:(A → A). " +
			"        (∀i:num. i ∈ S ⇒ ρ(i) ∈ k) ∧ " +
			"        ring_homomorphism(«B»,«K»,v) ∧ " +
			"        (∀z:A. z ∈ k ⇒ v(z)=z) ∧ " +
			"        v(t)=ρ(0) ⇒ " +
			"        polynomial_value(«K»,P,ρ)=«value»(v,ρ))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k *Expr[Set[A]],
		t *Expr[A],
		E *Expr[Set[B]],
		S *Expr[Set[Nat]],
		j *Arrow[B, Nat],
		b *Arrow[B, A],
		sub, tIn, finite, origin, data Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		l := a.TermAs[FieldOps[A]]("L")
		K := a.TermAs[RingOps[A]]("«K»")
		ops := a.Have(
			"the ring of constants uses the field operations",
			"«K».carrier=k ∧ «K».zero=L.zero ∧ «K».one=L.one ∧ «K».add=L.add ∧ «K».mul=L.mul",
			Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
			Basic())
		lawful := a.Have(
			"the constants form a commutative ring",
			"comm_ring_on(«K»)",
			By(sub, field.SubfieldCommRing.Read(L).At(k)))
		each := a.Have(
			"each coefficient is represented by one univariate polynomial",
			"∀e:B. e ∈ E ⇒ ∃p:(num → A). «good»(e,p)",
			a.ForEach(func(e *Expr[B]) Action {
				return By(
					L,
					sub,
					tIn,
					data.At(e),
					At(algebraic_element.PolynomialImageSpecializations, l, k, t, b.Apply(e)))
			}))
		p, coeff := a.ObtainAs[Fun[B, Fun[Nat, A]]](
			"choose a representative for every coefficient",
			"∃p:(B → num → A). ∀e:B. e ∈ E ⇒ «good»(e,p(e))",
			By(each, functions.ChooseOn.At(a.TermAs[Fun[B, Fun[Fun[Nat, A], Bool]]]("«good»"), E)),
			Named("p"))
		valid := a.Have(
			"the indices and coefficient polynomials lie in range",
			"∀e:B. e ∈ E ⇒ j(e) ∈ S ∧ polynomial_over(«K».zero,«K».carrier,p(e))",
			By(data, coeff, ops))
		P, row := a.ObtainAs[poly](
			"use the finite sum of the coefficient polynomials times their variables",
			"∃P:((num → num) → A). "+
				"    P ∈ polynomial_algebra(«K»,S) ∧ "+
				"    (∀ρ:(num → A). "+
				"        (∀i:num. i ∈ S ⇒ ρ(i) ∈ «K».carrier) ⇒ "+
				"        polynomial_value(«K»,P,ρ)=module_sum( "+
				"            «K».add,«K».zero,E,λe:B. «K».mul(polynomial_eval(«K».add,«K».zero,«K».mul,«K».one,p(e),ρ(0)),ρ(j(e)))))",
			By(lawful, finite, origin, valid, At(pe.CoordinateSumPolynomial, K, S, E, j, p)),
			Named("P"))
		a.Take(P)
		rule := a.Have(
			"the polynomial computes the coordinate row at every specialization",
			Statement{
				Binders: "∀ρ:(num → A). ∀v:(A → A).",
				Hypotheses: []string{
					"∀i:num. i ∈ S ⇒ ρ(i) ∈ k",
					"ring_homomorphism(«B», «K», v)",
					"∀z:A. z ∈ k ⇒ v(z) = z",
					"v(t) = ρ(0)",
				},
				Conclusion: "polynomial_value(«K», P, ρ) = «value»(v, ρ)",
			},
			Derive(func(d *Argument) {
				d.FixAs[Fun[Nat, A]]("ρ")
				d.FixAs[Fun[A, A]]("v")
				given := d.Assume()
				term := d.Have(
					"specialization reads the chosen representative of every coefficient",
					"∀e:B. e ∈ E ⇒ L.mul(«univ»(p(e),ρ(0)),ρ(j(e)))=L.mul(v(b(e)),ρ(j(e)))",
					By(origin, given, coeff))
				same := d.Have(
					"the two sums have equal terms",
					"module_sum(L.add,L.zero,E,λe:B. L.mul(«univ»(p(e),ρ(0)),ρ(j(e))))=«value»(v,ρ)",
					By(
						term,
						finite_sum.ModuleSumCongruence.At(
							d.TermAs[Op[A]]("L.add"),
							d.TermAs[A]("L.zero"),
							E,
							d.TermAs[Fun[B, A]]("λe:B. L.mul(«univ»(p(e),ρ(0)),ρ(j(e)))"),
							d.TermAs[Fun[B, A]]("λe:B. L.mul(v(b(e)),ρ(j(e)))"))))
				d.Show(
					"evaluation sends the row to the indicated linear expression",
					By(ops, row, given, same))
			}))
		a.Show(
			"one polynomial presents the row over every point of the base line",
			By(row, rule))
	}),
})}
