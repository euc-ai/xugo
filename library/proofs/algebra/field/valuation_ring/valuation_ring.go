// valuation_ring.go — a subring of a field and a proper ideal of it lie in a
// valuation ring of the field in which no member of the ideal is a unit; a
// valuation ring is integrally closed in its field; and over an algebraically
// closed field a monic polynomial over it whose value at c is a non-unit has a
// root ρ with c − ρ a non-unit.

package valuation_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ValuationRingDominates — A subring of a field and a proper ideal of it lie
// in a valuation ring of the field in which no member of the ideal is a
// unit: by Zorn's lemma there is a subring V of the field, maximal among the
// subrings holding R in which I generates a proper ideal K, the union of a
// chain of such subrings being one (ChainUnionSubring, ChainUnionSpanProper).
// A nonzero x has x x⁻¹ = 1, so one is not a value over K at x or not at x⁻¹
// (idealValuesUnitRelations); there V[x] or V[x⁻¹] is again such a subring
// (valuationAdjoin), which by maximality is V. A unit of V lying in I would
// put one in K.
var ValuationRingDominates = valuationRingDominatesThm{family.Add(registry.ProofEntry{
	Name: "ValuationRingDominates",
	Key:  "prop_6d235542ca4d72a8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀R I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), R)",
			"ring_ideal(restrict_ring(field_ring(F), R), I)",
			"F.one ∉ I",
		},
		Conclusion: "∃V:set(A). " +
			"    subring(field_ring(F), V) ∧ " +
			"    R ⊆ V ∧ " +
			"    (∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V) ∧ " +
			"    (∀x:A. x ∈ I ⇒ ¬ring_unit(restrict_ring(field_ring(F), V), x))",
	}, func(a *Argument, F field.FieldFact[on.F], R, I *Expr[Set[A]], h Fact) {
		given := a.Conjuncts(
			h,
			"R is a subring of F",
			"I is an ideal of R",
			"not holding one")
		ring := field.RingOn.Read(F)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		iInR := a.Have(
			"I lies in R",
			"I ⊆ R",
			By(given[1], ring_ideal.IdealSubset))
		candidates, cDef := a.LetAs[Set[Set[A]]](
			"candidates",
			"{B:set(A) | "+
				"    subring(field_ring(F), B) ∧ R ⊆ B ∧ F.one ∉ ideal_span(restrict_ring(field_ring(F), B), I)}")
		inCandidates := a.Have(
			"a candidate is a subring of F holding R in which I generates a proper ideal",
			"∀B:set(A). "+
				"    B ∈ candidates ⇔ "+
				"    subring(field_ring(F), B) ∧ R ⊆ B ∧ F.one ∉ ideal_span(restrict_ring(field_ring(F), B), I)",
			BySets(cDef))

		// R is a candidate, the ideal I generates in R being I.
		spanR := a.Have(
			"I generates I in R",
			"ideal_span(restrict_ring(field_ring(F), R), I) ⊆ I",
			By(given[1], ring_ideal.SpanLeast, set_order.SubsetRefl.At(I)))
		properR := a.Have(
			"which does not hold one",
			"F.one ∉ ideal_span(restrict_ring(field_ring(F), R), I)",
			BySets(spanR, given[2]))
		rIn := a.Have(
			"R is a candidate",
			"R ∈ candidates",
			By(inCandidates.At(R), given[0], set_order.SubsetRefl.At(R), properR))
		nonEmpty := a.Have(
			"so there are candidates",
			"candidates ≠ ∅",
			By(Normalized, rIn, set_basic.MemberNotEmpty.At(candidates)))
		chains := a.Have(
			"the union of a non-empty chain of candidates is a candidate",
			Statement{
				Binders: "∀c:set(set(A)).",
				Hypotheses: []string{
					"c ⊆ candidates",
					"c ≠ ∅",
					"∀s t:set(A). s ∈ c ∧ t ∈ c ⇒ s ⊆ t ∨ t ⊆ s",
				},
				Conclusion: "⋃c ∈ candidates",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Set[Set[A]]]("c")
				chain := b.Conjuncts(
					b.Assume(),
					"c is a family of candidates",
					"not empty",
					"any two of which are comparable")
				members := b.Have(
					"each member of c is a subring holding R, and so I, in which I generates a proper ideal",
					Statement{
						Binders:    "∀B:set(A).",
						Hypotheses: []string{"B ∈ c"},
						Conclusion: "subring(field_ring(F), B) ∧ " +
							"R ⊆ B ∧ " +
							"I ⊆ B ∧ " +
							"F.one ∉ ideal_span(restrict_ring(field_ring(F), B), I)",
					},
					BySets(cDef, chain[0], iInR))
				union := b.Have(
					"the union is a subring",
					"subring(field_ring(F), ⋃c)",
					By(chain[1], members, chain[2], At(comm_ring.ChainUnionSubring, fieldRing, c)))
				proper := b.Have(
					"in which I generates a proper ideal",
					"F.one ∉ ideal_span(restrict_ring(field_ring(F), ⋃c), I)",
					By(chain[1], members, chain[2], At(Read(ring_ideal.ChainUnionSpanProper, ring), I, c)))
				holds := b.Have(
					"and which holds R, as each member does",
					"R ⊆ ⋃c",
					BySets(chain[1], members))
				b.Show(
					"so the union is a candidate",
					By(inCandidates.At(b.TermAs[Set[A]]("⋃c")), union, holds, proper))
			}))
		V, maximal := a.ObtainAs[Set[A]](
			"by Zorn's lemma the candidates have a maximal member V",
			"∃V:set(A). V ∈ candidates ∧ (∀s:set(A). s ∈ candidates ∧ V ⊆ s ⇒ s = V)",
			By(nonEmpty, chains, order.ZornFamily.At(candidates)))
		vParts := a.Conjuncts(
			maximal,
			"V is a candidate",
			"and the only candidate containing V")
		vFacts := a.Conjuncts(
			a.Simplified(vParts[0], Fwd(inCandidates)),
			"V is a subring",
			"holding R",
			"in which I generates a proper ideal")
		iInV := a.Have(
			"I lies in V",
			"I ⊆ V",
			BySets(iInR, vFacts[1]))
		ringV := a.Have(
			"V is a ring under the operations of F",
			"comm_ring_on(restrict_ring(field_ring(F), V))",
			By(vFacts[0], comm_ring.SubringRingOn.Read(ring)))
		ideal := a.Have(
			"I generates an ideal K of V",
			"ring_ideal(restrict_ring(field_ring(F), V), ideal_span(restrict_ring(field_ring(F), V), I))",
			By(iInV, ring_ideal.SpanIdeal.Read(ringV)))
		K, kDef := a.LetAs[Set[A]]("K", "ideal_span(restrict_ring(field_ring(F), V), I)")

		// The maximality of V, read off at a point adjoined to it.
		adjoin := a.Have(
			"V holds every y of F at which one is not the value of a polynomial over K",
			"∀y:A. y ∈ F.carrier ∧ F.one ∉ polynomial_image(field_ring(F), K, y) ⇒ y ∈ V",
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				yParts := b.Conjuncts(
					b.Assume(),
					"y lies in F",
					"one is not a value at y over K")
				W, wDef := b.LetAs[Set[A]]("W", "polynomial_image(field_ring(F), V, y)")
				adjoined := b.Have(
					"W = V[y] is a subring holding V and y, in which I generates a proper ideal",
					"subring(field_ring(F), W) ∧ "+
						"V ⊆ W ∧ "+
						"y ∈ W ∧ "+
						"F.one ∉ ideal_span(restrict_ring(field_ring(F), W), I)",
					By(
						Normalized,
						wDef,
						kDef,
						vFacts[0],
						iInV,
						yParts[0],
						yParts[1],
						At(Read(valuationAdjoin, F), V, I, y)))
				candidate := b.Have(
					"so W is a candidate",
					"W ∈ candidates",
					BySets(inCandidates.At(W), vFacts[1], adjoined))
				b.Show(
					"which by the maximality of V is V",
					By(Normalized, vParts[1].At(W), candidate, adjoined))
			}))
		valuation := a.Have(
			"of a nonzero x of F, x or its inverse lies in V",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				nonzero := b.Assume()
				xIn := b.Conjuncts(
					nonzero,
					"x lies in F",
					"and is not zero")[0]
				inverse := b.TermAs[A]("F.inv(x)")
				inverseIn := b.Have(
					"its inverse lies in F",
					"F.inv(x) ∈ F.carrier",
					By(xIn, field.InvIn.Read(F)))
				product := b.Have(
					"and x x⁻¹ = 1",
					"x * F.inv(x) = F.one",
					By(nonzero, field.MulRightInverseOn.Read(F)))
				oneSide := b.Have(
					"one is not a value over K at x, or not at x⁻¹, else one would lie in K",
					"F.one ∉ polynomial_image(field_ring(F), K, x) ∨ "+
						"F.one ∉ polynomial_image(field_ring(F), K, F.inv(x))",
					By(
						vFacts[0],
						ideal,
						xIn,
						inverseIn,
						product,
						vFacts[2],
						At(Read(idealValuesUnitRelations, ring), V, K, x, inverse)))
				b.Show(
					"so x or x⁻¹ lies in V",
					By(oneSide, adjoin.At(x), adjoin.At(inverse), xIn, inverseIn))
			}))
		nonUnits := a.Have(
			"no member of I is a unit of V",
			"∀x:A. x ∈ I ⇒ ¬ring_unit(restrict_ring(field_ring(F), V), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				inK := b.Have(
					"x lies in K",
					"x ∈ K",
					BySets(
						kDef,
						xIn,
						ring_ideal.SpanContains.At(b.TermAs[RingOps[A]]("restrict_ring(field_ring(F), V)"), I)))
				b.Show(
					"a unit of V in K would put one in K",
					By(ideal, vFacts[2], inK, ring_ideal.UnitNotInProperIdeal.Read(ringV).At(K, x)))
			}))
		a.Take(V)
		a.Show(
			"V is a valuation ring of F holding R in which no member of I is a unit",
			By(vFacts[0], vFacts[1], valuation, nonUnits))
	}),
	Reading: "Chevalley's extension theorem, stated without the notion of a place: the valuation " +
		"property is the clause that of a nonzero element and its inverse one lies in V. The ideal " +
		"is asked proper as 1 ∉ I. For I the zero ideal the field itself serves. The statement is " +
		"general algebra and is in this chapter only because the étale site is its one reader.",
})}

// integralWithInverseIn — An element of a field integral over a subring V lies
// in V once it has an inverse in V: x is a root of a monic p over V of degree
// m + 1, so xᵐ⁺¹ is the value at x of a polynomial over V of length m + 1
// (IntegralShortRepresentative); read in the other order (idealValuesReversal),
// yᵐ xᵐ⁺¹, which is x, is a member c of V times yᵐ plus the value w at y of a
// polynomial over V, and w lies in V with y.
var integralWithInverseIn = integralWithInverseInThm{family.Add(registry.ProofEntry{
	Name: "integralWithInverseIn",
	Key:  "prop_ed99d1bad5ad37a4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A). ∀x y:A.",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"x ∈ F.carrier",
			"integral_over(restrict_ring(field_ring(F), V), x)",
			"y ∈ V",
			"y * x = F.one",
		},
		Conclusion: "x ∈ V",
	}, func(a *Argument, F field.FieldFact[on.F], V *Expr[Set[A]], x, y *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"V is a subring of F",
			"x lies in F",
			"x is integral over V",
			"y lies in V",
			"y is an inverse of x")
		ring := field.RingOn.Read(F)
		multiplication := comm_ring.MulMonoidOn.Read(ring)
		ringV := a.Have(
			"V is a ring under the operations of F",
			"comm_ring_on(restrict_ring(field_ring(F), V))",
			By(given[0], comm_ring.SubringRingOn.Read(ring)))
		yIn := a.Have(
			"y lies in F",
			"y ∈ F.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), given[3]))
		xm, ym := a.MemberOf[on.F](x, given[1]), a.MemberOf[on.F](y, yIn)
		p, root := a.UnpackAs[Fun[Nat, A]](a.Unfolded(given[2], integral_element.IntegralOverDef), "p")
		polynomialP := a.Conjuncts(
			root,
			"p is over V",
			"monic",
			"of positive degree",
			"and has the root x")
		m, degree := a.ObtainAs[Nat](
			"its degree is m + 1",
			"∃m:num. polynomial_degree(p) = m + 1",
			Witness(a.TermAs[Nat]("polynomial_degree(p) - 1")),
			ByArith(polynomialP[2]))
		top := a.TermAs[Nat]("m + 1")
		power := a.TermAs[A]("monoid_pow(F.mul, F.one, x, m + 1)")
		adjoined := a.Have(
			"xᵐ⁺¹ is the value at x of the monomial of degree m + 1, a polynomial over V",
			"monoid_pow(F.mul, F.one, x, m + 1) ∈ polynomial_image(field_ring(F), V, x)",
			Simp(Fwd(algebraic_element.PolynomialImageDef)),
			By(
				polynomial_evaluation.EvalBasisVector.Read(ring).At(top, xm),
				polynomial.BasisVectorOver.Read(ringV).At(top)))
		short := a.Have(
			"so it is the value at x of a polynomial over V of length m + 1, the degree of p",
			"monoid_pow(F.mul, F.one, x, m + 1) ∈ "+
				"{polynomial_eval(q, x):A | q:num → A | polynomial_over(V, q) ∧ vec⟨m + 1⟩(q)}",
			By(
				given[0],
				polynomialP[0],
				polynomialP[1],
				polynomialP[3],
				adjoined,
				degree,
				integral_element.IntegralShortRepresentative.Read(F).At(V, xm, power, p)))
		_, _, reversal := a.Obtain2As[A, A](
			"read in the other order, yᵐ xᵐ⁺¹ is a member c of V times "+
				"yᵐ plus the value w at y of a polynomial over V of length m",
			"∃c w:A. "+
				"    c ∈ V ∧ "+
				"    w ∈ {polynomial_eval(q, y):A | q:num → A | polynomial_over(V, q) ∧ vec⟨m⟩(q)} ∧ "+
				"    monoid_pow(F.mul, F.one, y, m) * monoid_pow(F.mul, F.one, x, m + 1) = "+
				"    c * monoid_pow(F.mul, F.one, y, m) + w",
			By(
				given[0],
				ring_ideal.CarrierIdeal.Read(ringV),
				given[4],
				short,
				idealValuesReversal.Read(ring).At(V, V, ym, xm, m, power)),
			Named("c", "w"))
		parts := a.Conjuncts(
			reversal,
			"c lies in V",
			"w is such a value",
			"and yᵐ xᵐ⁺¹ = c yᵐ + w")
		wIn := a.Have(
			"w lies in V, y lying in V",
			"w ∈ V",
			By(parts[1], given[3], polynomial_evaluation.EvalIn.Read(ringV)))
		identity := a.Have(
			"yᵐ xᵐ⁺¹ is x, as yᵐ xᵐ = 1",
			"monoid_pow(F.mul, F.one, y, m) * monoid_pow(F.mul, F.one, x, m + 1) = x",
			ByArith(
				F,
				xm,
				ym,
				Scaled(x, GroupPremises(given[4], comm_monoid.PowInverseOn.Read(multiplication).At(ym, xm, m))),
				Scaled(
					a.TermAs[A]("monoid_pow(F.mul, F.one, y, m)"),
					comm_monoid.PowAddOn.Read(multiplication).At(xm, m, a.TermAs[Nat]("1")))))
		a.Show(
			"so x = c yᵐ + w lies in V",
			By(
				Normalized,
				identity,
				parts[2],
				parts[0],
				wIn,
				given[3],
				comm_ring.AddIn.Read(ringV),
				comm_ring.MulIn.Read(ringV),
				comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringV))))
	}),
})}

// ValuationRingIntegrallyClosed — A valuation ring of a field is integrally
// closed in the field: of an element x of the field integral over V, zero lies
// in V, and a nonzero x lies in V or has its inverse there, and then lies in V
// all the same (integralWithInverseIn).
var ValuationRingIntegrallyClosed = valuationRingIntegrallyClosedThm{family.Add(registry.ProofEntry{
	Name: "ValuationRingIntegrallyClosed",
	Key:  "prop_95bd8fa4ac1c2358",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
		},
		Conclusion: "integrally_closed_in(restrict_ring(field_ring(F), V), F.carrier)",
	}, func(a *Argument, F field.FieldFact[on.F], V *Expr[Set[A]], h Fact) {
		given := a.Conjuncts(
			h,
			"V is a subring of F",
			"of a nonzero x of F, x or its inverse lies in V")
		a.Show(
			"V holds every element of F integral over it",
			Unfold(integral_element.IntegrallyClosedDef),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xParts := b.Conjuncts(
					b.Assume(),
					"x lies in F",
					"and is integral over V")
				nonzero := b.Unless(
					b.TermAs[Bool]("x = F.zero"),
					"zero lies in V",
					Given(func(c *Argument, isZero Fact) {
						c.Do(By(Normalized, isZero, comm_ring.SubringZero.Read(given[0])))
					}))
				xm := b.MemberOf[on.F](x, xParts[0])
				b.Show(
					"x or x⁻¹ lies in V, and x⁻¹ x = 1",
					By(
						nonzero,
						given[1].At(x),
						xParts[0],
						xParts[1],
						given[0],
						At(Read(integralWithInverseIn, F), V, x, b.TermAs[A]("F.inv(x)")),
						field.MulLeftInverseOn.Read(F).At(xm)))
			}))
	}),
})}

// ValuationRootNearResidue — A monic polynomial over a valuation ring of an
// algebraically closed field whose value at c is a non-unit has a root ρ with
// c − ρ a non-unit: by induction on the degree. A monic polynomial of degree
// zero is one, a unit at c. One of degree n + 1 has a root ρ in the closed
// field, integral over V and so in V (ValuationRingIntegrallyClosed); it is
// x − ρ times a monic q over V of degree n (MonicRootFactorization), and its
// value at c is (c − ρ) q(c). A product of two units is a unit, so c − ρ is a
// non-unit, and ρ serves, or q(c) is one, and the root of q the induction
// gives is a root of the polynomial.
var ValuationRootNearResidue = valuationRootNearResidueThm{family.Add(registry.ProofEntry{
	Name: "ValuationRootNearResidue",
	Key:  "prop_c0fc95889d86de39",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A). ∀h:(num → A). ∀c:A.",
		Hypotheses: []string{
			"algebraically_closed_field(F)",
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
			"polynomial_over(V, h)",
			"polynomial_monic(h)",
			"c ∈ V",
			"¬ring_unit(restrict_ring(field_ring(F), V), polynomial_eval(h, c))",
		},
		Conclusion: "∃ρ:A. " +
			"    ρ ∈ F.carrier ∧ " +
			"    polynomial_eval(h, ρ) = F.zero ∧ " +
			"    c - ρ ∈ V ∧ " +
			"    ¬ring_unit(restrict_ring(field_ring(F), V), c - ρ)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		V *Expr[Set[A]],
		h *Arrow[Nat, A],
		c *Expr[A],
		hyp Fact,
	) {
		given := a.Conjuncts(
			hyp,
			"F is algebraically closed",
			"V is a subring of F",
			"of a nonzero x of F, x or its inverse lies in V",
			"h is over V",
			"h is monic",
			"c lies in V",
			"h(c) is not a unit of V")
		ring := field.RingOn.Read(F)
		ringV := a.Have(
			"V is a ring under the operations of F",
			"comm_ring_on(restrict_ring(field_ring(F), V))",
			By(given[1], comm_ring.SubringRingOn.Read(ring)))
		domainV := a.Have(
			"and a domain, lying in a field",
			"integral_domain_on(restrict_ring(field_ring(F), V))",
			By(given[1], integral_domain.SubringOfFieldDomain.Read(F)))
		closedField := a.Unfolded(given[0], algebraic_closure.AlgebraicallyClosedDef)
		closedV := a.Unfolded(
			GroupPremises(given[1], given[2], At(Read(ValuationRingIntegrallyClosed, F), V)),
			integral_element.IntegrallyClosedDef)
		cm := a.MemberOf[on.Any](c, given[5])
		descent := a.Have(
			"for every n, a monic g over V of degree n whose value at c is "+
				"not a unit of V has a root ρ in F with c − ρ a non-unit of V",
			Statement{
				Binders: "∀n:num. ∀g:(num → A).",
				Hypotheses: []string{
					"polynomial_over(V, g)",
					"polynomial_monic(g)",
					"polynomial_degree(g) = n",
					"¬ring_unit(restrict_ring(field_ring(F), V), polynomial_eval(g, c))",
				},
				Conclusion: "∃ρ:A. " +
					"    ρ ∈ F.carrier ∧ " +
					"    polynomial_eval(g, ρ) = F.zero ∧ " +
					"    c - ρ ∈ V ∧ " +
					"    ¬ring_unit(restrict_ring(field_ring(F), V), c - ρ)",
			},
			Derive(func(b *Argument) {
				b.Induct("n")
				b.Base(
					"a monic polynomial of degree zero is one, a unit at c",
					func(d *Argument) {
						g := d.FixAs[Fun[Nat, A]]("g")
						gParts := d.Conjuncts(
							d.Assume(),
							"g is over V",
							"monic",
							"of degree zero",
							"and g(c) is not a unit of V")
						d.Show(
							"g(c) is its constant coefficient, which is one",
							By(
								gParts[0],
								gParts[2],
								gParts[3],
								d.Unfolded(gParts[1], polynomial.PolynomialMonicDef),
								polynomial_evaluation.DegreeZeroEval.Read(ringV).At(g, cm),
								ring_ideal.OneUnit.Read(ringV)))
					})
				b.Step(
					"a root ρ of g splits off x − ρ, and g(c) = (c − ρ) q(c)",
					func(d *Argument, ih Fact) {
						g := d.FixAs[Fun[Nat, A]]("g")
						gParts := d.Conjuncts(
							d.Assume(),
							"g is over V",
							"monic",
							"of degree n + 1",
							"and g(c) is not a unit of V")
						gOverF := d.Have(
							"g is a polynomial over F",
							"polynomial_over(F.carrier, g)",
							By(gParts[0], polynomial.PolynomialOverMono, comm_ring.SubringSubset.Read(given[1])))
						positive := d.Have(
							"of positive degree",
							"0 < polynomial_degree(g)",
							ByArith(gParts[2]))
						rho, root := d.UnpackAs[A](
							GroupPremises(gOverF, positive, closedField.At(g)),
							"ρ")
						rootParts := d.Conjuncts(
							root,
							"ρ lies in F",
							"and is a root of g")
						integral := d.Have(
							"ρ is integral over V, a root of the monic g",
							"integral_over(restrict_ring(field_ring(F), V), ρ)",
							Unfold(integral_element.IntegralOverDef),
							Witness(g),
							By(gParts[0], gParts[1], positive, rootParts[1]))
						rhoInV := d.Have(
							"so ρ lies in V",
							"ρ ∈ V",
							By(rootParts[0], integral, closedV.At(rho)))
						q, factor := d.UnpackAs[Fun[Nat, A]](
							GroupPremises(
								gParts[0],
								gParts[1],
								rhoInV,
								rootParts[1],
								At(Read(polynomial_roots.MonicRootFactorization, domainV), g, rho)),
							"q")
						qParts := d.Conjuncts(
							factor,
							"q is over V",
							"q is monic",
							"g is (x − ρ) q",
							"and one degree up")
						rhom := d.MemberOf[on.Any](rho, rhoInV)
						linear := d.TermAs[Fun[Nat, A]]("basis_vector(1) - ρ • basis_vector(0)")
						value := d.Have(
							"g(c) = (c − ρ) q(c)",
							"polynomial_eval(g, c) = (c - ρ) * polynomial_eval(q, c)",
							By(
								qParts[2],
								qParts[0],
								polynomial_evaluation.EvalMul.Read(ringV).At(linear, q, cm),
								polynomial_roots.LinearFactor.Read(ringV).At(rhom)))
						unit := d.Assuming(
							d.TermAs[Bool]("ring_unit(restrict_ring(field_ring(F), V), c - ρ)"),
							"when c − ρ is not a unit of V, ρ serves",
							Given(func(e *Argument, nonunit Fact) {
								e.Take(rho)
								e.Show(
									"ρ is a root of g in F, and c − ρ is a non-unit of V",
									By(nonunit, rootParts[0], rootParts[1], comm_ring.SubIn.Read(ringV).At(cm, rhom)))
							}))
						qNonunit := d.Have(
							"else q(c) is not a unit of V, as (c − ρ) q(c) = g(c) is not",
							"¬ring_unit(restrict_ring(field_ring(F), V), polynomial_eval(q, c))",
							By(
								gParts[3],
								value,
								unit,
								ring_ideal.RingUnitMul.Read(ringV).At(
									d.TermAs[A]("c - ρ"),
									d.TermAs[A]("polynomial_eval(q, c)"))))
						qDegree := d.Have(
							"q has degree n",
							"polynomial_degree(q) = n",
							ByArith(gParts[2], qParts[3]))
						sigma, nearRoot := d.UnpackAs[A](
							GroupPremises(qParts[0], qParts[1], qDegree, qNonunit, ih.At(q)),
							"σ")
						sigmaParts := d.Conjuncts(
							nearRoot,
							"σ lies in F",
							"and is a root of q",
							"c − σ lies in V",
							"and is not a unit of V")
						qOverF := d.Have(
							"q is a polynomial over F",
							"polynomial_over(F.carrier, q)",
							By(qParts[0], polynomial.PolynomialOverMono, comm_ring.SubringSubset.Read(given[1])))
						rhoF := d.MemberOf[on.F](rho, rootParts[0])
						sigmaF := d.MemberOf[on.F](sigma, sigmaParts[0])
						gAtSigma := d.Have(
							"a root of q is a root of g = (x − ρ) q",
							"polynomial_eval(g, σ) = F.zero",
							By(
								qParts[2],
								qOverF,
								sigmaParts[1],
								polynomial_roots.LinearFactor.Read(ring).At(rhoF),
								polynomial_evaluation.EvalMulRoot.Read(ring).At(q, linear, sigmaF)))
						d.Take(sigma)
						d.Show(
							"σ is a root of g in F, with c − σ a non-unit of V",
							By(sigmaParts[0], gAtSigma, sigmaParts[2], sigmaParts[3]))
					})
			}))
		a.Show(
			"h is one of them, at its own degree",
			By(given[3], given[4], given[6], descent.At(a.TermAs[Nat]("polynomial_degree(h)"), h)))
	}),
})}
