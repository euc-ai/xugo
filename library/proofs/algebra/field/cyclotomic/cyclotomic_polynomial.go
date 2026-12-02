// cyclotomic_polynomial.go — the n-th cyclotomic polynomial of a field of
// characteristic zero holding an element ζ of order n: it is the minimal
// polynomial of ζ over ℚ, so it has integer coefficients, is irreducible over
// ℚ, and has degree φ(n). The minimal polynomial f of ζ vanishes at every
// power of ζ prime to n, the elements of order n; every root of f has order
// n; and f, separable and split in L, is the product of x − z over its
// roots.

package cyclotomic

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// CyclotomicMinimalPolynomial — in a field of characteristic zero, the minimal
// polynomial over ℚ of an element ζ of order n is the n-th cyclotomic
// polynomial of the field. Let f be the minimal polynomial; it divides xⁿ − 1.
// The elements of order n are the powers ζᵏ with k prime to n, each with
// minimal polynomial f (Dedekind), so f vanishes there. Conversely a root α of
// f is an n-th root of unity of some order e ≤ n, and f, being α's minimal
// polynomial, divides xᵉ − 1, so ζᵉ = 1 and e = n. So the roots of f in L are
// the elements of order n; f is separable and splits in L, a divisor of
// xⁿ − 1, so it has as many roots as its degree and is the product of x − z
// over them: Φₙ.
var CyclotomicMinimalPolynomial = cyclotomicMinimalPolynomialThm{family.Add(registry.ProofEntry{
	Name: "CyclotomicMinimalPolynomial",
	Key:  "prop_f489d552bcc033b9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀ζ:A. ∀n:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"ζ ∈ L.carrier",
			"0 < n",
			"group_element_order(field_units(L), ζ) = n",
		},
		Conclusion: "minimal_polynomial(L, rational_image(L), ζ) = cyclotomic_polynomial(L, n)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		ζ *Expr[A],
		n *Expr[Nat],
		characteristic, ζIn, positive, order Fact,
	) {
		ring := field.RingOn.Read(L)
		powersMonoid := comm_ring.MulMonoidOn.Read(ring)
		units := a.TermAs[group.GroupOps[A]]("field_units(L)")
		ringRecord := a.TermAs[RingOps[A]]("field_ring(L)")
		rationals := a.TermAs[Set[A]]("rational_image(L)")
		xn1 := a.TermAs[Fun[Nat, A]]("«xⁿ−1»")
		ζm := a.MemberOf[on.L](ζ, ζIn)
		f, fDef := a.LetAs[Fun[Nat, A]]("f", "minimal_polynomial(L, rational_image(L), ζ)")
		root := a.Have(
			"ζ is an n-th root of unity",
			"monoid_pow(L.mul, L.one, ζ, n) = L.one",
			By(ζm, positive, order, roots_of_unity.PositiveOrderRootOfUnity.Read(L).At(ζm, n)))
		fields := a.Conjuncts(
			a.Have(
				"ℚ is a subfield of L",
				"subfield(L, rational_image(L)) ∧ rational_image(L) ⊆ L.carrier",
				By(
					characteristic,
					characteristic_zero.RationalEmbedding.Read(L),
					field.SubfieldSubring.Read(L).At(rationals),
					comm_ring.SubringSubset.At(ringRecord, rationals))),
			"ℚ is a subfield of L",
			"ℚ lies in L")
		minimal := a.Conjuncts(
			a.Have(
				"ζ is algebraic over ℚ, and f divides xⁿ − 1 over ℚ",
				"algebraic_over(L, rational_image(L), ζ) ∧ "+
					"polynomial_divides(restrict_ring(field_ring(L), rational_image(L)), f, «xⁿ−1»)",
				By(
					fDef,
					characteristic,
					ζm,
					positive,
					root,
					roots_of_unity.RootOfUnityMinimalPolynomial.Read(L).At(ζm, n))),
			"ζ is algebraic over ℚ",
			"f divides xⁿ − 1 over ℚ")
		fFacts := a.Conjuncts(
			a.Have(
				"f is a monic polynomial over ℚ, irreducible over ℚ, vanishing at ζ",
				"polynomial_over(rational_image(L), f) ∧ "+
					"polynomial_monic(f) ∧ "+
					"polynomial_eval(f, ζ) = L.zero ∧ "+
					"polynomial_irreducible(restrict_ring(field_ring(L), rational_image(L)), f)",
				By(
					fDef,
					fields[0],
					ζm,
					minimal[0],
					algebraic_element.MinimalPolynomialSpec.Read(L).At(rationals, ζm),
					algebraic_element.MinimalPolynomialIrreducible.Read(L).At(rationals, ζm))),
			"f is over ℚ",
			"f is monic",
			"f vanishes at ζ",
			"f is irreducible over ℚ")
		primitive := a.Have(
			"the elements of order n are the powers of ζ prime to n",
			"«primitive» = image(λk:num. monoid_pow(L.mul, L.one, ζ, k), {k:num | k < n ∧ nat_coprime(k, n)})",
			By(ζm, positive, order, roots_of_unity.PrimitiveRootsArePowers.Read(L).At(ζm, n)))
		conjugates := a.Have(
			"f vanishes at every power of ζ prime to n, whose minimal polynomial over ℚ is f",
			"∀k:num. nat_coprime(k, n) ⇒ polynomial_eval(f, monoid_pow(L.mul, L.one, ζ, k)) = L.zero",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				coprime := b.Assume()
				ζkm := comm_monoid.PowIn.Read(powersMonoid).At(ζm, k)
				algebraicPower := b.Have(
					"ζᵏ is again an n-th root of unity, so algebraic over ℚ",
					"algebraic_over(L, rational_image(L), monoid_pow(L.mul, L.one, ζ, k))",
					By(
						characteristic,
						ζkm,
						positive,
						root,
						comm_monoid.RootOfUnityPowOn.Read(powersMonoid).At(ζm, n, k),
						roots_of_unity.RootOfUnityMinimalPolynomial.Read(L).At(ζkm, n)))
				b.Show(
					"ζᵏ has minimal polynomial f over ℚ, which vanishes at ζᵏ",
					By(
						fDef,
						characteristic,
						ζm,
						root,
						coprime,
						fields[0],
						ζkm,
						algebraicPower,
						RootOfUnityCoprimeConjugate.Read(L).At(ζm, n, k),
						algebraic_element.MinimalPolynomialSpec.Read(L).At(rationals, ζkm)))
			}))
		fInL := a.Conjuncts(
			a.Have(
				"f is a polynomial over L dividing xⁿ − 1 there, ℚ lying in L",
				"polynomial_over(L.carrier, f) ∧ polynomial_divides(field_ring(L), f, «xⁿ−1»)",
				By(
					fields[1],
					fFacts[0],
					minimal[1],
					polynomial.PolynomialOverMono,
					polynomial_division.DividesMono.At(ringRecord, rationals, f, xn1))),
			"f is over L",
			"f divides xⁿ − 1 over L")
		orders := a.Have(
			"every root of f in L has order n",
			"∀α:A. α ∈ L.carrier ∧ polynomial_eval(f, α) = L.zero ⇒ group_element_order(field_units(L), α) = n",
			Derive(func(b *Argument) {
				α := b.FixAs[A]("α")
				rootα := b.Conjuncts(
					b.Assume(),
					"α lies in L",
					"f vanishes at α")
				αm := b.MemberOf[on.L](α, rootα[0])
				αRoot := b.Have(
					"α, a root of f, is a root of xⁿ − 1: an n-th root of unity",
					"monoid_pow(L.mul, L.one, α, n) = L.one",
					By(
						fInL[0],
						fInL[1],
						αm,
						rootα[1],
						polynomial_evaluation.DividesRoot.Read(ring).At(f, xn1, αm),
						separable_polynomial.PowerMinusOneRoot.Read(ring).At(n, αm)))
				e, eDef := b.LetAs[Nat]("e", "group_element_order(field_units(L), α)")
				orderα := b.Conjuncts(
					b.Have(
						"so α has a positive order e ≤ n, and αᵉ = 1",
						"0 < e ∧ monoid_pow(L.mul, L.one, α, e) = L.one ∧ e ≤ n",
						By(eDef, positive, αRoot, cyclic_group.OrderLeast.At(units, α, n), roots_of_unity.FieldUnitsDef)),
					"e is positive",
					"αᵉ = 1",
					"e ≤ n")
				xe1 := b.TermAs[Fun[Nat, A]]("basis_vector(e) - basis_vector(0)")
				dividesE := b.Have(
					"f, irreducible and monic over ℚ with root α, is α's minimal polynomial, which divides xᵉ − 1",
					"polynomial_divides(field_ring(L), f, basis_vector(e) - basis_vector(0))",
					By(
						characteristic,
						αm,
						orderα[0],
						orderα[1],
						fields[0],
						fields[1],
						fFacts[3],
						fFacts[1],
						rootα[1],
						algebraic_element.MinimalPolynomialUnique.Read(L).At(rationals, αm, f),
						roots_of_unity.RootOfUnityMinimalPolynomial.Read(L).At(αm, e),
						polynomial_division.DividesMono.At(ringRecord, rationals, f, xe1)))
				ζRoot := b.Have(
					"so ζ, a root of f, is an e-th root of unity",
					"monoid_pow(L.mul, L.one, ζ, e) = L.one",
					By(
						fInL[0],
						dividesE,
						ζm,
						fFacts[2],
						polynomial_evaluation.DividesRoot.Read(ring).At(f, xe1, ζm),
						separable_polynomial.PowerMinusOneRoot.Read(ring).At(e, ζm)))
				b.Show(
					"and n, the order of ζ, is at most e: so e = n",
					ByArith(orderα[0], ζRoot, orderα[2], order, eDef, cyclic_group.OrderLeast.At(units, ζ, e)))
			}))
		roots := a.Have(
			"so the roots of f in L are exactly the elements of order n",
			"polynomial_roots(L.carrier, f) = «primitive»",
			BySets(
				orders,
				conjugates,
				primitive,
				polynomial_roots.PolynomialRootsDef,
				comm_monoid.PowIn.Read(powersMonoid).AsFact().At(ζ)))
		separable := a.Have(
			"f, irreducible over ℚ in characteristic zero, is separable over ℚ, so over L",
			"polynomial_separable(field_ring(L), f)",
			By(
				characteristic,
				fields[0],
				fields[1],
				fFacts[3],
				separable_polynomial.CharZeroIrreducibleSeparable.Read(L).At(rationals, f),
				separable_polynomial.SeparableMono.At(ringRecord, rationals, f)))
		splits := a.Have(
			"f splits in L, a divisor of xⁿ − 1, which splits there",
			"polynomial_splits(field_ring(L), f)",
			By(
				ζm,
				positive,
				order,
				fInL[1],
				roots_of_unity.PowerMinusOneSplits.Read(L).At(ζm, n),
				separable_polynomial.SplitsDivisor.Read(ring).At(f, xn1)))
		count := a.Have(
			"so f has as many roots in L as its degree, and they are the elements of order n",
			"has_size(«primitive», polynomial_degree(f))",
			By(fInL[0], separable, splits, roots, separable_polynomial.SeparableSplitsRoots.Read(L).At(f)))
		a.Show(
			"so f is the product of x − z over the elements z of order n, which is Φₙ",
			Simp(Fwd(CyclotomicPolynomialDef)),
			By(
				fInL[0],
				fFacts[1],
				roots,
				count,
				separable_polynomial.MonicRootsProduct.Read(L).At(f, a.TermAs[Set[A]]("«primitive»"))))
	}),
})}

// CyclotomicIrreducible — when a field of characteristic zero holds an element
// ζ of order n, its n-th cyclotomic polynomial has integer coefficients, is
// irreducible over ℚ, and has degree φ(n). It is the minimal polynomial of ζ
// over ℚ, which has integer coefficients, ζ being an n-th root of unity; and
// it is the product of x − z over the φ(n) elements z of order n.
var CyclotomicIrreducible = cyclotomicIrreducibleThm{family.Add(registry.ProofEntry{
	Name: "CyclotomicIrreducible",
	Key:  "prop_c920d9692ca95d9e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀n:num.",
		Hypotheses: []string{
			"characteristic_zero(field_ring(L))",
			"0 < n",
			"∃ζ:A. ζ ∈ L.carrier ∧ group_element_order(field_units(L), ζ) = n",
		},
		Conclusion: "polynomial_over(integer_image(field_ring(L)), cyclotomic_polynomial(L, n)) ∧ " +
			"polynomial_irreducible(restrict_ring(field_ring(L), rational_image(L)), " +
			"    cyclotomic_polynomial(L, n)) ∧ " +
			"polynomial_degree(cyclotomic_polynomial(L, n)) = totient(n)",
	}, func(a *Argument, L field.FieldFact[on.L], n *Expr[Nat], characteristic, positive, holds Fact) {
		ζ, ζFacts := a.UnpackAs[A](holds, "ζ")
		element := a.Conjuncts(
			ζFacts,
			"ζ lies in L",
			"ζ has order n")
		ζm := a.MemberOf[on.L](ζ, element[0])
		primitive := a.TermAs[Set[A]]("«primitive»")
		minimal := a.Have(
			"Φₙ is the minimal polynomial of ζ over ℚ",
			"minimal_polynomial(L, rational_image(L), ζ) = cyclotomic_polynomial(L, n)",
			By(characteristic, ζm, positive, element[1], CyclotomicMinimalPolynomial.Read(L).At(ζm, n)))
		root := a.Have(
			"ζ is an n-th root of unity",
			"monoid_pow(L.mul, L.one, ζ, n) = L.one",
			By(ζm, positive, element[1], roots_of_unity.PositiveOrderRootOfUnity.Read(L).At(ζm, n)))
		sizes := a.Have(
			"the elements of order n are φ(n) in number, and lie in L",
			"has_size(«primitive», totient(n)) ∧ «primitive» ⊆ L.carrier",
			BySets(ζm, positive, element[1], roots_of_unity.PrimitiveRootsArePowers.Read(L).At(ζm, n)))
		degree := a.Have(
			"Φₙ, the product of x − z over them, has degree φ(n)",
			"polynomial_degree(cyclotomic_polynomial(L, n)) = totient(n)",
			Simp(Fwd(CyclotomicPolynomialDef)),
			By(
				sizes,
				cardinality.HasSizeDef.At(primitive, a.TermAs[Nat]("totient(n)")),
				field.OneNotZeroOn.Read(L),
				separable_polynomial.LinearProductMonic.Read(field.RingOn.Read(L)).At(primitive)))
		a.Show(
			"so Φₙ, the minimal polynomial of ζ over ℚ, has integer "+
				"coefficients, is irreducible over ℚ, and has degree φ(n)",
			minimal.RwRev(),
			SplitConjAll(
				Case(
					"the minimal polynomial of an n-th root of unity has integer coefficients",
					By(characteristic, positive, root, rootOfUnityMinimalPolynomialIntegral.Read(L).At(ζm, n))),
				Case(
					"ζ is algebraic over the subfield ℚ, so its minimal polynomial is irreducible over ℚ",
					By(
						characteristic,
						positive,
						root,
						characteristic_zero.RationalEmbedding.Read(L),
						roots_of_unity.RootOfUnityMinimalPolynomial.Read(L).At(ζm, n),
						algebraic_element.MinimalPolynomialIrreducible.Read(L).At(
							a.TermAs[Set[A]]("rational_image(L)"), ζm))),
				Case(
					"the degree is φ(n), as found above",
					By(degree))))
	}),
})}
