// uniformizer.go — an element of order one at a nonzero prime of a number
// field, read off the unique factorization of the ideals of its integers.

package local_fields

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NumberFieldUniformizer — at a nonzero prime P of a number field some
// nonzero element of the field has order exactly one at P. The integers 𝒪
// are a Dedekind ring, so P is maximal and invertible, and the ideal
// products P₁ and P₂ with exponent one and two at P are distinct, P₂ inside
// P₁, by unique factorization. An x in P₁ and not in P₂ is a nonzero
// integer; P₁ and P₂ are the first and second powers of P, so the order of
// x at P is at least one and not two.
var NumberFieldUniformizer = numberFieldUniformizerThm{family.Add(registry.ProofEntry{
	Name: "NumberFieldUniformizer",
	Key:  "prop_d3ea7c5059b66ac4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "∃π:complex. π ∈ K.carrier ∧ π ≠ K.zero ∧ nf_order(K, P, π) = &1",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
			{Name: "one", Text: "λm:set(complex). COND(m = P, 1, 0)"},
			{Name: "two", Text: "λm:set(complex). COND(m = P, 2, 0)"},
			{Name: "P1", Text: "ideal_exponent_product(«R», «one»)"},
			{Name: "P2", Text: "ideal_exponent_product(«R», «two»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		integers := a.TermAs[Set[Complex]]("«O»")
		ring := a.TermAs[module_record.RingOps[Complex]]("«R»")
		one := a.TermAs[Fun[Set[Complex], Nat]]("«one»")
		two := a.TermAs[Fun[Set[Complex], Nat]]("«two»")
		single := a.TermAs[Set[Complex]]("«P1»")
		double := a.TermAs[Set[Complex]]("«P2»")

		// 𝒪 is a Dedekind ring, and P a nonzero maximal invertible ideal of it.
		dedekind := a.Conjuncts(
			GroupPremises(host, prime, IntegersDedekindAtPrime.At(K, P)),
			"K is a number field",
			"K is a field",
			"𝒪 is a Dedekind subring of K",
			"𝒪 is a commutative ring",
			"P is maximal",
			"P is not zero",
			"P is invertible")
		subring := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(dedekind[2], ideal_factorization.DedekindSubringDef))
		fieldK, integerRing := dedekind[1], dedekind[3]
		maximal, invertibleP := dedekind[4], dedekind[6]

		// The exponent vectors one and two at P, zero elsewhere, and their products P₁ and P₂.
		supports := a.Have(
			"both vectors vanish off P",
			"fun_support(0, «one») ⊆ {P} ∧ fun_support(0, «two») ⊆ {P}",
			BySets())
		finiteSupports := a.Conjuncts(
			a.Have(
				"so their supports are finite",
				"finite(fun_support(0, «one»)) ∧ finite(fun_support(0, «two»))",
				By(supports, finite_set.FiniteSubset, finite_set.FiniteSing)),
			"the vector one at P has finite support",
			"the vector two at P has finite support")
		supported := a.Conjuncts(
			a.Have(
				"so they are supported on P, a maximal invertible ideal",
				"(∀m:set(complex). "+
					"    «one»(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ invertible_fractional(field_ring(K), «O», m)) ∧ "+
					"(∀m:set(complex). "+
					"    «two»(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ invertible_fractional(field_ring(K), «O», m))",
				By(maximal, invertibleP)),
			"the vector one at P is supported on maximal invertible ideals",
			"the vector two at P is supported on maximal invertible ideals")
		within := a.Have(
			"P₂ ⊆ P₁, the exponents of P₁ being at most those of P₂",
			"«P2» ⊆ «P1»",
			By(
				subring,
				finiteSupports[0],
				finiteSupports[1],
				supported[0],
				supported[1],
				a.Have(
					"one is at most two",
					"∀m:set(complex). «one»(m) ≤ «two»(m)",
					ByArith()),
				ideal_factorization.IdealContainmentByExponents.Read(fieldK).At(integers, two, one)))
		vectors := a.Have(
			"the two vectors differ at P",
			"«two» ≠ «one»",
			By(a.Have(
				"2 ≠ 1",
				"«two»(P) ≠ «one»(P)",
				ByArith())))
		distinct := a.Have(
			"P₂ ≠ P₁, by unique factorization",
			"«P2» ≠ «P1»",
			By(
				subring,
				finiteSupports[0],
				finiteSupports[1],
				supported[0],
				supported[1],
				vectors,
				ideal_factorization.IdealFactorizationUnique.Read(fieldK).At(integers, two, one)))
		x, outside := a.ObtainAs[Complex](
			"take x in P₁ outside P₂",
			"∃x:complex. x ∈ «P1» ∧ x ∉ «P2»",
			By(within, distinct, set_order.ProperSubsetWitness, set_basic.ProperSubsetDef))
		xParts := a.Conjuncts(
			outside,
			"x lies in P₁",
			"x does not lie in P₂")

		idealP := a.Have(
			"P is an ideal of 𝒪",
			"ring_ideal(«R», P)",
			By(maximal, ring_ideal.MaximalIdealIdeal.At(ring, P)))
		singleIdeal := a.Have(
			"so P₁ is an ideal",
			"ring_ideal(«R», «P1»)",
			By(
				integerRing,
				finiteSupports[0],
				idealP,
				ideal_factorization.IdealExponentProductIntegral.At(ring, one)))
		doubleIdeal := a.Have(
			"and so is P₂",
			"ring_ideal(«R», «P2»)",
			By(
				integerRing,
				finiteSupports[1],
				idealP,
				ideal_factorization.IdealExponentProductIntegral.At(ring, two)))
		xInteger := a.Have(
			"x is an algebraic integer",
			"x ∈ «O»",
			By(singleIdeal, xParts[0], ring_ideal.IdealSubset.At(ring, single), set_basic.SubsetDef))
		xNonzero := a.Have(
			"x ≠ 0, since 0 lies in P₂",
			"x ≠ K.zero",
			By(doubleIdeal, xParts[1], ring_ideal.IdealZero.At(ring, double)))
		xInField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(subring, xInteger, comm_ring.SubringSubset, field.FieldRingDef))
		powers := a.Have(
			"P₁ and P₂ are the first and second powers of P",
			"ideal_pow(«R», P, 1) = «P1» ∧ ideal_pow(«R», P, 2) = «P2»",
			By(
				integerRing,
				idealP,
				ideal_factorization.IdealPowExponentProduct.At(ring, P, a.TermAs[Nat]("1")),
				ideal_factorization.IdealPowExponentProduct.At(ring, P, a.TermAs[Nat]("2"))))
		integral := a.Have(
			"x is an integer of K",
			"x ∈ nf_integers(K).carrier",
			By(xInteger, number_field_places.NfIntegersDef, module_record.RestrictRingDef))
		bounds := a.Have(
			"x lies in P¹ and not in P², so its order at P is at least one and not two",
			"&1 ≤ nf_order(K, P, x) ∧ ¬(&2 ≤ nf_order(K, P, x))",
			By(
				host,
				prime,
				integral,
				xNonzero,
				xParts[0],
				xParts[1],
				powers,
				number_field_places.NfIntegersDef,
				PrimePowerByOrder.At(K, P, a.TermAs[Nat]("1"), x),
				PrimePowerByOrder.At(K, P, a.TermAs[Nat]("2"), x)))
		a.Take(x)
		a.Show(
			"x is a nonzero element of K of order one",
			ByArith(xInField, xNonzero, bounds))
	}),
})}
