// finite_places.go — the order at a prime: the exponent of the principal
// fractional ideal, additive on products and bounded below by the smaller
// order on sums.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/registry"
)

// PrincipalOrderVector — the orders of a nonzero host element at the primes are
// the exponents of its principal fractional ideal.
var PrincipalOrderVector = principalOrderVectorThm{family.Add(registry.ProofEntry{
	Name: "PrincipalOrderVector",
	Key:  "prop_e1487ba1eb89195b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ K.zero",
		},
		Conclusion: "∃v:(set(complex) → int). " +
			"    v ∈ maximal_exponent_vectors(nf_integers(K)) ∧ " +
			"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, v) = " +
			"    image(K.mul(x), nf_integers(K).carrier) ∧ " +
			"    (∀P:set(complex). nf_order(K, P, x) = v(P))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			x *Expr[Complex],
			given Fact,
		) {
			dedekind := a.Unfolded(
				a.Have(
					"the integers of K form a Dedekind subring of K",
					"field_on(K) ∧ "+
						"dedekind_subring(K, nf_integers(K).carrier) ∧ "+
						"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
					By(given, IntegersDedekind.At(K))),
				ideal_factorization.DedekindSubringDef)
			integers := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			principal := a.TermAs[Set[Complex]]("image(K.mul(x), nf_integers(K).carrier)")
			bounded := a.Have(
				"the principal fractional ideal of x is bounded",
				"bounded_fractional(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    image(K.mul(x), nf_integers(K).carrier))",
				By(given, dedekind, ideal_factorization.PrincipalFractionalBounded.At(K, integers, x)),
			)
			canonicalPrincipalExponents := a.Have(
				"so its exponents form a maximal exponent vector with that product",
				"fractional_exponents(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    image(K.mul(x), nf_integers(K).carrier)) ∈ "+
					"maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    fractional_exponents(field_ring(K), "+
					"        nf_integers(K).carrier, "+
					"        image(K.mul(x), nf_integers(K).carrier))) = "+
					"image(K.mul(x), nf_integers(K).carrier)",
				By(
					given,
					dedekind,
					bounded,
					ideal_factorization.FractionalExponentsUnique.At(K, integers, principal)),
			)
			orders := a.Have(
				"the order at P is by definition the P-exponent of the principal fractional ideal",
				"∀P:set(complex). "+
					"    nf_order(K, P, x) = "+
					"    fractional_exponents(field_ring(K), "+
					"        nf_integers(K).carrier, "+
					"        image(K.mul(x), nf_integers(K).carrier), "+
					"        P)",
				Derive(func(c *Argument) {
					P := c.FixAs[Set[Complex]]("P")
					c.Show(
						"unfold the order",
						By(NfOrderDef.At(K, P, x)))
				}))
			a.Show(
				"the exponents of the principal fractional ideal are the vector",
				Witness(a.TermAs[Fun[Set[Complex], Int]](
					"fractional_exponents(field_ring(K), "+
						"    nf_integers(K).carrier, "+
						"    image(K.mul(x), nf_integers(K).carrier))")),
				By(canonicalPrincipalExponents, orders))

		}),
})}

// OrderSumLowerBound — the order of a nonzero sum is at least the smaller order
// of the summands.
var OrderSumLowerBound = orderSumLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "OrderSumLowerBound",
	Key:  "prop_e98507aee2571a3a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
			"x ≠ K.zero",
			"y ≠ K.zero",
			"x + y ≠ K.zero",
		},
		Conclusion: "COND(nf_order(K, P, x) ≤ nf_order(K, P, y), nf_order(K, P, x), nf_order(K, P, y)) ≤ " +
			"nf_order(K, P, x + y)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x, y *Expr[Complex],
			given Fact,
		) {
			dedekind := a.Unfolded(
				a.Have(
					"the integers of K form a Dedekind subring of K",
					"field_on(K) ∧ "+
						"dedekind_subring(K, nf_integers(K).carrier) ∧ "+
						"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
					By(given, IntegersDedekind.At(K))),
				ideal_factorization.DedekindSubringDef)
			nativeAddition := a.Have(
				"The host field ring is closed under native addition",
				"field_on(K) ∧ field_ring(K).add = complex_add ∧ field_ring(K).carrier = K.carrier",
				By(given, NfHostDef.At(K), HostRationalExtension.At(K), FieldRingProjections.At(K)),
			)
			sumInField := a.Have(
				"The sum belongs to the host field",
				"x + y ∈ K.carrier",
				By(
					Normalized,
					given,
					nativeAddition,
					At(field.RingOn.Inst[Complex](), K),
					At(comm_ring.AddIn.Inst[Complex](), a.Term("field_ring(K)"), x, y)),
			)
			v, exponentsX := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed exponent vector of the principal ideal of x",
				"∃v:(set(complex) → int). "+
					"    v ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, v) = "+
					"    image(K.mul(x), nf_integers(K).carrier) ∧ "+
					"    (∀Q:set(complex). nf_order(K, Q, x) = v(Q))",
				By(given, PrincipalOrderVector.At(K, x)),
				Named("v"),
			)
			w, exponentsY := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed exponent vector of the principal ideal of y",
				"∃w:(set(complex) → int). "+
					"    w ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, w) = "+
					"    image(K.mul(y), nf_integers(K).carrier) ∧ "+
					"    (∀Q:set(complex). nf_order(K, Q, y) = w(Q))",
				By(given, PrincipalOrderVector.At(K, y)),
				Named("w"),
			)
			u, exponentsSum := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed exponent vector of the principal ideal of the nonzero sum",
				"∃u:(set(complex) → int). "+
					"    u ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, u) = "+
					"    image(K.mul(x + y), nf_integers(K).carrier) ∧ "+
					"    (∀Q:set(complex). nf_order(K, Q, x + y) = u(Q))",
				By(given, sumInField, PrincipalOrderVector.At(K, a.TermAs[Complex]("x + y"))),
				Named("u"),
			)
			restricted := a.Have(
				"the three vectors are maximal exponent vectors of the integers as the restricted ring",
				"v ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
					"w ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
					"u ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier))",
				By(Normalized, given, exponentsX, exponentsY, exponentsSum, IntegersSubring.At(K)),
			)
			minimumAdmissible := a.Have(
				"The pointwise minimum of the first two vectors is a maximal exponent vector",
				"(λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))) ∈ "+
					"maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier))",
				By(
					nativeAddition,
					restricted,
					ideal_factorization.ExponentVectorMin.At(
						K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), v, w)),
			)
			minimumSubmodule := a.Have(
				"Its signed product is a fractional submodule",
				"submodule(nf_integers(K), "+
					"    regular_module(field_ring(K)), "+
					"    fractional_exponent_product(field_ring(K), "+
					"        nf_integers(K).carrier, "+
					"        λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))))",
				By(
					given,
					minimumAdmissible,
					restricted,
					dedekind,
					ideal_factorization.FractionalExponentProductSubmodule.At(K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Fun[Set[Complex], Int]]("λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))"))),
			)
			minimumBelowV := a.Have(
				"The minimum lies below the exponents of x",
				"∀I:set(complex). COND(v(I) ≤ w(I), v(I), w(I)) ≤ v(I)",
				ByArith(),
			)
			principalXContained := a.Have(
				"Exponent containment puts the principal ideal of x in the minimum product",
				"image(K.mul(x), nf_integers(K).carrier) ⊆ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					given,
					exponentsX,
					minimumAdmissible,
					minimumBelowV,
					restricted,
					dedekind,
					ideal_factorization.FractionalExponentProductContainment.At(K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						v,
						a.TermAs[Fun[Set[Complex], Int]]("λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))")),
				),
			)
			xInMinimumProduct := a.Have(
				"The generator x belongs to the minimum product",
				"x ∈ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					given,
					minimumSubmodule,
					principalXContained,
					PrincipalIdealMembership.At(K,
						a.TermAs[Set[Complex]](
							"fractional_exponent_product(field_ring(K), "+
								"    nf_integers(K).carrier, "+
								"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))"),
						x),
				),
			)
			minimumBelowW := a.Have(
				"The minimum lies below the exponents of y",
				"∀I:set(complex). COND(v(I) ≤ w(I), v(I), w(I)) ≤ w(I)",
				ByArith(),
			)
			principalYContained := a.Have(
				"Exponent containment puts the principal ideal of y in the minimum product",
				"image(K.mul(y), nf_integers(K).carrier) ⊆ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					given,
					exponentsY,
					minimumAdmissible,
					minimumBelowW,
					restricted,
					dedekind,
					ideal_factorization.FractionalExponentProductContainment.At(K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						w,
						a.TermAs[Fun[Set[Complex], Int]]("λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))")),
				),
			)
			yInMinimumProduct := a.Have(
				"The generator y belongs to the minimum product",
				"y ∈ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					given,
					minimumSubmodule,
					principalYContained,
					PrincipalIdealMembership.At(K,
						a.TermAs[Set[Complex]](
							"fractional_exponent_product(field_ring(K), "+
								"    nf_integers(K).carrier, "+
								"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))"),
						y),
				),
			)
			regularModuleAddition := a.Have(
				"The regular module uses the associated ring addition",
				"regular_module(field_ring(K)).add = field_ring(K).add",
				Simp(Fwd(module_record.RegularModuleDef), Fwd(module_record.ModAddDef)),
				Basic(),
			)
			sumInMinimumProduct := a.Have(
				"The submodule contains the sum of the two generators",
				"x + y ∈ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					xInMinimumProduct,
					yInMinimumProduct,
					nativeAddition,
					minimumSubmodule,
					regularModuleAddition,
					At(
						submodule.SubmoduleAdd.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("nf_integers(K)"),
						a.Term("regular_module(field_ring(K))"),
						a.TermAs[Set[Complex]](
							"fractional_exponent_product(field_ring(K), "+
								"    nf_integers(K).carrier, "+
								"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))"),
						x,
						y),
				),
			)
			principalSumContained := a.Have(
				"The minimum product therefore contains the whole principal ideal of the sum",
				"image(K.mul(x + y), nf_integers(K).carrier) ⊆ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(
					given,
					minimumSubmodule,
					sumInField,
					sumInMinimumProduct,
					PrincipalIdealMembership.At(K,
						a.TermAs[Set[Complex]](
							"fractional_exponent_product(field_ring(K), "+
								"    nf_integers(K).carrier, "+
								"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))"),
						a.TermAs[Complex]("x + y")),
				),
			)
			sumProductContained := a.Have(
				"the product at u lies in the product at min(v, w)",
				"fractional_exponent_product(field_ring(K), nf_integers(K).carrier, u) ⊆ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I)))",
				By(exponentsSum, principalSumContained),
			)
			sumExponentsBoundedBelow := a.Have(
				"Reversing containment gives the pointwise lower bound on the exponents of the sum",
				"∀I:set(complex). COND(v(I) ≤ w(I), v(I), w(I)) ≤ u(I)",
				By(
					given,
					exponentsSum,
					minimumAdmissible,
					sumProductContained,
					restricted,
					dedekind,
					ideal_factorization.FractionalExponentProductContainment.At(K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						u,
						a.TermAs[Fun[Set[Complex], Int]]("λI:set(complex). COND(v(I) ≤ w(I), v(I), w(I))")),
				),
			)
			orderX := a.Have(
				"the order of x at P is v(P)",
				"nf_order(K, P, x) = v(P)",
				By(exponentsX),
			)
			orderY := a.Have(
				"the order of y at P is w(P)",
				"nf_order(K, P, y) = w(P)",
				By(exponentsY),
			)
			orderSum := a.Have(
				"the order of x + y at P is u(P)",
				"nf_order(K, P, x + y) = u(P)",
				By(exponentsSum),
			)
			a.Show(
				"so the order of x + y is at least the smaller of the two",
				By(Normalized, sumExponentsBoundedBelow.At(P), orderX, orderY, orderSum))

		}),
})}

// OrderProduct — the order of a product of nonzero elements is the sum of their
// orders.
var OrderProduct = orderProductThm{family.Add(registry.ProofEntry{
	Name: "OrderProduct",
	Key:  "prop_8303120ce25be9b9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
			"x ≠ K.zero",
			"y ≠ K.zero",
		},
		Conclusion: "nf_order(K, P, x * y) = nf_order(K, P, x) + nf_order(K, P, y)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x, y *Expr[Complex],
			given Fact,
		) {
			dedekind := a.Unfolded(
				a.Have(
					"the integers of K form a Dedekind subring of K",
					"field_on(K) ∧ "+
						"dedekind_subring(K, nf_integers(K).carrier) ∧ "+
						"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
					By(given, IntegersDedekind.At(K))),
				ideal_factorization.DedekindSubringDef)
			fieldAndIntegerSubring := a.Have(
				"The integers form a subring of the host field",
				"field_on(K) ∧ subring(field_ring(K), nf_integers(K).carrier)",
				By(given, IntegersSubring.At(K)),
			)
			nativeProduct := a.Have(
				"The host multiplication agrees with the complex product",
				"K.mul = complex_mul",
				By(given, HostComplexOperations.At(K)),
			)
			fieldRingStructure := a.Have(
				"The field ring is commutative",
				"comm_ring_on(field_ring(K))",
				By(fieldAndIntegerSubring, At(field.RingOn.Inst[Complex](), K)),
			)
			fieldRingProduct := a.Have(
				"The associated ring retains the field multiplication and carrier",
				"field_ring(K).mul = K.mul ∧ field_ring(K).carrier = K.carrier",
				By(
					fieldAndIntegerSubring,
					field.FieldRingDef,
					module_record.RingMulDef,
					module_record.RingCarrierDef,
				),
			)
			productInFieldNonzero := a.Have(
				"The product of two nonzero field elements is a nonzero field element",
				"x * y ∈ K.carrier ∧ x * y ≠ K.zero",
				By(
					Normalized,
					given,
					fieldAndIntegerSubring,
					nativeProduct,
					fieldRingStructure,
					fieldRingProduct,
					At(comm_ring.MulIn.Inst[Complex](), a.Term("field_ring(K)"), x, y),
					At(field.MulEqZeroOn.Inst[Complex](), K, x, y)),
			)
			v, exponentsX := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed factorization of the principal ideal of x",
				"∃v:(set(complex) → int). "+
					"    v ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, v) = "+
					"    image(K.mul(x), nf_integers(K).carrier) ∧ "+
					"    (∀J:set(complex). nf_order(K, J, x) = v(J))",
				By(given, PrincipalOrderVector.At(K, x)),
				Named("v"),
			)
			w, exponentsY := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed factorization of the principal ideal of y",
				"∃w:(set(complex) → int). "+
					"    w ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, w) = "+
					"    image(K.mul(y), nf_integers(K).carrier) ∧ "+
					"    (∀J:set(complex). nf_order(K, J, y) = w(J))",
				By(given, PrincipalOrderVector.At(K, y)),
				Named("w"),
			)
			u, exponentsProduct := a.ObtainAs[Fun[Set[Complex], Int]](
				"Choose the signed factorization of the principal ideal of the product",
				"∃u:(set(complex) → int). "+
					"    u ∈ maximal_exponent_vectors(nf_integers(K)) ∧ "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, u) = "+
					"    image(K.mul(x * y), nf_integers(K).carrier) ∧ "+
					"    (∀J:set(complex). nf_order(K, J, x * y) = u(J))",
				By(given, productInFieldNonzero, PrincipalOrderVector.At(K, a.TermAs[Complex]("x * y"))),
				Named("u"),
			)
			restricted := a.Have(
				"the three vectors are maximal exponent vectors of the integers as the restricted ring",
				"v ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
					"w ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
					"u ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier))",
				By(Normalized, given, exponentsX, exponentsY, exponentsProduct, IntegersSubring.At(K)),
			)
			addedExponents := a.Have(
				"The sum of the exponent vectors represents the product of the principal ideals",
				"(λJ:set(complex). v(J) + w(J)) ∈ "+
					"maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
					"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λJ:set(complex). v(J) + w(J)) = "+
					"fractional_mul(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, v), "+
					"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, w))",
				By(
					given,
					restricted,
					dedekind,
					ideal_factorization.FractionalExponentProductMul.At(
						K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), v, w)),
			)
			principalProduct := a.Have(
				"The product of the principal ideals is generated by the product of the elements",
				"fractional_mul(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    image(K.mul(x), nf_integers(K).carrier), "+
					"    image(K.mul(y), nf_integers(K).carrier)) = "+
					"image(K.mul(x * y), nf_integers(K).carrier)",
				By(
					given,
					fieldAndIntegerSubring,
					nativeProduct,
					At(
						fractional_ideal.PrincipalProduct.Inst[Complex](),
						K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						x,
						y),
				),
			)
			samePrincipalProduct := a.Have(
				"The two signed products represent the same principal ideal",
				"fractional_exponent_product(field_ring(K), "+
					"    nf_integers(K).carrier, "+
					"    λJ:set(complex). v(J) + w(J)) = "+
					"fractional_exponent_product(field_ring(K), nf_integers(K).carrier, u)",
				By(addedExponents, exponentsProduct, exponentsX, exponentsY, principalProduct),
			)
			productVector := a.Have(
				"Uniqueness identifies the product vector with the sum of the original vectors",
				"u = λJ:set(complex). v(J) + w(J)",
				By(
					given,
					restricted,
					addedExponents,
					samePrincipalProduct,
					dedekind,
					ideal_factorization.FractionalExponentProductInjective.At(K,
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						u,
						a.TermAs[Fun[Set[Complex], Int]]("λJ:set(complex). v(J) + w(J)")),
				),
			)
			orderX := a.Have(
				"the order of x at P is v(P)",
				"nf_order(K, P, x) = v(P)",
				By(exponentsX),
			)
			orderY := a.Have(
				"the order of y at P is w(P)",
				"nf_order(K, P, y) = w(P)",
				By(exponentsY),
			)
			orderOfProduct := a.Have(
				"the order of x · y at P is u(P)",
				"nf_order(K, P, x * y) = u(P)",
				By(exponentsProduct),
			)
			a.Show(
				"so the order of x · y is the sum of the orders",
				By(Normalized, productVector, orderX, orderY, orderOfProduct))

		}),
})}

// OrderNegation — negation keeps a nonzero element nonzero and keeps its order.
var OrderNegation = orderNegationThm{family.Add(registry.ProofEntry{
	Name: "OrderNegation",
	Key:  "prop_f188dc0ea50e115e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ K.zero",
		},
		Conclusion: "-x ∈ K.carrier ∧ -x ≠ K.zero ∧ nf_order(K, P, -x) = nf_order(K, P, x)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], x *Expr[Complex], given Fact) {
			fieldStructure := a.Have(
				"The host carries a field structure",
				"field_on(K)",
				By(given, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			fieldRingStructure := a.Have(
				"The associated field ring is commutative",
				"comm_ring_on(field_ring(K))",
				By(fieldStructure, At(field.RingOn.Inst[Complex](), K)),
			)
			nativeRingOperations := a.Have(
				"Use the native complex operations of the field ring",
				"field_ring(K).add = complex_add ∧ "+
					"field_ring(K).mul = complex_mul ∧ "+
					"field_ring(K).neg = complex_neg ∧ "+
					"field_ring(K).one = K.one ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).carrier = K.carrier",
				By(given, HostRingOperations.At(K)),
			)
			oneNonzero := a.Have(
				"One is a nonzero member of the host field",
				"K.one ∈ K.carrier ∧ K.one ≠ K.zero",
				By(
					fieldStructure,
					fieldRingStructure,
					nativeRingOperations,
					At(comm_ring.OneIn.Inst[Complex](), a.Term("field_ring(K)")),
					At(field.OneNotZeroOn.Inst[Complex](), K),
				),
			)
			multiplicativeMonoid := a.Have(
				"The nonzero member one is the multiplicative identity",
				"comm_monoid_on(field_ring(K).carrier, field_ring(K).mul, field_ring(K).one)",
				By(fieldRingStructure, At(comm_ring.MulMonoidOn.Inst[Complex](), a.Term("field_ring(K)"))),
			)
			oneSquare := a.Have(
				"One is its own square",
				"K.one * K.one = K.one",
				By(
					Normalized,
					multiplicativeMonoid,
					oneNonzero,
					nativeRingOperations,
					At(
						comm_monoid.LeftIdentityOn.Inst[Complex](),
						a.TermAs[Set[Complex]]("field_ring(K).carrier"),
						a.TermAs[Op[Complex]]("field_ring(K).mul"),
						a.TermAs[Complex]("field_ring(K).one"),
						a.TermAs[Complex]("K.one"))),
			)
			orderOneDoubles := a.Have(
				"Multiplicativity makes the order of one twice itself",
				"nf_order(K, P, K.one) = nf_order(K, P, K.one) + nf_order(K, P, K.one)",
				By(
					given,
					oneNonzero,
					oneSquare,
					OrderProduct.At(K, P, a.TermAs[Complex]("K.one"), a.TermAs[Complex]("K.one")),
				),
			)
			orderOneZero := a.Have(
				"An integer equal to twice itself is zero",
				"nf_order(K, P, K.one) = 0",
				ByArith(orderOneDoubles),
			)
			minusOneInField := a.Have(
				"The negative of one belongs to the field",
				"-K.one ∈ K.carrier",
				By(
					Normalized,
					fieldRingStructure,
					oneNonzero,
					nativeRingOperations,
					At(comm_ring.NegIn.Inst[Complex](), a.Term("field_ring(K)"), a.TermAs[Complex]("K.one"))),
			)
			minusOneSquare := a.Have(
				"The square of negative one is one",
				"-K.one * -K.one = K.one",
				By(
					Normalized,
					fieldRingStructure,
					oneNonzero,
					nativeRingOperations,
					oneSquare,
					At(
						comm_ring.MulNegNegOn.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Complex]("K.one"),
						a.TermAs[Complex]("K.one"))),
			)
			minusOneNonzero := a.Have(
				"The square of negative one is nonzero",
				"-K.one ≠ K.zero",
				By(
					Normalized,
					minusOneInField,
					fieldStructure,
					minusOneSquare,
					oneNonzero,
					nativeRingOperations,
					At(field.MulEqZeroOn.Inst[Complex](), K, a.TermAs[Complex]("-K.one"), a.TermAs[Complex]("-K.one"))),
			)
			orderMinusOneDoubles := a.Have(
				"Twice the order of negative one is the order of its square",
				"nf_order(K, P, K.one) = nf_order(K, P, -K.one) + nf_order(K, P, -K.one)",
				By(
					given,
					minusOneInField,
					minusOneNonzero,
					minusOneSquare,
					OrderProduct.At(K, P, a.TermAs[Complex]("-K.one"), a.TermAs[Complex]("-K.one")),
				),
			)
			orderMinusOneZero := a.Have(
				"The square identity makes the order of negative one zero",
				"nf_order(K, P, -K.one) = 0",
				ByArith(orderOneZero, orderMinusOneDoubles),
			)
			minusOneTimesX := a.Have(
				"Multiplying by negative one negates the element",
				"-K.one * x = -x",
				By(
					Normalized,
					given,
					fieldRingStructure,
					nativeRingOperations,
					At(comm_ring.NegOneMulOn.Inst[Complex](), a.Term("field_ring(K)"), x)),
			)
			negativeElement := a.Have(
				"The negative is a nonzero field element",
				"-x ∈ K.carrier ∧ -x ≠ K.zero",
				By(
					Normalized,
					given,
					nativeRingOperations,
					fieldRingStructure,
					fieldStructure,
					minusOneInField,
					minusOneNonzero,
					minusOneTimesX,
					At(comm_ring.NegIn.Inst[Complex](), a.Term("field_ring(K)"), x),
					At(field.MulEqZeroOn.Inst[Complex](), K, a.TermAs[Complex]("-K.one"), x)),
			)
			orderNegative := a.Have(
				"Multiplicativity computes the order of the negative",
				"nf_order(K, P, -x) = nf_order(K, P, -K.one) + nf_order(K, P, x)",
				By(
					given,
					minusOneInField,
					minusOneNonzero,
					minusOneTimesX,
					OrderProduct.At(K, P, a.TermAs[Complex]("-K.one"), x),
				),
			)
			a.Show(
				"so −x has the order of x",
				ByArith(negativeElement, orderMinusOneZero, orderNegative))

		}),
})}

// OrderUnequalSum — two nonzero elements of unequal order have a nonzero sum
// whose order is the smaller one.
var OrderUnequalSum = orderUnequalSumThm{family.Add(registry.ProofEntry{
	Name: "OrderUnequalSum",
	Key:  "prop_b5274164c8d54aae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
			"x ≠ K.zero",
			"y ≠ K.zero",
			"nf_order(K, P, x) ≠ nf_order(K, P, y)",
		},
		Conclusion: "x + y ≠ K.zero ∧ " +
			"nf_order(K, P, x + y) = " +
			"COND(nf_order(K, P, x) ≤ nf_order(K, P, y), nf_order(K, P, x), nf_order(K, P, y))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x, y *Expr[Complex],
			given Fact,
		) {
			fieldStructure := a.Have(
				"The host operations form a field",
				"field_on(K)",
				By(given, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			fieldRingStructure := a.Have(
				"The associated field ring is commutative",
				"comm_ring_on(field_ring(K))",
				By(fieldStructure, At(field.RingOn.Inst[Complex](), K)),
			)
			nativeRingOperations := a.Have(
				"The associated ring uses native complex arithmetic",
				"field_ring(K).add = complex_add ∧ "+
					"field_ring(K).mul = complex_mul ∧ "+
					"field_ring(K).neg = complex_neg ∧ "+
					"field_ring(K).one = K.one ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).carrier = K.carrier",
				By(given, HostRingOperations.At(K)),
			)
			additiveMonoid := a.Have(
				"The field carrier is an additive monoid",
				"comm_monoid_on(field_ring(K).carrier, field_ring(K).add, field_ring(K).zero)",
				By(fieldRingStructure, At(comm_ring.AddMonoidOn.Inst[Complex](), a.Term("field_ring(K)"))),
			)
			additiveAbelianGroup := a.Have(
				"The field addition makes the carrier an abelian group",
				"abelian_group_on(additive_group(field_ring(K)))",
				By(fieldRingStructure, At(comm_ring.AddGroupOn.Inst[Complex](), a.Term("field_ring(K)"))),
			)
			additiveGroup := a.Have(
				"Use the group cancellation law on the additive carrier",
				"group_on(additive_group(field_ring(K)))",
				By(
					additiveAbelianGroup,
					At(abelian_group.GroupOn.Inst[Complex](), a.Term("additive_group(field_ring(K))")),
				),
			)
			additiveGroupOperations := a.Have(
				"The additive group operation and inverse are addition and negation",
				"additive_group(field_ring(K)).mul = field_ring(K).add ∧ "+
					"additive_group(field_ring(K)).one = field_ring(K).zero ∧ "+
					"additive_group(field_ring(K)).inv = field_ring(K).neg ∧ "+
					"additive_group(field_ring(K)).carrier = field_ring(K).carrier",
				Simp(
					Fwd(module_record.AdditiveGroupDef),
					Fwd(group.GroupMulDef),
					Fwd(group.GroupOneDef),
					Fwd(group.GroupInvDef),
					Fwd(group.GroupCarrierDef)),
				Basic(),
			)
			negativeX := a.Have(
				"Negation preserves the nonzero membership and order of x",
				"-x ∈ K.carrier ∧ -x ≠ K.zero ∧ nf_order(K, P, -x) = nf_order(K, P, x)",
				By(given, OrderNegation.At(K, P, x)),
			)
			negativeY := a.Have(
				"Negation preserves the nonzero membership and order of y",
				"-y ∈ K.carrier ∧ -y ≠ K.zero ∧ nf_order(K, P, -y) = nf_order(K, P, y)",
				By(given, OrderNegation.At(K, P, y)),
			)
			sumInField := a.Have(
				"The sum belongs to the field carrier",
				"x + y ∈ K.carrier",
				By(
					Normalized,
					given,
					fieldRingStructure,
					nativeRingOperations,
					At(comm_ring.AddIn.Inst[Complex](), a.Term("field_ring(K)"), x, y)),
			)
			additionCommutes := a.Have(
				"Interchanging the summands leaves the sum unchanged",
				"x + y = y + x",
				By(
					Normalized,
					given,
					additiveMonoid,
					nativeRingOperations,
					At(
						comm_monoid.CommOn.Inst[Complex](),
						a.TermAs[Set[Complex]]("field_ring(K).carrier"),
						a.TermAs[Op[Complex]]("field_ring(K).add"),
						a.TermAs[Complex]("field_ring(K).zero"),
						x,
						y)),
			)
			recoverX := a.Have(
				"Subtracting y from the sum recovers x",
				"x + y + -y = x",
				By(
					Normalized,
					given,
					additiveGroup,
					additiveGroupOperations,
					nativeRingOperations,
					At(group.MulInvCancelRightOn.Inst[Complex](), a.Term("additive_group(field_ring(K))"), y, x)),
			)
			recoverY := a.Have(
				"Subtracting x from the sum recovers y",
				"x + y + -x = y",
				By(
					Normalized,
					given,
					additiveGroup,
					additiveGroupOperations,
					nativeRingOperations,
					additionCommutes,
					At(group.MulInvCancelRightOn.Inst[Complex](), a.Term("additive_group(field_ring(K))"), x, y)),
			)
			zeroLeavesNegativeY := a.Have(
				"Adding zero to the negative of y leaves it unchanged",
				"K.zero + -y = -y",
				By(
					Normalized,
					additiveMonoid,
					nativeRingOperations,
					negativeY,
					At(
						comm_monoid.LeftIdentityOn.Inst[Complex](),
						a.TermAs[Set[Complex]]("field_ring(K).carrier"),
						a.TermAs[Op[Complex]]("field_ring(K).add"),
						a.TermAs[Complex]("field_ring(K).zero"),
						a.TermAs[Complex]("-y"))),
			)
			sumNonzero := a.Have(
				"Cancellation to zero would give equal orders",
				"x + y ≠ K.zero",
				By(Normalized, given, negativeY, recoverX, zeroLeavesNegativeY),
			)
			lowerBoundOnSum := a.Have(
				"The lesser of the original orders bounds the sum's order below",
				"COND(nf_order(K, P, x) ≤ nf_order(K, P, y), nf_order(K, P, x), nf_order(K, P, y)) ≤ "+
					"nf_order(K, P, x + y)",
				By(given, sumNonzero, OrderSumLowerBound.At(K, P, x, y)),
			)
			lowerBoundOnX := a.Have(
				"Apply the sum inequality to recover x from the sum and negative y",
				"COND(nf_order(K, P, x + y) ≤ nf_order(K, P, -y), nf_order(K, P, x + y), nf_order(K, P, -y)) ≤ "+
					"nf_order(K, P, x)",
				By(
					given,
					sumNonzero,
					sumInField,
					negativeY,
					recoverX,
					OrderSumLowerBound.At(K, P, a.TermAs[Complex]("x + y"), a.TermAs[Complex]("-y")),
				),
			)
			compareToX := a.Have(
				"The bound for recovery of x uses the original order of y",
				"COND(nf_order(K, P, x + y) ≤ nf_order(K, P, y), nf_order(K, P, x + y), nf_order(K, P, y)) ≤ "+
					"nf_order(K, P, x)",
				By(Normalized, negativeY, lowerBoundOnX),
			)
			lowerBoundOnY := a.Have(
				"Apply the sum inequality to recover y from the sum and negative x",
				"COND(nf_order(K, P, x + y) ≤ nf_order(K, P, -x), nf_order(K, P, x + y), nf_order(K, P, -x)) ≤ "+
					"nf_order(K, P, y)",
				By(
					given,
					sumNonzero,
					sumInField,
					negativeX,
					recoverY,
					OrderSumLowerBound.At(K, P, a.TermAs[Complex]("x + y"), a.TermAs[Complex]("-x")),
				),
			)
			compareToY := a.Have(
				"The bound for recovery of y uses the original order of x",
				"COND(nf_order(K, P, x + y) ≤ nf_order(K, P, x), nf_order(K, P, x + y), nf_order(K, P, x)) ≤ "+
					"nf_order(K, P, y)",
				By(Normalized, negativeX, lowerBoundOnY),
			)
			a.Show(
				"so the sum is nonzero with the smaller order",
				ByArith(given, sumNonzero, lowerBoundOnSum, compareToY, compareToX))

		}),
})}

// FinitePlaceValuation — the order at a prime is a discrete valuation order of
// the host.
var FinitePlaceValuation = finitePlaceValuationThm{family.Add(registry.ProofEntry{
	Name: "FinitePlaceValuation",
	Key:  "prop_2511f3f58302b2d0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "valuation_order(field_ring(K), nf_order(K, P))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			host Fact,
		) {
			identity := a.Have(
				"the field ring of the host computes as ℂ does",
				"field_ring(K).add = complex_add ∧ "+
					"field_ring(K).mul = complex_mul ∧ "+
					"field_ring(K).neg = complex_neg ∧ "+
					"field_ring(K).one = K.one ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).carrier = K.carrier",

				Cite(HostRingOperations))
			a.Show(
				"The prime exponent order satisfies the valuation laws",
				Simp(Fwd(valuation_order.ValuationOrderDef)),
				SplitConj(
					Case(
						"Products add orders and nonzero sums satisfy the lower bound",
						SplitConj(
							Case(
								"Multiplication adds the two orders",
								Derive(func(a *Argument) {
									x := a.FixAs[Complex]("x")
									y := a.FixAs[Complex]("y")
									membership := a.Assume()
									a.Show(
										"the order of a product is the sum of the orders",
										By(host, membership, identity, OrderProduct.At(K, P, x, y)))
								}),
							),
							Case(
								"A nonzero sum has at least the lesser order",
								Derive(func(a *Argument) {
									x := a.FixAs[Complex]("x")
									y := a.FixAs[Complex]("y")
									membership := a.Assume()
									a.Show(
										"the order of a sum is at least the smaller order",
										By(host, membership, identity, OrderSumLowerBound.At(K, P, x, y)))
								}),
							),
						),
					),
					Case(
						"Unequal orders determine a nonzero sum and its exact order",
						SplitConj(
							Case(
								"Unequal orders prevent cancellation",
								Derive(func(a *Argument) {
									x := a.FixAs[Complex]("x")
									y := a.FixAs[Complex]("y")
									membership := a.Assume()
									a.Show(
										"The sum stays nonzero when the two orders differ",
										By(Normalized, host, membership, identity, OrderUnequalSum.At(K, P, x, y)))
								}),
							),
							Case(
								"The order of the sum equals the minimum",
								Derive(func(a *Argument) {
									x := a.FixAs[Complex]("x")
									y := a.FixAs[Complex]("y")
									membership := a.Assume()
									a.Show(
										"The lesser order gives the exact order of the sum",
										By(host, membership, identity, OrderUnequalSum.At(K, P, x, y)))
								}),
							),
						),
					),
				))

		}),
})}

// FinitePlaceData — a nonzero prime lies above a rational prime p, has positive
// ramification index and residue degree, norm p^f, and a discrete order.
var FinitePlaceData = finitePlaceDataThm{family.Add(registry.ProofEntry{
	Name: "FinitePlaceData",
	Key:  "prop_845804d0b3c3a353",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "nat_prime(nf_below(K, P)) ∧ " +
			"P ∈ nf_above(K, nf_below(K, P)) ∧ " +
			"0 < nf_e(K, P) ∧ " +
			"0 < nf_f(K, P) ∧ " +
			"number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P) ∧ " +
			"valuation_order(field_ring(K), nf_order(K, P))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], given Fact) {
			a.Show(
				"the residue degree, the ramification index and the order at P",
				By(given, ResidueDegree.At(K, P), PositiveRamification.At(K, P), FinitePlaceValuation.At(K, P)))

		}),
})}
