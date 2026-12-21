// preliminaries.go — what the idèle laws use from neighbouring subjects, each
// a candidate for its home family: the completion at a finite prime (its
// model, its units of order zero, its separation, its adic balls), primes,
// lifts and local norms in a tower of number fields, the field norm of a
// unit, products and conjugation in ℂ, integer powers of a positive real, and
// the product formula in multiplicative form.

package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// adicCompletionModel — the completion of a number field at a finite prime is a
// valued field, the completion map is a ring embedding sending one to one, and the
// nonzero elements of the completion form an abelian group: read off the chosen
// adic model, the group from the field.
var adicCompletionModel = adicCompletionModelThm{family.Add(registry.ProofEntry{
	Name: "adicCompletionModel",
	Key:  "prop_49d21063e85f6d90",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
		Conclusion: "field_on(adic_field(K, P)) ∧ " +
			"valuation_order(field_ring(adic_field(K, P)), adic_order(K, P)) ∧ " +
			"ring_homomorphism(field_ring(K), field_ring(adic_field(K, P)), adic_map(K, P)) ∧ " +
			"adic_map(K, P, &1) = adic_field(K, P).one ∧ " +
			"abelian_group_on(field_units(adic_field(K, P))) ∧ " +
			"group_on(field_units(adic_field(K, P)))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		D := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		model := a.Have(
			"the completion is a valued field with a ring embedding of K",
			"field_on(adic_field(K, P)) ∧ "+
				"valuation_order(field_ring(adic_field(K, P)), adic_order(K, P)) ∧ "+
				"ring_homomorphism(field_ring(K), field_ring(adic_field(K, P)), adic_map(K, P))",
			By(
				host,
				prime,
				local_fields.AdicCompletion.At(K, P),
				local_fields.AdicModelDef.At(
					K, P, D, a.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
					a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"))))
		one := a.Have(
			"the completion map sends one to one",
			"adic_map(K, P, &1) = adic_field(K, P).one",
			By(
				Normalized,
				host,
				model,
				number_field_places.HostOperations.At(K),
				field.FieldRingDef,
				ring_homomorphism.MapOne.At(
					a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"),
					a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(K, P))"),
					a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"))))
		units := a.Have(
			"the nonzero elements of the completion form an abelian group",
			"abelian_group_on(field_units(adic_field(K, P)))",
			By(model, field.FieldUnitsAbelianGroupOn.At(D)))
		a.Show(
			"an abelian group is a group",
			By(
				model,
				one,
				units,
				abelian_group.GroupOn.At(a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))"))))
	}),
})}

// adicUnitsSubgroup — the order-zero units of the completion at a finite prime
// form a subgroup of its nonzero elements: one has order zero, and the order of
// a product is the sum and that of an inverse the negative of the orders. Both
// are commutative monoids under the multiplication of the completion.
var adicUnitsSubgroup = adicUnitsSubgroupThm{family.Add(registry.ProofEntry{
	Name: "adicUnitsSubgroup",
	Key:  "prop_9057475a5a44e954",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
		Conclusion: "subgroup(«localUnits», adic_units(K, P)) ∧ " +
			"comm_monoid_on(adic_units(K, P), adic_field(K, P).mul, adic_field(K, P).one) ∧ " +
			"comm_monoid_on(«localUnits».carrier, adic_field(K, P).mul, adic_field(K, P).one)",
		Abbrev: Abbrev{{Name: "localUnits", Text: "field_units(adic_field(K, P))"}},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		D := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		v := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		R := a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(K, P))")
		U := a.TermAs[group.GroupOps[Complex]]("«localUnits»")
		units := a.TermAs[Set[Complex]]("adic_units(K, P)")
		unitDef := local_fields.AdicUnitsDef.At(K, P)
		fieldUnits := field.FieldUnitsDef.At(D)
		data := a.Have(
			"the completion has its valuation and multiplicative group",
			"field_on(adic_field(K, P)) ∧ "+
				"valuation_order(field_ring(adic_field(K, P)), adic_order(K, P)) ∧ "+
				"abelian_group_on(«localUnits») ∧ "+
				"group_on(«localUnits»)",
			By(host, prime, adicCompletionModel.At(K, P)))
		contained := a.Have(
			"every local unit is nonzero",
			"adic_units(K, P) ⊆ «localUnits».carrier",
			BySets(unitDef))
		one := a.Have(
			"the identity is a local unit",
			"«localUnits».one ∈ adic_units(K, P)",
			BySets(data, unitDef, group.OneIn.At(U), valuation_order.InverseOrder.At(D, v)))
		product := a.Have(
			"the product of order-zero units has order zero",
			Statement{
				Binders: "∀x y:complex.", Hypotheses: []string{"x ∈ adic_units(K, P)", "y ∈ adic_units(K, P)"},
				Conclusion: "«localUnits».mul(x, y) ∈ adic_units(K, P)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				y := b.FixAs[Complex]("y")
				local := b.Assume()
				members := b.Have(
					"both units are nonzero and have order zero",
					"x ∈ «localUnits».carrier ∧ "+
						"y ∈ «localUnits».carrier ∧ "+
						"adic_order(K, P, x) = 0 ∧ "+
						"adic_order(K, P, y) = 0",
					BySets(local, unitDef))
				inGroup := b.Have(
					"their product is nonzero",
					"«localUnits».mul(x, y) ∈ «localUnits».carrier",
					By(data, members, group.MulIn.At(U, x, y)))
				nonzero := b.Have(
					"the valuation reads both nonzero factors",
					"x ∈ adic_field(K, P).carrier ∧ "+
						"y ∈ adic_field(K, P).carrier ∧ "+
						"x ≠ adic_field(K, P).zero ∧ "+
						"y ≠ adic_field(K, P).zero",
					By(members, completion_product.InFieldUnits.At(D, x), completion_product.InFieldUnits.At(D, y)))
				add := b.Have(
					"the order of the product is the sum of the orders",
					"adic_order(K, P, adic_field(K, P).mul(x, y)) = adic_order(K, P, x) + adic_order(K, P, y)",
					By(data, nonzero, valuation_order.ValuationOrderDef.At(R, v), field.FieldRingDef.At(D)))
				zero := b.Have(
					"the product has order zero",
					"adic_order(K, P, «localUnits».mul(x, y)) = 0",
					ByArith(add, members, fieldUnits, group.GroupMulDef))
				b.Show(
					"the product is a local unit",
					BySets(inGroup, zero, unitDef))
			}))
		inverse := a.Have(
			"the inverse of an order-zero unit has order zero",
			"∀x:complex. x ∈ adic_units(K, P) ⇒ «localUnits».inv(x) ∈ adic_units(K, P)",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				unit := b.Assume()
				member := b.Have(
					"the local unit is nonzero and has order zero",
					"x ∈ «localUnits».carrier ∧ adic_order(K, P, x) = 0",
					BySets(unit, unitDef))
				nonzero := b.Have(
					"the valuation reads this nonzero element",
					"x ∈ adic_field(K, P).carrier ∧ x ≠ adic_field(K, P).zero",
					By(member, completion_product.InFieldUnits.At(D, x)))
				zero := b.Have(
					"negating the order leaves it zero",
					"adic_order(K, P, «localUnits».inv(x)) = 0",
					ByArith(
						nonzero,
						member,
						data,
						valuation_order.InverseOrder.At(D, v),
						fieldUnits,
						group.GroupInvDef))
				b.Show(
					"the inverse is a nonzero element of order zero",
					BySets(data, zero, member, unitDef, group.InvIn.At(U, x)))
			}))
		subgroup := a.Have(
			"the local units form a subgroup",
			"subgroup(«localUnits», adic_units(K, P))",
			By(contained, one, product, inverse, group.SubgroupDef.At(U, units)))
		restricted := a.Have(
			"the subgroup inherits commutativity",
			"abelian_group_on(restrict_group(«localUnits», adic_units(K, P)))",
			By(subgroup, data, abelian_group.SubgroupAbelian.At(U, units)))
		unitMonoid := a.Have(
			"the restricted monoid uses the original multiplication and identity",
			"comm_monoid_on(adic_units(K, P), «localUnits».mul, «localUnits».one)",
			By(
				restricted,
				abelian_group.MonoidOn.At(
					a.TermAs[group.GroupOps[Complex]]("restrict_group(«localUnits», adic_units(K, P))")),
				group.RestrictGroupDef.At(U, units),
				group.GroupCarrierDef,
				group.GroupMulDef,
				group.GroupOneDef))
		a.Show(
			"both monoids use multiplication and identity of the completion",
			By(
				data,
				subgroup,
				unitMonoid,
				abelian_group.MonoidOn.At(U),
				fieldUnits,
				group.GroupMulDef,
				group.GroupOneDef))
	}),
})}

// adicSeparated — the completion at a finite prime is separated: two of its
// elements whose difference lies in every adic ideal are equal, since a nonzero
// difference has an integer order and a natural depth lies above it.
var adicSeparated = adicSeparatedThm{family.Add(registry.ProofEntry{
	Name: "adicSeparated",
	Key:  "prop_5a3ef67a5164ac10",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀a b:complex.",
		Hypotheses: []string{
			"nf_host(K)", "nf_prime(K, P)", "a ∈ adic_field(K, P).carrier", "b ∈ adic_field(K, P).carrier",
			"∀n:num. adic_field(K, P).sub(a, b) ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "a = b",
		Abbrev: Abbrev{
			{Name: "difference", Text: "adic_field(K, P).sub(a, b)"},
			{Name: "differenceOrder", Text: "adic_order(K, P, «difference»)"},
		},
	}, func(d *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], a, b *Expr[Complex],
		host, prime, aIn, bIn, everyDepth Fact,
	) {
		completion := d.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		completeField := d.Have(
			"the completion is a field",
			"field_on(adic_field(K, P))",
			By(host, prime, adicCompletionModel.At(K, P)))
		d.Cases(d.TermAs[Bool]("«difference» = adic_field(K, P).zero"))
		d.When(
			"the difference is zero",
			func(e *Argument, zero Fact) {
				e.Show(
					"zero difference in the completion implies equality",
					By(
						completeField,
						zero,
						aIn,
						bIn,
						field.RingOn.At(completion),
						comm_ring.SubEqZeroIffOn.At(
							e.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(K, P))"), a, b),
						field.FieldRingDef))
			})
		d.Otherwise(
			"a nonzero difference would have an integer order",
			func(e *Argument, nonzero Fact) {
				lowerBounds := e.Have(
					"each natural depth is a lower bound for the order",
					"∀n:num. n ≤ «differenceOrder»",
					e.ForEach(func(n *Expr[Nat]) Action {
						return By(
							nonzero,
							everyDepth.At(n),
							completion_product.InAdicIdeal.At(
								K, P, n, e.TermAs[Complex]("«difference»")))
					}))
				m, exceeds := e.ObtainAs[Nat](
					"choose a natural depth greater than that order",
					"∃m:num. «differenceOrder» < m",
					By(int_embed.OfNumCofinal))
				e.Show(
					"this depth contradicts the supposed lower bound",
					ByArith(exceeds, lowerBounds.At(m)))
			})
	}),
})}

// adicCommonApproximation — two elements of the completion at a finite prime that
// are both within depth n of a third are within depth n of each other: the adic
// ball of depth n is closed under differences.
var adicCommonApproximation = adicCommonApproximationThm{family.Add(registry.ProofEntry{
	Name: "adicCommonApproximation",
	Key:  "prop_aec7a1eb34fba643",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀a b c:complex.",
		Hypotheses: []string{
			"nf_host(K)", "nf_prime(K, P)", "a ∈ adic_field(K, P).carrier", "b ∈ adic_field(K, P).carrier",
			"c ∈ adic_field(K, P).carrier", "adic_field(K, P).sub(a, c) ∈ adic_ideal(K, P, n)",
			"adic_field(K, P).sub(b, c) ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "adic_field(K, P).sub(a, b) ∈ adic_ideal(K, P, n)",
	}, func(d *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], n *Expr[Nat],
		a, b, c *Expr[Complex], host, prime, aIn, bIn, cIn, aNear, bNear Fact,
	) {
		completion := d.TermAs[FieldOps[Complex]]("adic_field(K, P)")
		order := d.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		valuedField := d.Have(
			"the completion field carries its adic valuation",
			"field_on(adic_field(K, P)) ∧ valuation_order(field_ring(adic_field(K, P)), adic_order(K, P))",
			By(host, prime, adicCompletionModel.At(K, P)))
		ball := d.Have(
			"subtracting the two errors keeps the result in the same adic ball",
			"adic_field(K, P).sub(adic_field(K, P).sub(a, c), adic_field(K, P).sub(b, c)) ∈ "+
				"adic_ideal(K, P, n)",
			By(
				aNear,
				bNear,
				valuedField,
				local_fields.AdicIdealDef.At(K, P, n),
				field_completion.AdicBallClosed.At(completion, order, n,
					d.TermAs[Complex]("adic_field(K, P).sub(a, c)"), d.TermAs[Complex]("adic_field(K, P).sub(b, c)"))))
		cancel := d.Have(
			"subtracting the errors cancels the common approximation",
			"adic_field(K, P).sub(adic_field(K, P).sub(a, c), adic_field(K, P).sub(b, c)) = "+
				"adic_field(K, P).sub(a, b)",
			ByArith(aIn, bIn, cIn, valuedField))
		d.Show(
			"the difference of a and b lies in the ball",
			By(ball, cancel))
	}),
})}

// extensionTransitive — number field extensions compose: F inside E inside L puts
// F inside L.
var extensionTransitive = extensionTransitiveThm{family.Add(registry.ProofEntry{
	Name: "extensionTransitive",
	Key:  "prop_f81f8ad3fb17c916",
	Build: family.Theorem(Statement{
		Binders:    "∀F E L:field_ops(complex).",
		Hypotheses: []string{"nf_extension(F, E)", "nf_extension(E, L)"},
		Conclusion: "nf_extension(F, L)",
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], lower, upper Fact) {
		hosts := a.Have(
			"the base and top are hosts and the carriers form a tower",
			"nf_host(F) ∧ nf_host(L) ∧ F.carrier ⊆ E.carrier ∧ E.carrier ⊆ L.carrier",
			By(
				lower,
				upper,
				number_field_places.NfExtensionDef.At(F, E),
				number_field_places.NfExtensionDef.At(E, L)))
		a.Show(
			"the base lies in the top field",
			BySets(hosts, number_field_places.NfExtensionDef.At(F, L)))
	}),
})}

// primeAboveInTower — in a tower F ⊆ E ⊆ L of number fields a prime V of L above
// a prime W of E above a prime P of F lies above P: V contains W, which contains P.
var primeAboveInTower = primeAboveInTowerThm{family.Add(registry.ProofEntry{
	Name: "primeAboveInTower",
	Key:  "prop_a14d5ce6309ecad3",
	Build: family.Theorem(Statement{
		Binders: "∀F E L:field_ops(complex). ∀P W V:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_extension(E, L)", "nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)", "V ∈ nf_fibre(E, L, W)",
		},
		Conclusion: "nf_extension(F, L) ∧ V ∈ nf_fibre(F, L, P)",
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], P, W, V *Expr[Set[Complex]],
		lower, upper, prime, middleAbove, topOverMiddle Fact,
	) {
		middle := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(lower, prime, middleAbove, relative_primes.PrimeAboveContraction.At(F, E, P, W)))
		a.Show(
			"L extends F, and V contains W, which contains P",
			BySets(
				lower,
				upper,
				extensionTransitive.At(F, E, L),
				middle,
				topOverMiddle,
				number_field_places.NfFibreDef.At(E, L, W),
				number_field_places.NfFibreDef.At(F, L, P)))
	}),
})}

func adicLiftIdeal(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀n:num. ∀d:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_prime(F, P)", "W ∈ nf_fibre(F, E, P)", "d ∈ adic_ideal(F, P, n)",
		},
		Conclusion: "adic_lift(F, E, P, W, d) ∈ adic_ideal(E, W, n)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P, W *Expr[Set[Complex]], n *Expr[Nat],
		d *Expr[Complex], extension, prime, above, small Fact,
	) {
		bound := a.Have(
			"the difference is zero or its order is at least n",
			"d ∈ adic_field(F, P).carrier ∧ (d = adic_field(F, P).zero ∨ n ≤ adic_order(F, P, d))",
			By(small, completion_product.InAdicIdeal.At(F, P, n, d)))
		ramification := a.Have(
			"the relative ramification index is positive",
			"0 < nf_rel_e(F, E, P, W)",
			By(extension, prime, above, local_field_extension.RelativeRamificationPositive.At(F, E, P, W)))
		liftBound := a.Have(
			"scaling the order by the ramification index preserves the bound",
			"d = adic_field(F, P).zero ∨ n ≤ nf_rel_e(F, E, P, W) * adic_order(F, P, d)",
			ByArith(
				bound,
				ramification,
				int_ring.LessEqMul.At(a.TermAs[Int]("&nf_rel_e(F, E, P, W) - 1"),
					a.TermAs[Int]("adic_order(F, P, d)"))))
		a.Show(
			"the lifted difference lies in the upper ideal of depth n",
			By(
				extension,
				prime,
				above,
				bound,
				liftBound,
				local_field_extension.AdicLiftIdeal.At(F, E, P, W, n, d)))
	})
}

func adicLiftSub(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_prime(F, P)", "W ∈ nf_fibre(F, E, P)",
			"x ∈ adic_field(F, P).carrier", "y ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«lift»(x) ∈ adic_field(E, W).carrier ∧ " +
			"«lift»(y) ∈ adic_field(E, W).carrier ∧ " +
			"«lift»(adic_field(F, P).sub(x, y)) = adic_field(E, W).sub(«lift»(x), «lift»(y))",
		Abbrev: Abbrev{{Name: "lift", Text: "adic_lift(F, E, P, W)"}},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P, W *Expr[Set[Complex]],
		x, y *Expr[Complex], extension, prime, above, xIn, yIn Fact,
	) {
		homomorphism := a.Have(
			"the chosen lift is a homomorphism of the completion rings",
			"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), «lift»)",
			By(extension, prime, above, local_field_extension.AdicLiftChosen.At(F, E, P, W)))
		lower := a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(F, P))")
		upper := a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(E, W))")
		lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
		a.Show(
			"the lift takes both elements to the upper field and preserves their difference",
			By(
				xIn,
				yIn,
				homomorphism,
				field.FieldRingDef,
				ring_homomorphism.MapIn.At(lower, upper, lift, x),
				ring_homomorphism.MapIn.At(lower, upper, lift, y),
				ring_homomorphism.MapSub.At(lower, upper, lift, x, y)))
	})
}

func adicLiftApproximation(ctx *Script, liftIdeal, liftSub *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀n:num. ∀x y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_prime(F, P)", "W ∈ nf_fibre(F, E, P)",
			"x ∈ F.carrier", "y ∈ adic_field(F, P).carrier",
			"adic_field(F, P).sub(y, adic_map(F, P, x)) ∈ adic_ideal(F, P, n)",
		},
		Conclusion: "«lift»(y) ∈ adic_field(E, W).carrier ∧ " +
			"adic_field(E, W).sub(«lift»(y), adic_map(E, W, x)) ∈ adic_ideal(E, W, n)",
		Abbrev: Abbrev{{Name: "lift", Text: "adic_lift(F, E, P, W)"}},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P, W *Expr[Set[Complex]], n *Expr[Nat],
		x, y *Expr[Complex], extension, prime, above, xIn, yIn, approximation Fact,
	) {
		host := a.Have(
			"F is a number field",
			"nf_host(F)",
			By(extension, number_field_places.NfExtensionDef.At(F, E)))
		embedding := a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")
		homomorphism := a.Have(
			"the embedding of F into its completion is a ring homomorphism",
			"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
			By(host, prime, adicCompletionModel.At(F, P)))
		xAdic := a.Have(
			"the scalar approximation lies in the lower completion",
			"adic_map(F, P, x) ∈ adic_field(F, P).carrier",
			By(
				homomorphism,
				xIn,
				field.FieldRingDef,
				ring_homomorphism.MapIn.At(
					a.TermAs[module_record.RingOps[Complex]]("field_ring(F)"),
					a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(F, P))"), embedding, x)))
		difference := a.Have(
			"the lift preserves the discrepancy with the scalar approximation",
			"«lift»(y) ∈ adic_field(E, W).carrier ∧ "+
				"«lift»(adic_field(F, P).sub(y, adic_map(F, P, x))) = "+
				"adic_field(E, W).sub(«lift»(y), «lift»(adic_map(F, P, x)))",
			By(
				extension,
				prime,
				above,
				yIn,
				xAdic,
				At(liftSub, F, E, P, W, y, a.TermAs[Complex]("adic_map(F, P, x)"))))
		compatible := a.Have(
			"both embeddings give the same scalar in the upper completion",
			"«lift»(adic_map(F, P, x)) = adic_map(E, W, x)",
			By(extension, prime, above, xIn, local_field_extension.AdicLiftChosen.At(F, E, P, W)))
		a.Show(
			"the discrepancy in the upper completion still has depth at least n",
			By(
				extension,
				prime,
				above,
				approximation,
				difference,
				compatible,
				At(liftIdeal,
					F, E, P, W, n, a.TermAs[Complex]("adic_field(F, P).sub(y, adic_map(F, P, x))"))))
	})
}

// adicLiftTower — the chosen embeddings of completions compose in a tower F ⊆ E ⊆
// L: lifting from P to V directly agrees with lifting from P to W and then from W
// to V. At every depth an element of the completion at P is approximated by an
// element x of F, both lifts are then approximated by the image of x, so they agree
// to every depth, and the completion at V is separated.
var adicLiftTower = adicLiftTowerThm{family.Add(registry.ProofEntry{
	Name: "adicLiftTower",
	Key:  "prop_7815f83236b23425",
	Build: family.Sections(Statement{
		Binders: "∀F E L:field_ops(complex). ∀P W V:set(complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_extension(E, L)", "nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)", "V ∈ nf_fibre(E, L, W)",
			"y ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«directLift» = «iteratedLift»",
		Abbrev: Abbrev{
			{Name: "middleLift", Text: "adic_lift(F, E, P, W, y)"},
			{Name: "directLift", Text: "adic_lift(F, L, P, V, y)"},
			{Name: "iteratedLift", Text: "adic_lift(E, L, W, V, «middleLift»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		liftApproximation := adicLiftApproximation(ctx, adicLiftIdeal(ctx), adicLiftSub(ctx))
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E, L *Expr[FieldOps[Complex]],
			P, W, V *Expr[Set[Complex]],
			y *Expr[Complex],
			lower, upper, prime, middleAbove, topOverMiddle, yIn Fact,
		) {
			tower := a.Conjuncts(
				GroupPremises(
					lower, upper, prime, middleAbove, topOverMiddle, primeAboveInTower.At(F, E, L, P, W, V)),
				"L extends F",
				"V lies above P")
			full, topAbove := tower[0], tower[1]
			fields := a.Have(
				"the endpoints are number fields and F is contained in E",
				"nf_host(F) ∧ nf_host(L) ∧ F.carrier ⊆ E.carrier",
				By(
					lower,
					upper,
					number_field_places.NfExtensionDef.At(F, E),
					number_field_places.NfExtensionDef.At(E, L)))
			primes := a.Have(
				"the upper places are primes",
				"nf_prime(E, W) ∧ nf_prime(L, V)",
				By(
					lower,
					full,
					prime,
					middleAbove,
					topAbove,
					relative_primes.PrimeAboveContraction.At(F, E, P, W),
					relative_primes.PrimeAboveContraction.At(F, L, P, V)))
			lowerCompletion := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			topMap := a.TermAs[Fun[Complex, Complex]]("adic_map(L, V)")
			topHom := a.Have(
				"the top completion embedding is a ring homomorphism",
				"ring_homomorphism(field_ring(L), field_ring(adic_field(L, V)), adic_map(L, V))",
				By(fields, primes, adicCompletionModel.At(L, V)))
			closeAtEveryDepth := a.Have(
				"both lifts lie in the top completion and agree to every depth",
				"∀n:num. "+
					"    «directLift» ∈ adic_field(L, V).carrier ∧ "+
					"    «iteratedLift» ∈ adic_field(L, V).carrier ∧ "+
					"    adic_field(L, V).sub(«directLift», «iteratedLift») ∈ adic_ideal(L, V, n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					x, scalar := b.ObtainAs[Complex](
						"approximate y by a scalar from the base field",
						"∃x:complex. x ∈ F.carrier ∧ adic_field(F, P).sub(y, adic_map(F, P, x)) ∈ adic_ideal(F, P, n)",
						By(
							fields,
							prime,
							yIn,
							local_fields.AdicCompletion.At(F, P),
							local_fields.AdicModelDef.At(
								F, P, lowerCompletion, b.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
								b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")),
							local_fields.AdicIdealDef.At(F, P, n)))
					xMiddle := b.Have(
						"the same scalar belongs to E",
						"x ∈ E.carrier",
						BySets(fields, scalar))
					middle := b.Have(
						"the lift to E is approximated by the image of the scalar",
						"«middleLift» ∈ adic_field(E, W).carrier ∧ "+
							"adic_field(E, W).sub(«middleLift», adic_map(E, W, x)) ∈ adic_ideal(E, W, n)",
						By(lower, prime, middleAbove, yIn, scalar, At(liftApproximation, F, E, P, W, n, x, y)))
					direct := b.Have(
						"the direct lift is approximated by the scalar at the top",
						"«directLift» ∈ adic_field(L, V).carrier ∧ "+
							"adic_field(L, V).sub(«directLift», adic_map(L, V, x)) ∈ adic_ideal(L, V, n)",
						By(full, prime, topAbove, yIn, scalar, At(liftApproximation, F, L, P, V, n, x, y)))
					iterated := b.Have(
						"the iterated lift has the same approximation at the top",
						"«iteratedLift» ∈ adic_field(L, V).carrier ∧ "+
							"adic_field(L, V).sub(«iteratedLift», adic_map(L, V, x)) ∈ adic_ideal(L, V, n)",
						By(
							upper,
							primes,
							topOverMiddle,
							xMiddle,
							middle,
							At(liftApproximation, E, L, W, V, n, x, b.TermAs[Complex]("«middleLift»"))))
					xTop := b.Have(
						"the scalar belongs to L",
						"x ∈ L.carrier",
						BySets(scalar, full, number_field_places.NfExtensionDef.At(F, L)))
					approximation := b.Have(
						"the common approximation lands in the top completion",
						"adic_map(L, V, x) ∈ adic_field(L, V).carrier",
						By(
							topHom,
							xTop,
							field.FieldRingDef,
							ring_homomorphism.MapIn.At(
								b.TermAs[module_record.RingOps[Complex]]("field_ring(L)"),
								b.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(L, V))"), topMap, x)))
					b.Show(
						"their common approximation bounds the difference of the lifts",
						By(
							approximation,
							direct,
							iterated,
							fields,
							primes,
							adicCommonApproximation.At(
								L, V, n, b.TermAs[Complex]("«directLift»"), b.TermAs[Complex]("«iteratedLift»"),
								b.TermAs[Complex]("adic_map(L, V, x)"))))
				}))
			allDepths := a.Have(
				"the difference belongs to every adic ideal",
				"∀n:num. adic_field(L, V).sub(«directLift», «iteratedLift») ∈ adic_ideal(L, V, n)",
				a.ForEach(func(n *Expr[Nat]) Action { return By(closeAtEveryDepth.At(n)) }))
			a.Show(
				"the top completion is separated",
				By(
					fields,
					primes,
					closeAtEveryDepth.At(a.TermAs[Nat]("0")),
					allDepths,
					adicSeparated.At(L, V, a.TermAs[Complex]("«directLift»"), a.TermAs[Complex]("«iteratedLift»"))))
		})
	}),
})}

// relativeNormCongruence — the relative norm along a finite extension depends only
// on the embedding of the base: two embeddings that agree on F give norms with the
// same image, and an embedding of fields is one to one.
var relativeNormCongruence = relativeNormCongruenceThm{family.Add(registry.ProofEntry{
	Name: "relativeNormCongruence",
	Key:  "prop_8823b5328d50b975",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀u v:(A → B). ∀x:B.",
		Hypotheses: []string{
			"trace_base_map(F, E, u)", "trace_base_map(F, E, v)", "x ∈ E.carrier",
			"∀a:A. a ∈ F.carrier ⇒ u(a) = v(a)",
		},
		Conclusion: "«normU» = «normV»",
		Abbrev: Abbrev{
			{Name: "normU", Text: "relative_norm(F, E, u, x)"},
			{Name: "normV", Text: "relative_norm(F, E, v, x)"},
		},
	}, func(a *Argument, F *Expr[FieldOps[A]], E *Expr[FieldOps[B]], u, v *Arrow[A, B], x *Expr[B],
		baseU, baseV, xIn, agree Fact,
	) {
		base := a.TermAs[Set[A]]("F.carrier")
		image := a.Have(
			"both embeddings have the same image of the base",
			"image(u, F.carrier) = image(v, F.carrier)",
			By(agree, set_image.ImageCongruence.At(u, v, base)))
		injective := a.Have(
			"u is injective on the base field",
			"injective_on(F.carrier, u)",
			By(
				baseU,
				separable_trace_norm.TraceBaseMapDef.At(F, E, u),
				ring_homomorphism.FieldHomomorphismInjective.At(F, E, u)))
		values := a.Have(
			"both relative norms lie in the base and map to the corresponding field norms",
			"«normU» ∈ F.carrier ∧ "+
				"«normV» ∈ F.carrier ∧ "+
				"u(«normU») = field_norm(field_ring(E), image(u, F.carrier), x) ∧ "+
				"v(«normV») = field_norm(field_ring(E), image(v, F.carrier), x)",
			By(
				baseU,
				baseV,
				xIn,
				separable_trace_norm.RelativeTraceNormValues.At(F, E, u, x),
				separable_trace_norm.RelativeTraceNormValues.At(F, E, v, x)))
		sameImage := a.Have(
			"the two norms have the same image under u",
			"u(«normU») = u(«normV»)",
			By(image, values, agree.At(a.TermAs[A]("«normV»"))))
		a.Show(
			"injectivity on the base identifies the relative norm values",
			By(injective, sameImage, values, functions.InjectiveOnDef.At(base, u)))
	}),
})}

// adicNormTower — the local norms compose in a tower F ⊆ E ⊆ L: the norm from the
// completion at V down to the completion at P is the norm from W to P after the norm
// from V to W. The norm along the composite of the chosen lifts is the composite of
// the two norms, and the composite lift agrees with the direct one on the completion
// at P.
var adicNormTower = adicNormTowerThm{family.Add(registry.ProofEntry{
	Name: "adicNormTower",
	Key:  "prop_179435d877491d90",
	Build: family.Theorem(Statement{
		Binders: "∀F E L:field_ops(complex). ∀P W V:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_extension(E, L)", "nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)", "V ∈ nf_fibre(E, L, W)",
			"x ∈ adic_field(L, V).carrier",
		},
		Conclusion: "adic_norm(F, L, P, V, x) = adic_norm(F, E, P, W, adic_norm(E, L, W, V, x))",
		Abbrev: Abbrev{
			{Name: "lowerLift", Text: "adic_lift(F, E, P, W)"},
			{Name: "upperLift", Text: "adic_lift(E, L, W, V)"},
			{Name: "directLift", Text: "adic_lift(F, L, P, V)"},
			{Name: "compositeLift", Text: "λa:complex. «upperLift»(«lowerLift»(a))"},
			{Name: "directNorm", Text: "relative_norm(adic_field(F, P), adic_field(L, V), «directLift», x)"},
			{Name: "compositeNorm", Text: "relative_norm(adic_field(F, P), " +
				"    adic_field(L, V), " +
				"    «compositeLift», " +
				"    x)"},
			{Name: "upperNorm", Text: "relative_norm(adic_field(E, W), adic_field(L, V), «upperLift», x)"},
		},
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], P, W, V *Expr[Set[Complex]],
		x *Expr[Complex], lower, upper, prime, middleAbove, topOverMiddle, xIn Fact,
	) {
		base := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
		middle := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		top := a.TermAs[FieldOps[Complex]]("adic_field(L, V)")
		embed := a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")
		host := a.Have(
			"F is a number field",
			"nf_host(F)",
			By(lower, number_field_places.NfExtensionDef.At(F, E)))
		middlePrime := a.Have(
			"W is a prime of E",
			"nf_prime(E, W)",
			By(lower, prime, middleAbove, relative_primes.PrimeAboveContraction.At(F, E, P, W)))
		baseEmbedding := a.Have(
			"the base completion is a field and the completion map embeds F",
			"field_on(adic_field(F, P)) ∧ "+
				"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
			By(host, prime, adicCompletionModel.At(F, P)))
		characteristic := a.Have(
			"the base completion inherits characteristic zero",
			"characteristic_zero(field_ring(adic_field(F, P)))",
			By(
				host,
				baseEmbedding,
				number_field_places.NfHostDef.At(F),
				number_field.NumberFieldFiniteOverRationals.At(F),
				separable_trace_norm.CharacteristicZeroAlongEmbedding.At(F, base, embed)))
		baseMaps := a.Have(
			"each completion embedding gives a finite extension",
			"trace_base_map(adic_field(F, P), adic_field(E, W), «lowerLift») ∧ "+
				"trace_base_map(adic_field(E, W), adic_field(L, V), «upperLift») ∧ "+
				"trace_base_map(adic_field(F, P), adic_field(L, V), «directLift»)",
			By(
				lower,
				upper,
				prime,
				middlePrime,
				middleAbove,
				topOverMiddle,
				primeAboveInTower.At(F, E, L, P, W, V),
				local_field_extension.CompletionDegree.At(F, E, P, W),
				local_field_extension.CompletionDegree.At(E, L, W, V),
				local_field_extension.CompletionDegree.At(F, L, P, V)))
		agree := a.Have(
			"the direct and composite lifts agree on the base completion",
			"∀y:complex. y ∈ adic_field(F, P).carrier ⇒ «directLift»(y) = «compositeLift»(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				yIn := b.Assume()
				b.Show(
					"the completion embeddings compose along the tower",
					By(lower, upper, prime, middleAbove, topOverMiddle, yIn, adicLiftTower.At(F, E, L, P, W, V, y)))
			}))
		tower := a.Have(
			"the norm along the composite lift is the composition of the two norms",
			"trace_base_map(adic_field(F, P), adic_field(L, V), «compositeLift») ∧ "+
				"«compositeNorm» = relative_norm(adic_field(F, P), adic_field(E, W), «lowerLift», «upperNorm»)",
			By(
				xIn,
				characteristic,
				baseMaps,
				separable_trace_norm.TraceNormComposite.At(base, middle, top,
					a.TermAs[Fun[Complex, Complex]]("«lowerLift»"), a.TermAs[Fun[Complex, Complex]]("«upperLift»"), x)))
		norm := a.Have(
			"the two lifts of the base give the same relative norm",
			"«directNorm» = «compositeNorm»",
			By(
				xIn,
				agree,
				baseMaps,
				tower,
				relativeNormCongruence.At(
					base,
					top,
					a.TermAs[Fun[Complex, Complex]]("«directLift»"),
					a.TermAs[Fun[Complex, Complex]]("«compositeLift»"),
					x)))
		a.Show(
			"the local norms therefore compose",
			Simp(Fwd(local_field_extension.AdicNormDef)),
			By(norm, tower))
	}),
})}

// adicNormProduct — the local norm from the completion at W down to the
// completion at P carries a product of finitely many nonzero elements to the
// product of their norms: it is a homomorphism of the multiplicative groups, so
// it keeps one and products of two, and it passes through the fold.
var adicNormProduct = adicNormProductThm{family.Add(registry.ProofEntry{
	Name: "adicNormProduct",
	Key:  "prop_7e203093df8e287",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀s:set(A). ∀f:(A → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "nf_prime(F, P)", "W ∈ nf_fibre(F, E, P)", "finite(s)",
			"∀i:A. i ∈ s ⇒ f(i) ∈ field_units(adic_field(E, W)).carrier"},
		Conclusion: "adic_norm(F, " +
			"    E, " +
			"    P, " +
			"    W, " +
			"    module_sum(adic_field(E, W).mul, adic_field(E, W).one, s, f)) = " +
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, s, λi:A. adic_norm(F, E, P, W, f(i)))",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P, W *Expr[Set[Complex]],
		s *Expr[Set[A]], f *Arrow[A, Complex], extension, prime, above, finitelyMany, factors Fact,
	) {
		upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
		unitsE := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))")
		unitsF := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")
		norm := a.TermAs[Fun[Complex, Complex]]("adic_norm(F, E, P, W)")
		upperPlace := a.Have(
			"W is a prime of the upper host",
			"nf_host(E) ∧ nf_prime(E, W)",
			By(
				extension,
				prime,
				above,
				number_field_places.NfExtensionDef.At(F, E),
				relative_primes.PrimeAboveContraction.At(F, E, P, W)))
		upperMonoid := a.Have(
			"the nonzero elements at W form a commutative multiplicative monoid",
			"comm_monoid_on(field_units(adic_field(E, W)).carrier, adic_field(E, W).mul, adic_field(E, W).one)",
			By(upperPlace, adicUnitsSubgroup.At(E, W)))
		hom := a.Have(
			"the local norm is a homomorphism of the nonzero elements",
			"group_homomorphism(field_units(adic_field(E, W)), "+
				"    field_units(adic_field(F, P)), "+
				"    adic_norm(F, E, P, W))",
			By(extension, prime, above, completion_product.AdicNormHomomorphism.At(F, E, P, W)))
		one := a.Have(
			"the local norm carries one to one",
			"adic_norm(F, E, P, W, adic_field(E, W).one) = adic_field(F, P).one",
			By(hom, group_homomorphism.MapOne.At(unitsE, unitsF, norm), field.FieldUnitsDef))
		mul := a.Have(
			"the local norm carries the product of nonzero elements to the product of their norms",
			Statement{
				Binders: "∀r t:complex.",
				Hypotheses: []string{
					"r ∈ field_units(adic_field(E, W)).carrier",
					"t ∈ field_units(adic_field(E, W)).carrier",
				},
				Conclusion: "adic_norm(F, E, P, W, adic_field(E, W).mul(r, t)) = " +
					"adic_field(F, P).mul(adic_norm(F, E, P, W, r), adic_norm(F, E, P, W, t))",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Complex]("r")
				t := b.FixAs[Complex]("t")
				members := b.Assume()
				b.Show(
					"read the homomorphism on the two elements",
					By(
						hom,
						members,
						group_homomorphism.MapMul.At(unitsE, unitsF, norm, r, t),
						field.FieldUnitsDef.At(upper),
						field.FieldUnitsDef.At(lower)))
			}))
		a.Show(
			"the homomorphism carries the product over s",
			By(
				upperMonoid,
				one,
				mul,
				finitelyMany,
				factors,
				finite_sum.ModuleSumMonoidHomomorphism.At(
					a.TermAs[Set[Complex]]("field_units(adic_field(E, W)).carrier"),
					a.TermAs[Op[Complex]]("adic_field(E, W).mul"),
					a.TermAs[Complex]("adic_field(E, W).one"),
					a.TermAs[Op[Complex]]("adic_field(F, P).mul"),
					a.TermAs[Complex]("adic_field(F, P).one"), norm, s, f)))
	}),
})}

// fieldNormUnit — the norm from E down to F of a nonzero element of E is a
// nonzero element of F: E is a finite extension of F, so the norm lies in F,
// and it vanishes only at zero.
var fieldNormUnit = fieldNormUnitThm{family.Add(registry.ProofEntry{
	Name: "fieldNormUnit",
	Key:  "prop_f65dceedf5f5171c",
	Build: family.Theorem(Statement{
		Binders:    "∀F E:field_ops(complex). ∀a:complex.",
		Hypotheses: []string{"nf_extension(F, E)", "a ∈ field_units(E).carrier"},
		Conclusion: "field_norm(field_ring(E), F.carrier, a) ∈ field_units(F).carrier",
	}, func(b *Argument, F, E *Expr[FieldOps[Complex]], a *Expr[Complex], lower, unit Fact) {
		hosts := b.Have(
			"F and E are number fields",
			"nf_host(F) ∧ nf_host(E)",
			By(lower, number_field_places.NfExtensionDef.At(F, E)))
		b.Show(
			"the norm lies in F and vanishes only at zero",
			By(
				hosts,
				unit,
				lower,
				relative_primes.ExtensionSubfield.At(F, E),
				number_field_places.NfHostDef.At(E),
				number_field.NumberFieldFiniteOverRationals.At(E),
				relative_primes.ExtensionFinite.At(F, E),
				separable_trace_norm.TraceNormInBase.At(E, b.TermAs[Set[Complex]]("F.carrier"), a),
				field_norm.FieldNormZeroIffZero.At(E, b.TermAs[Set[Complex]]("F.carrier"), a),
				completion_product.InFieldUnits.At(E, a),
				completion_product.InFieldUnits.At(
					F, b.TermAs[Complex]("field_norm(field_ring(E), F.carrier, a)")),
				number_field_places.HostOperations.At(E),
				number_field_places.HostOperations.At(F)))
	}),
})}

// complexProductNonzero — a product of nonzero complex numbers is nonzero: the
// nonzero numbers hold the empty product 1 and are closed under the product, so
// the fold keeps them. No finiteness is asked.
var complexProductNonzero = complexProductNonzeroThm{family.Add(registry.ProofEntry{
	Name: "complexProductNonzero",
	Key:  "prop_ca53905de44ef7d2",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → complex).",
		Hypotheses: []string{"∀i:A. i ∈ s ⇒ f(i) ≠ &0"},
		Conclusion: "Π_{i∈s} f(i) ≠ &0",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Complex], nonzero Fact) {
		unit := a.Have(
			"the empty product 1 is not zero",
			"neutral_elem(complex_mul) ≠ &0",
			ByArith(comm_monoid.Neutral.Read(complex_field.MulMonoid)))
		products := a.Have(
			"a product of two nonzero complex numbers is nonzero",
			"∀x y:complex. x ≠ &0 ∧ y ≠ &0 ⇒ x * y ≠ &0",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				b.FixAs[Complex]("y")
				both := b.Assume()
				b.Show(
					"ℂ is a field",
					ByArith(both))
			}))
		a.Show(
			"so the fold at complex multiplication keeps the nonzero numbers",
			Simp(Fwd(complex_field.ComplexProductDef)),
			By(
				unit,
				products,
				nonzero,
				comm_monoid.Monoidal.Read(complex_field.MulMonoid),
				monoidal.Closed.At(
					a.TermAs[Op[Complex]]("complex_mul"), a.TermAs[Set[Complex]]("λz:complex. z ≠ &0"), s, f)))
	}),
})}

// complexProductConjugate — conjugation passes through a product of finitely
// many complex numbers: it keeps 1 and carries a product of two to the product
// of the conjugates.
var complexProductConjugate = complexProductConjugateThm{family.Add(registry.ProofEntry{
	Name: "complexProductConjugate",
	Key:  "prop_f597c7829425d7c1",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → complex).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "conj(Π_{i∈s} f(i)) = Π_{i∈s} conj(f(i))",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Complex], finitelyMany Fact) {
		mul := a.TermAs[Op[Complex]]("complex_mul")
		a.Show(
			"conjugation keeps 1 and products of two, so it passes through the fold",
			Unfold(complex_field.ComplexProductDef),
			By(
				finitelyMany,
				monoidal.Homomorphic.At(mul, mul, a.TermAs[Fun[Complex, Complex]]("λz:complex. conj(z)"), s, f),
				comm_monoid.Monoidal.Read(complex_field.MulMonoid),
				comm_monoid.Neutral.Read(complex_field.MulMonoid),
				complex_field.ConjOfReal,
				complex_field.ConjMul))
	}),
})}

// conjugationInjective — conjugating the values of maps into ℂ is one to one:
// two maps whose conjugates agree agree at every point, conjugation being an
// involution.
var conjugationInjective = conjugationInjectiveThm{family.Add(registry.ProofEntry{
	Name: "conjugationInjective",
	Key:  "prop_982b603781899996",
	Build: family.Theorem(
		"∀s:set(complex → complex). injective_on(s, λw:(complex → complex). λa:complex. conj(w(a)))",
		func(a *Argument, s *Expr[Set[Fun[Complex, Complex]]]) {
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			a.FixAs[Fun[Complex, Complex]]("x")
			a.FixAs[Fun[Complex, Complex]]("y")
			equal := a.Assume()
			agree := a.Have(
				"the conjugated maps agree pointwise",
				"∀b:complex. conj(x(b)) = conj(y(b))",
				By(Normalized, equal))
			a.Do(Funext())
			b := a.FixAs[Complex]("b")
			a.Show(
				"conjugation is an involution at each point",
				By(
					agree.At(b),
					complex_field.ConjConj.At(a.TermAs[Complex]("x(b)")),
					complex_field.ConjConj.At(a.TermAs[Complex]("y(b)"))))
		}),
})}

// zpowPositiveLog — an integer power of a positive real is positive, and its
// logarithm is the exponent times the logarithm of the base: a natural power
// directly, a negative one through the reciprocal.
var zpowPositiveLog = zpowPositiveLogThm{family.Add(registry.ProofEntry{
	Name: "zpowPositiveLog",
	Key:  "prop_aabdfea812bb72fc",
	Build: family.Theorem(Statement{
		Binders:    "∀x:real. ∀k:int.",
		Hypotheses: []string{"&0 < x"},
		Conclusion: "&0 < real_zpow(x, k) ∧ log(real_zpow(x, k)) = real_of_int(k) * log(x)",
	}, func(a *Argument, x *Expr[Real], k *Expr[Int], positive Fact) {
		a.Cases(a.TermAs[Bool]("0 ≤ k"))
		a.When(
			"the exponent is nonnegative",
			func(b *Argument, nonnegative Fact) {
				n := b.TermAs[Nat]("num_of_int(k)")
				exponent := b.Have(
					"the natural exponent represents k in ℝ",
					"real_of_int(k) = &num_of_int(k)",
					By(Normalized, nonnegative, int_embed.NumOfIntSection.At(k), real_int.OfNumBridge.At(n)))
				b.Show(
					"the natural power is positive and its logarithm multiplies by the exponent",
					Simp(Fwd(real_zpow.RealZpowDef)),
					By(Normalized, exponent, positive, real_pow.PowPos.At(x, n), real_exp_log.LogPow.At(x, n)))
			})
		a.Otherwise(
			"the exponent is negative",
			func(b *Argument, negative Fact) {
				opposite := b.Have(
					"the opposite exponent is nonnegative",
					"0 ≤ -k",
					ByArith(negative))
				n := b.TermAs[Nat]("num_of_int(-k)")
				exponent := b.Have(
					"the natural exponent represents −k in ℝ",
					"real_of_int(-k) = &num_of_int(-k)",
					By(
						Normalized,
						opposite,
						int_embed.NumOfIntSection.At(b.TermAs[Int]("-k")),
						real_int.OfNumBridge.At(n)))
				power := b.TermAs[Real]("x ^ num_of_int(-k)")
				b.Show(
					"the reciprocal preserves positivity and negates the logarithm",
					Simp(Fwd(real_zpow.RealZpowDef)),
					ByArith(
						exponent,
						positive,
						real_pow.PowPos.At(x, n),
						real_exp_log.LogPow.At(x, n),
						real_exp_log.LogInv.At(power),
						real_order_field.InvPos.At(power),
						real_int.NegBridge.At(k)))
			})
	}),
})}

func productFormulaFiniteFactor(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex). ∀a:complex. ∀P:set(complex).",
		Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)", "real_of_num(0) < real_of_num(nf_degree(K))"},
		Conclusion: "&0 < «primeFactor» ∧ " +
			"log(«primeFactor») = real_of_num(nf_degree(K)) * (nf_weight(K, P) * nf_log_abs(K, P, a))",
		Abbrev: Abbrev{
			{Name: "primeFactor", Text: "real_zpow(real_of_num(number_ideal_norm(field_ring(K), P)), " +
				"    -nf_order(K, P, a))"},
		},
	}, func(b *Argument, K *Expr[FieldOps[Complex]], a *Expr[Complex], P *Expr[Set[Complex]],
		host, prime, degree Fact,
	) {
		below := b.TermAs[Nat]("nf_below(K, P)")
		residueDegree := b.TermAs[Nat]("nf_f(K, P)")
		belowReal := b.TermAs[Real]("real_of_num(nf_below(K, P))")
		data := b.Have(
			"the prime ideal norm is the residue characteristic to the residue degree",
			"nat_prime(nf_below(K, P)) ∧ "+
				"0 < nf_e(K, P) ∧ "+
				"number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P)",
			By(host, prime, number_field_places.FinitePlaceData.At(K, P)))
		positive := b.Have(
			"the residue characteristic and ramification index are positive",
			"real_of_num(0) < real_of_num(nf_below(K, P)) ∧ real_of_num(0) < real_of_num(nf_e(K, P))",
			ByArith(data, nat_prime.PrimeAtLeastTwo.At(below)))
		normPower := b.Have(
			"the norm remains a prime power when embedded in ℝ",
			"real_of_num(number_ideal_norm(field_ring(K), P)) = real_of_num(nf_below(K, P)) ^ nf_f(K, P)",
			By(data, real_pow.OfNumPow.At(below, residueDegree)))
		logNorm := b.Have(
			"the logarithm of the ideal norm includes the residue degree",
			"real_of_num(0) < real_of_num(number_ideal_norm(field_ring(K), P)) ∧ "+
				"log(real_of_num(number_ideal_norm(field_ring(K), P))) = "+
				"real_of_num(nf_f(K, P)) * log(real_of_num(nf_below(K, P)))",
			By(
				positive,
				normPower,
				real_pow.PowPos.At(belowReal, residueDegree),
				real_exp_log.LogPow.At(belowReal, residueDegree)))
		localOrder := b.TermAs[Int]("nf_order(K, P, a)")
		factor := b.Have(
			"the logarithm of the local factor is the negative order times the log norm",
			"&0 < «primeFactor» ∧ "+
				"log(«primeFactor») = "+
				"real_of_int(-nf_order(K, P, a)) * log(real_of_num(number_ideal_norm(field_ring(K), P)))",
			By(
				logNorm,
				zpowPositiveLog.At(b.TermAs[Real]("real_of_num(number_ideal_norm(field_ring(K), P))"),
					b.TermAs[Int]("-nf_order(K, P, a)"))))
		b.Show(
			"the degree cancels the degree denominator in the local weight",
			Simp(Fwd(number_field_places.NfWeightDef), Fwd(number_field_places.NfLogAbsDef)),
			ByArith(
				positive,
				logNorm,
				factor,
				degree,
				real_int.NegBridge.At(localOrder),
				real_construction.OfNumMul.At(b.TermAs[Nat]("nf_e(K, P)"), residueDegree)))
	})
}

// multiplicativeProductFormula — the product formula in multiplicative form: for
// a nonzero element a of a number field K, the product of |u(a)| over the
// embeddings u times the product of N(P)^(-ord_P(a)) over the primes of the
// support of a is one. Both products are positive, and their logarithms are the
// archimedean and the degree-weighted finite sums of the logarithmic product
// formula, which cancel.
var multiplicativeProductFormula = multiplicativeProductFormulaThm{family.Add(registry.ProofEntry{
	Name: "multiplicativeProductFormula",
	Key:  "prop_47d204407734a897",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex). ∀a:complex.",
		Hypotheses: []string{"nf_host(K)", "a ∈ field_units(K).carrier"},
		Conclusion: "«archProduct» * «finiteProduct» = &1",
		Abbrev: Abbrev{
			{Name: "archProduct", Text: "Π_{u∈nf_embeddings(K)} |u(a)|"},
			{Name: "finiteFactors", Text: "λP:set(complex). " +
				"    real_zpow(real_of_num(number_ideal_norm(field_ring(K), P)), -nf_order(K, P, a))"},
			{Name: "finiteProduct", Text: "real_product(nf_support(K, a), «finiteFactors»)"},
			{Name: "logFiniteFactors", Text: "λP:set(complex). log(«finiteFactors»(P))"},
			{Name: "weightedLogs", Text: "λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, a)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		finiteFactor := productFormulaFiniteFactor(ctx)
		return ctx.Theorem(headline, func(
			b *Argument,
			K *Expr[FieldOps[Complex]],
			a *Expr[Complex],
			host, unit Fact,
		) {
			scalar := b.Have(
				"a is a nonzero element of K",
				"a ∈ K.carrier ∧ a ≠ complex_of_real(&0)",
				By(host, unit, completion_product.InFieldUnits.At(K, a), number_field_places.HostOperations.At(K)))
			formula := b.Have(
				"the normalized logarithmic sum vanishes",
				"finite(nf_support(K, a)) ∧ "+
					"(Σ_{u∈nf_embeddings(K)} log(|u(a)|)) / real_of_num(nf_degree(K)) + "+
					"real_sum(nf_support(K, a), «weightedLogs») = "+
					"&0",
				By(host, scalar, relative_primes.ProductFormula.At(K, a)))
			degree := b.Have(
				"the normalization degree is positive",
				"real_of_num(0) < real_of_num(nf_degree(K))",
				ByArith(host, number_field_places.DegreePositive.At(K)))
			embeddings := b.Have(
				"there are finitely many complex embeddings",
				"finite(nf_embeddings(K))",
				By(host, number_field_places.EmbeddingCount.At(K)))
			archPositive := b.Have(
				"every archimedean factor is positive",
				"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ &0 < |u(a)|",
				By(host, scalar, number_field_places.EmbeddingAbsPositive))
			archLog := b.Have(
				"the archimedean product is positive and has the archimedean log sum",
				"&0 < «archProduct» ∧ log(«archProduct») = Σ_{u∈nf_embeddings(K)} log(|u(a)|)",
				By(
					embeddings,
					archPositive,
					real_exp_log.LogProduct.At(
						b.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)"),
						b.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |u(a)|"))))
			factors := b.Have(
				"each finite factor is positive and recovers the unnormalized local logarithm",
				Statement{
					Binders:    "∀P:set(complex).",
					Hypotheses: []string{"P ∈ nf_support(K, a)"},
					Conclusion: "&0 < «finiteFactors»(P) ∧ " +
						"log(«finiteFactors»(P)) = real_of_num(nf_degree(K)) * «weightedLogs»(P)",
				},
				Derive(func(c *Argument) {
					P := c.FixAs[Set[Complex]]("P")
					support := c.Assume()
					prime := c.Have(
						"the support consists of finite primes",
						"nf_prime(K, P)",
						BySets(support, number_field_places.NfSupportDef.At(K, a)))
					c.Show(
						"the prime ideal norm computes this factor",
						By(host, prime, degree, At(finiteFactor, K, a, P)))
				}))
			support := b.TermAs[Set[Set[Complex]]]("nf_support(K, a)")
			finiteLog := b.Have(
				"the finite product is positive and its log is the sum of finite logarithms",
				"&0 < «finiteProduct» ∧ log(«finiteProduct») = real_sum(nf_support(K, a), «logFiniteFactors»)",
				By(
					factors,
					formula,
					real_exp_log.LogProduct.At(
						support, b.TermAs[Fun[Set[Complex], Real]]("«finiteFactors»"))))
			sum := b.Have(
				"the finite log sum equals the degree times the weighted log sum",
				"real_sum(nf_support(K, a), «logFiniteFactors») = "+
					"real_of_num(nf_degree(K)) * real_sum(nf_support(K, a), «weightedLogs»)",
				By(
					factors,
					real_sum.Congruence.At(support,
						b.TermAs[Fun[Set[Complex], Real]]("«logFiniteFactors»"),
						b.TermAs[Fun[Set[Complex], Real]](
							"λP:set(complex). real_of_num(nf_degree(K)) * «weightedLogs»(P)")),
					real_sum.ScalarLeft.At(b.TermAs[Real]("real_of_num(nf_degree(K))"),
						b.TermAs[Fun[Set[Complex], Real]]("«weightedLogs»"), support)))
			vanishes := b.Have(
				"after clearing the degree, the two log sums cancel",
				"(Σ_{u∈nf_embeddings(K)} log(|u(a)|)) + real_sum(nf_support(K, a), «logFiniteFactors») = &0",
				ByArith(sum, degree, formula))
			positive := b.Have(
				"the product of the two positive products is positive",
				"&0 < «archProduct» * «finiteProduct»",
				ByArith(archLog, finiteLog))
			logZero := b.Have(
				"the logarithm of the total product vanishes",
				"log(«archProduct» * «finiteProduct») = &0",
				ByArith(
					vanishes,
					archLog,
					finiteLog,
					real_exp_log.LogMul.At(b.TermAs[Real]("«archProduct»"), b.TermAs[Real]("«finiteProduct»"))))
			b.Show(
				"exponentiating the vanishing logarithm gives one",
				By(
					Normalized,
					logZero,
					positive,
					real_exp_log.ExpZero,
					real_exp_log.ExpLog.At(b.TermAs[Real]("«archProduct» * «finiteProduct»"))))
		})
	}),
})}
