// completion.go — the completion of a number field at a finite place: the
// completion of the field at the order of the prime is an adic model, so
// the chosen completion is one, and the image of an element of order one
// is a uniformizer.

package local_fields

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicNumberFieldValuation — a number field in ℂ is a field, and its order
// at a nonzero prime is a valuation: the field has an integral basis, and
// the places theorem reads the order off it.
var AdicNumberFieldValuation = adicNumberFieldValuationThm{family.Add(registry.ProofEntry{
	Name: "AdicNumberFieldValuation",
	Key:  "prop_55cce1d3edfd7cfa",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "field_on(K) ∧ valuation_order(field_ring(K), nf_order(K, P))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], h Fact) {
			given := a.Conjuncts(
				h,
				"K is a number field in ℂ",
				"P is a nonzero prime of K")
			numberField := a.Have(
				"K is a number field, and so a field",
				"number_field(K) ∧ field_on(K)",
				By(given[0], number_field_places.NfHostDef, number_field.NumberFieldDef),
			)
			b, basis := a.ObtainAs[Fun[Nat, Complex]](
				"take an integral basis b of K",
				"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
				By(
					numberField,
					ring_of_integers.RingOfIntegersFreeRankN,
					linear_independence.FiniteBasisIndexed,
					ring_of_integers.IntegralBasisDef,
					number_field_places.NfDegreeDef),
			)
			a.Show(
				"the places theorem at the basis b makes the order at P a valuation",
				By(given[0], given[1], basis, numberField, number_field_places.Places.At(K, b)),
			)
		}),
})}

// AdicCompletionModelExists — the completion of a number field at the
// order of a nonzero prime is an adic model of the field at the prime.
var AdicCompletionModelExists = adicCompletionModelExistsThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionModelExists",
	Key:  "prop_8a53b292ff6f65b3",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "adic_model(K, " +
			"    P, " +
			"    adic_completion(K, nf_order(K, P)), " +
			"    adic_completion_order(K, nf_order(K, P)), " +
			"    adic_completion_map(K, nf_order(K, P)))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], h Fact) {
			valuation := a.Conjuncts(
				GroupPremises(h, AdicNumberFieldValuation.At(K, P)),
				"K is a field",
				"its order at P is a valuation")
			v := a.TermAs[Fun[Complex, Int]]("nf_order(K, P)")
			a.Show(
				"the completion at v is a field with a complete "+
					"valuation, and K maps densely into it, keeping the order",
				By(
					valuation[0],
					valuation[1],
					field_completion.AdicCompletionFieldOn.At(K, v),
					field_completion.AdicCompletionValuation.At(K, v),
					field_completion.AdicCompletionMapHomomorphism.At(K, v),
					At(field_completion.AdicCompletionExtends, K, v),
					At(field_completion.AdicCompletionDense, K, v),
					At(field_completion.AdicCompletionComplete, K, v),
					AdicModelDef),
			)
		}),
})}

// AdicModelChosen — the chosen completion, order and embedding at a nonzero
// prime form an adic model: a model exists, and the choices are made among
// models.
var AdicModelChosen = adicModelChosenThm{family.Add(registry.ProofEntry{
	Name: "AdicModelChosen",
	Key:  "prop_bb87b0f72c2fe003",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], h Fact) {
			parts := a.Conjuncts(
				h,
				"K is a number field in ℂ",
				"P is a nonzero prime of K")
			model := a.Have(
				"a model exists: the completion at the order of P",
				"∃L:field_ops(complex). ∃v:(complex → int). ∃u:(complex → complex). adic_model(K, P, L, v, u)",
				By(Normalized, parts[0], parts[1], AdicCompletionModelExists.At(K, P)))
			field := a.Have(
				"the chosen field carries a model",
				"∃v:(complex → int). ∃u:(complex → complex). adic_model(K, P, adic_field(K, P), v, u)",
				By(HilbertDenoted, model, AdicFieldDef.At(K, P)))
			order := a.Have(
				"with the chosen order, it still carries one",
				"∃u:(complex → complex). adic_model(K, P, adic_field(K, P), adic_order(K, P), u)",
				By(HilbertDenoted, field, AdicOrderDef.At(K, P)))
			a.Show(
				"and with the chosen embedding it is one",
				By(HilbertDenoted, order, AdicMapDef.At(K, P)))
		}),
})}

// AdicSequentiallyDense — every point y of the completion of K at P is the
// limit of a sequence of K: K is dense, so some a(n) in K has y − a(n) in the
// ball of radius n, and the balls shrink as the radius grows.
var AdicSequentiallyDense = adicSequentiallyDenseThm{family.Add(registry.ProofEntry{
	Name: "AdicSequentiallyDense",
	Key:  "prop_bc123fea5a837ce5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"y ∈ adic_field(K, P).carrier",
		},
		Conclusion: "∃a:(num → complex). " +
			"    (∀i:num. a(i) ∈ K.carrier) ∧ " +
			"    adic_converges(adic_field(K, P), adic_order(K, P), λi:num. adic_map(K, P, a(i)), y)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			y *Expr[Complex],
			host, prime, yIn Fact,
		) {
			KP := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
			vP := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
			model := a.Conjuncts(
				a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
				"the completion is a field",
				"its order is a valuation",
				"the embedding is a ring homomorphism",
				"the embedding keeps the order of a nonzero element",
				"K is dense in the completion",
				"the completion is complete")
			approximants, chosen := a.ObtainAs[Fun[Nat, Complex]](
				"choose a(n) in K with y − a(n) in the ball of radius n",
				"∃a:(num → complex). ∀n:num. "+
					"    a(n) ∈ K.carrier ∧ "+
					"    adic_field(K, P).sub(y, adic_map(K, P, a(n))) ∈ "+
					"    adic_ball(adic_field(K, P), adic_order(K, P), n)",
				By(yIn, model[4]))
			within := a.Have(
				"from index n on, y − a(i) lies in the ball of radius n",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_field(K, P).sub(y, adic_map(K, P, a(i))) ∈ "+
					"    adic_ball(adic_field(K, P), adic_order(K, P), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Take(n)
					i := b.FixAs[Nat]("i")
					late := b.Assume()
					b.Show(
						"the balls shrink as the radius grows",
						By(
							late,
							chosen.At(i),
							field_completion.AdicBallMono.At(
								KP,
								vP,
								n,
								i,
								b.TermAs[Complex]("adic_field(K, P).sub(y, adic_map(K, P, a(i)))"))))
				}))
			a.Show(
				"the chosen sequence lies in K and converges to y",
				Witness(approximants),
				By(
					yIn,
					chosen,
					within,
					field_completion.AdicConvergesDef.At(
						KP,
						vP,
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(K, P, a(i))"),
						y)))
		}),
})}

// AdicUniformizer — an element of the field of order one at the prime
// gives a uniformizer of the completion: its image is a nonzero element, a
// unit, of order one.
var AdicUniformizer = adicUniformizerThm{family.Add(registry.ProofEntry{
	Name: "AdicUniformizer",
	Key:  "prop_ddc20ef18a2e41b0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀π:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"π ∈ K.carrier",
			"π ≠ K.zero",
			"nf_order(K, P, π) = 1",
		},
		Conclusion: "∃t:complex. t ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, t) = 1",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], π *Expr[Complex], h Fact) {
			given := a.Conjuncts(
				h,
				"K is a number field in ℂ",
				"P is a nonzero prime of K",
				"π lies in K",
				"π is nonzero",
				"π has order one at P")
			model := a.Conjuncts(
				a.Unfolded(GroupPremises(given[0], given[1], AdicModelChosen.At(K, P)), AdicModelDef),
				"the completion is a field",
				"its order is a valuation",
				"the embedding is a ring homomorphism",
				"the embedding keeps the order of a nonzero element",
				"K is dense in the completion",
				"the completion is complete")
			kField := a.Conjuncts(
				GroupPremises(given[0], given[1], AdicNumberFieldValuation.At(K, P)),
				"K is a field",
				"its order at P is a valuation")
			image := a.Have(
				"the image of π is a nonzero element of the completion",
				"adic_map(K, P, π) ∈ adic_field(K, P).carrier ∧ adic_map(K, P, π) ≠ adic_field(K, P).zero",
				By(
					kField[0],
					model[0],
					given[3],
					given[2],
					At(ring_homomorphism.MapIn.Read(model[2]), π),
					At(ring_homomorphism.ZeroIffImageZero.Read(model[2]), π),
					At(
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						K,
						a.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)")),
					field.FieldRingDef),
			)
			a.Show(
				"the image of π is a unit of the completion, of order one",
				Witness(a.TermAs[Complex]("adic_map(K, P, π)")),
				BySets(
					image,
					model[3].At(π),
					given[3],
					given[2],
					given[4],
					field.FieldUnitsDef,
					group.GroupCarrierDef),
			)
		}),
})}

// AdicCompletion — at each finite place the chosen completion is an adic
// model of the field, and it has a uniformizer of order one: an element of
// order one at the prime maps to one.
var AdicCompletion = adicCompletionThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletion",
	Key:  "prop_a16b084bf6fd0ea3",
	Reading: "At each finite place the completion admits a dense field " +
		"embedding, a complete discrete valuation and a uniformizer of order one.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P)) ∧ " +
			"(∃t:complex. t ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, t) = int_of_num(1))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], h Fact) {
		π, uniformizer := a.ObtainAs[Complex](
			"take π in K of order one at P",
			"∃π:complex. π ∈ K.carrier ∧ π ≠ K.zero ∧ nf_order(K, P, π) = &1",
			By(h, At(NumberFieldUniformizer, K, P)))
		a.Show(
			"the chosen completion is an adic model, and the image of π is a uniformizer",
			By(h, uniformizer, AdicModelChosen.At(K, P), AdicUniformizer.At(K, P, π)))
	}),
})}

// AdicOrderOnto — every integer is the order of a nonzero element of the completion: a power
// of a uniformizer, or the inverse of one.
var AdicOrderOnto = adicOrderOntoThm{family.Add(registry.ProofEntry{
	Name: "AdicOrderOnto",
	Key:  "prop_5c8d080b8147a1a4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀k:int.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "∃y:complex. y ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, y) = k",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			k *Expr[Int],
			host, prime Fact,
		) {
			KP := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
			units := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
			vP := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
			model := a.Conjuncts(
				a.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
				"the completion is a field",
				"its order is a valuation",
				"the embedding is a ring homomorphism",
				"the embedding keeps the order of a nonzero element",
				"K is dense in the completion",
				"the completion is complete")
			t, uniformizer := a.ObtainAs[Complex](
				"choose a uniformizer t, a nonzero element of order one",
				"∃t:complex. t ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, t) = 1",
				By(host, prime, AdicCompletion.At(K, P)),
			)
			tIn := a.Have(
				"t is a nonzero element of the completion",
				"t ∈ adic_field(K, P).carrier ∧ t ≠ adic_field(K, P).zero",
				BySets(uniformizer),
			)
			unitGroup := a.Have(
				"the nonzero elements of the completion form a group",
				"group_on(field_units(adic_field(K, P)))",
				By(model[0], field.FieldUnitsAbelianGroupOn.At(KP), abelian_group.GroupOn.At(units)),
			)
			powers := a.Have(
				"the powers of t realize every natural order",
				"∀j:num. ∃y:complex. y ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, y) = j",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Take(b.TermAs[Complex]("monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, t, j)"))
					powerUnit := b.Have(
						"tʲ is nonzero",
						"monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, t, j) ∈ "+
							"field_units(adic_field(K, P)).carrier",
						By(
							uniformizer,
							unitGroup,
							group.PowIn.At(units, t, j),
							field.FieldUnitsDef.At(KP),
							group.GroupMulDef,
							group.GroupOneDef),
					)
					b.Show(
						"of order j",
						ByArith(
							powerUnit,
							uniformizer,
							tIn,
							model[0],
							model[1],
							valuation_order.PowerOrder.At(KP, vP, t, j)),
					)
				}),
			)
			a.Cases(a.TermAs[Bool]("int_of_num(0) ≤ k"))
			a.When(
				"a nonnegative order is a natural one",
				func(b *Argument, nonnegative Fact) {
					b.Show(
						"take a power of t",
						By(powers.At(b.TermAs[Nat]("num_of_int(k)")), nonnegative, int_embed.NumOfIntSection.At(k)),
					)
				})
			a.Otherwise(
				"a negative order is the negative of a natural one",
				func(b *Argument, negative Fact) {
					oppositeNonnegative := b.Have(
						"-k is nonnegative",
						"0 ≤ -k",
						ByArith(negative),
					)
					opposite := b.TermAs[Int]("-k")
					y, oppositeOrder := b.ObtainAs[Complex](
						"choose a nonzero y of order -k",
						"∃y:complex. y ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, y) = -k",
						By(
							powers.At(b.TermAs[Nat]("num_of_int(-k)")),
							oppositeNonnegative,
							int_embed.NumOfIntSection.At(opposite)),
					)
					yIn := b.Have(
						"y is a nonzero element of the completion",
						"y ∈ adic_field(K, P).carrier ∧ y ≠ adic_field(K, P).zero",
						BySets(oppositeOrder),
					)
					b.Show(
						"its inverse has order k",
						Witness(b.TermAs[Complex]("adic_field(K, P).inv(y)")),
						ByArith(
							oppositeOrder,
							yIn,
							model[0],
							model[1],
							unitGroup,
							group.InvIn.At(units, y),
							field.FieldUnitsDef.At(KP),
							group.GroupInvDef,
							valuation_order.InverseOrder.At(KP, vP)),
					)
				})
		}),
})}
