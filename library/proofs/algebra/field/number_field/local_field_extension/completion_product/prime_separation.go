// prime_separation.go — the primes above P told apart by their completions: a global
// integer lies in one prime and not the other, and the orders of its local norms differ.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CompatibleCompletionsSamePrime — two primes above P whose completions are identified by
// an isomorphism compatible with the lifts of the completion at P and with the embeddings
// of E are equal: otherwise a nonzero integer of E lies in the one prime and not in the
// other, and its local norms, which the isomorphism identifies, have orders of different
// sign.
var CompatibleCompletionsSamePrime = compatibleCompletionsSamePrimeThm{family.Add(registry.ProofEntry{
	Name: "CompatibleCompletionsSamePrime",
	Key:  "prop_4c56b1d8884681fa",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W V:set(complex). ∀h:(complex → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"V ∈ nf_fibre(F, E, P)",
			"ring_isomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, V)), h)",
			"∀a:complex. a ∈ adic_field(F, P).carrier ⇒ h(adic_lift(F, E, P, W, a)) = adic_lift(F, E, P, V, a)",
			"∀x:complex. x ∈ E.carrier ⇒ h(adic_map(E, W, x)) = adic_map(E, V, x)",
		},
		Conclusion: "W = V",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A nonzero integer lies in a prime exactly when its image in the completion has
			// positive order.
			primeMembership := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_host(K)",
					"nf_prime(K, P)",
					"x ∈ nf_integers(K).carrier",
					"x ≠ K.zero",
				},
				Conclusion: "adic_map(K, P, x) ∈ field_units(adic_field(K, P)).carrier ∧ " +
					"(x ∈ P ⇔ 1 ≤ adic_order(K, P, adic_map(K, P, x)))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					x *Expr[Complex],
					host, prime, integer, nonzero Fact,
				) {
					ideal := a.Have(
						"P is an ideal of the integers of K, contained in them",
						"comm_ring_on(nf_integers(K)) ∧ ring_ideal(nf_integers(K), P) ∧ P ⊆ nf_integers(K).carrier",
						By(
							host,
							prime,
							At(number_field_places.IntegersCommRing, K),
							At(number_field_places.NfPrimeDef, K, P),
							At(ring_ideal.PrimeIdealDef.Inst[Complex](), a.Term("nf_integers(K)"), P),
							At(ring_ideal.IdealSubset.Inst[Complex](), a.Term("nf_integers(K)"), P)),
					)
					firstPower := a.Have(
						"the first power of P is P",
						"ideal_pow(nf_integers(K), P, 1) = P",
						By(
							ideal,
							nat_arith.OneIsSucZero,
							At(ring_ideal.IdealPowSuc.Inst[Complex](), a.Term("nf_integers(K)"), P, a.TermAs[Nat]("0")),
							At(ring_ideal.IdealPowZero.Inst[Complex](), a.Term("nf_integers(K)"), P),
							At(
								ring_ideal.IdealMulComm.Inst[Complex](),
								a.Term("nf_integers(K)"),
								P,
								a.TermAs[Set[Complex]]("nf_integers(K).carrier")),
							At(ring_ideal.IdealMulOne.Inst[Complex](), a.Term("nf_integers(K)"), P),
							At(set_order.SubsetRefl.Inst[Complex](), a.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
					)
					inK := a.Have(
						"an integer of K lies in K",
						"x ∈ K.carrier",
						BySets(integer, At(integral_closure.RingOfIntegersDef.Inst[Complex](), a.Term("field_ring(K)"))),
					)
					model := a.Have(
						"the completion embedding is a ring map that keeps the order of x",
						"field_on(K) ∧ "+
							"field_on(adic_field(K, P)) ∧ "+
							"ring_homomorphism(field_ring(K), field_ring(adic_field(K, P)), adic_map(K, P)) ∧ "+
							"adic_order(K, P, adic_map(K, P, x)) = nf_order(K, P, x)",
						By(
							inK,
							host,
							prime,
							nonzero,
							At(local_fields.AdicNumberFieldValuation, K, P),
							At(local_fields.AdicModelChosen, K, P),
							At(
								local_fields.AdicModelDef,
								K,
								P,
								a.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
								a.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"))),
					)
					units := a.Have(
						"x is a unit of K, and the embedding maps units to units",
						"group_homomorphism(field_units(K), field_units(adic_field(K, P)), adic_map(K, P)) ∧ "+
							"x ∈ field_units(K).carrier",
						BySets(
							inK,
							model,
							nonzero,
							At(
								ring_homomorphism.FieldHomomorphismUnits.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								K,
								a.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"))),
					)
					a.Show(
						"x lies in P exactly when its order at P is at least one",
						By(
							Normalized,
							firstPower,
							model,
							host,
							prime,
							integer,
							nonzero,
							units,
							At(
								group_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.Term("field_units(K)"),
								a.Term("field_units(adic_field(K, P))"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"),
								x),
							At(local_fields.PrimePowerByOrder, K, P, a.TermAs[Nat]("1"), x)),
					)
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				F, E *Expr[FieldOps[Complex]],
				P, W, V *Expr[Set[Complex]],
				h *Arrow[Complex, Complex],
				extension, prime, wAbove, vAbove, isomorphism, onLifts, onGlobal Fact,
			) {
				primes := a.Have(
					"F and E are number-field hosts and W, V are primes of E",
					"nf_host(F) ∧ nf_host(E) ∧ nf_prime(E, W) ∧ nf_prime(E, V)",
					BySets(
						extension,
						wAbove,
						vAbove,
						At(number_field_places.NfExtensionDef, F, E),
						At(number_field_places.NfFibreDef, F, E, P)),
				)
				ideals := a.Have(
					"W is a maximal ideal of the integers of E and V a proper one",
					"maximal_ideal(nf_integers(E), W) ∧ "+
						"ring_ideal(nf_integers(E), V) ∧ "+
						"nf_integers(E).one ∉ V ∧ "+
						"E.zero ∈ V ∧ "+
						"W ⊆ nf_integers(E).carrier",
					By(
						primes,
						At(number_field_places.NonzeroPrimeMaximal, E, W),
						At(number_field_places.NfPrimeDef, E, V),
						At(ring_ideal.MaximalIdealDef.Inst[Complex](), a.Term("nf_integers(E)"), W),
						At(ring_ideal.PrimeIdealDef.Inst[Complex](), a.Term("nf_integers(E)"), V),
						At(ring_ideal.IdealSubset.Inst[Complex](), a.Term("nf_integers(E)"), W),
						At(ring_ideal.RingIdealDef.Inst[Complex](), a.Term("nf_integers(E)"), V),
						At(number_field_places.IntegerRingProjections, E)),
				)
				a.Cases(a.TermAs[Bool]("W ⊆ V"))
				a.When(
					"if W lies in V, maximality of W gives W = V",
					func(b *Argument, included Fact) {
						b.Show(
							"a maximal ideal inside a proper ideal is that ideal",
							By(included, ideals, At(ring_ideal.MaximalIdealDef.Inst[Complex](), b.Term("nf_integers(E)"), W)),
						)
					})
				a.Otherwise(
					"otherwise an integer of W outside V has local norms of different orders, which h identifies",
					func(b *Argument, notIncluded Fact) {
						z, separating := b.ObtainAs[Complex](
							"choose a nonzero integer of E in W but not in V",
							"∃z:complex. z ∈ W ∧ z ∉ V ∧ z ∈ nf_integers(E).carrier ∧ z ≠ E.zero",
							BySets(notIncluded, ideals),
							Named("z"),
						)
						base := b.Have(
							"F is a field of characteristic zero embedded in its completion at P",
							"field_on(F) ∧ "+
								"field_on(adic_field(F, P)) ∧ "+
								"characteristic_zero(field_ring(F)) ∧ "+
								"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
							By(
								primes,
								prime,
								At(number_field_places.NfHostDef, F),
								At(number_field.NumberFieldFiniteOverRationals, F),
								At(local_fields.AdicModelChosen, F, P),
								At(
									local_fields.AdicModelDef,
									F,
									P,
									b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
									b.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
									b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
						)
						completions := b.Have(
							"the completion at W is a finite extension of the completion at P, which has characteristic zero",
							"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W)) ∧ "+
								"field_on(adic_field(E, V)) ∧ "+
								"characteristic_zero(field_ring(adic_field(F, P)))",
							By(
								base,
								extension,
								prime,
								wAbove,
								vAbove,
								At(local_field_extension.CompletionDegree, F, E, P, W),
								At(local_field_extension.CompletionDegree, F, E, P, V),
								At(
									separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
									b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
									b.TermAs[FieldOps[Complex]]("adic_field(E, V)"),
									b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, V)")),
								At(
									ctx.AtTypeVars(
										separable_trace_norm.CharacteristicZeroAlongEmbedding,
										TypeBinder.BindA[Complex](),
										TypeBinder.BindB[Complex]()),
									F,
									b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
									b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
						)
						orders := b.Have(
							"z is a unit in both completions, of positive order at W and not at V",
							"adic_map(E, W, z) ∈ field_units(adic_field(E, W)).carrier ∧ "+
								"adic_map(E, V, z) ∈ field_units(adic_field(E, V)).carrier ∧ "+
								"1 ≤ adic_order(E, W, adic_map(E, W, z)) ∧ "+
								"¬(1 ≤ adic_order(E, V, adic_map(E, V, z)))",
							By(primes, separating, At(primeMembership, E, W, z), At(primeMembership, E, V, z)),
						)
						inCompletion := b.Have(
							"z lies in E and its image in the completion at W",
							"z ∈ E.carrier ∧ adic_map(E, W, z) ∈ adic_field(E, W).carrier",
							BySets(
								separating,
								orders,
								At(integral_closure.RingOfIntegersDef.Inst[Complex](), b.Term("field_ring(E)"))),
						)
						equalNorms := b.Have(
							"h identifies the local norms of z at W and at V",
							"adic_norm(F, E, P, W, adic_map(E, W, z)) = adic_norm(F, E, P, V, adic_map(E, V, z))",
							By(
								inCompletion,
								isomorphism,
								onLifts,
								onGlobal,
								completions,
								At(
									separable_trace_norm.RelativeNormTraceIsomorphism,
									b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
									b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
									b.TermAs[FieldOps[Complex]]("adic_field(E, V)"),
									b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
									b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, V)"),
									h,
									b.TermAs[Complex]("adic_map(E, W, z)")),
								At(local_field_extension.AdicNormDef, F, E, P, W, b.TermAs[Complex]("adic_map(E, W, z)")),
								At(local_field_extension.AdicNormDef, F, E, P, V, b.TermAs[Complex]("adic_map(E, V, z)"))),
						)
						residueDegree := b.Have(
							"the relative residue degree of W over P is positive",
							"0 < nf_rel_f(F, E, P, W)",
							By(
								primes,
								extension,
								prime,
								wAbove,
								At(relative_primes.RelativePrimeSplitting, F, E, P, W),
								At(number_field_places.FinitePlaceData, E, W),
								At(nat_order.MulPositive, b.TermAs[Nat]("nf_f(F, P)"), b.TermAs[Nat]("nf_rel_f(F, E, P, W)"))),
						)
						normOrders := b.Have(
							"the order of a local norm is the residue degree times the order",
							"adic_order(F, P, adic_norm(F, E, P, W, adic_map(E, W, z))) = "+
								"nf_rel_f(F, E, P, W) * adic_order(E, W, adic_map(E, W, z)) ∧ "+
								"adic_order(F, P, adic_norm(F, E, P, V, adic_map(E, V, z))) = "+
								"nf_rel_f(F, E, P, V) * adic_order(E, V, adic_map(E, V, z))",
							By(
								orders,
								extension,
								prime,
								wAbove,
								vAbove,
								At(LocalNormOrder, F, E, P, W, b.TermAs[Complex]("adic_map(E, W, z)")),
								At(LocalNormOrder, F, E, P, V, b.TermAs[Complex]("adic_map(E, V, z)"))),
						)
						signs := b.Have(
							"the residue degrees are nonnegative, the order of z at W positive and at V not",
							"int_of_num(0) < nf_rel_f(F, E, P, W) ∧ "+
								"0 < adic_order(E, W, adic_map(E, W, z)) ∧ "+
								"int_of_num(0) ≤ nf_rel_f(F, E, P, V) ∧ "+
								"adic_order(E, V, adic_map(E, V, z)) ≤ 0",
							ByArith(residueDegree, orders),
						)
						normSigns := b.Have(
							"so the norm at W has positive order and the norm at V does not",
							"0 < adic_order(F, P, adic_norm(F, E, P, W, adic_map(E, W, z))) ∧ "+
								"adic_order(F, P, adic_norm(F, E, P, V, adic_map(E, V, z))) ≤ 0",
							By(
								normOrders,
								signs,
								At(
									int_ring.MulPos,
									b.TermAs[Int]("nf_rel_f(F, E, P, W)"),
									b.TermAs[Int]("adic_order(E, W, adic_map(E, W, z))")),
								At(
									int_ring.LessEqMulLeft,
									b.TermAs[Int]("nf_rel_f(F, E, P, V)"),
									b.TermAs[Int]("adic_order(E, V, adic_map(E, V, z))"),
									b.TermAs[Int]("0")),
								At(int_ring.MulRightZero, b.TermAs[Int]("nf_rel_f(F, E, P, V)"))),
						)
						b.Show(
							"equal norms cannot have orders of different sign",
							ByArith(equalNorms, normSigns),
						)
					})
			})
		}),
})}
