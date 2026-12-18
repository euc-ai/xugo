// completion_class.go — the class map from the Cauchy sequences onto the
// completion: a ring homomorphism onto it whose kernel is the null
// sequences, and the order of a class, the eventual order of any of its
// representatives.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicClassHomomorphism — taking classes is a ring homomorphism from the
// Cauchy sequences to the completion: the projection onto the quotient
// followed by the transport into ℂ.
var AdicClassHomomorphism = adicClassHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicClassHomomorphism",
	Key:  "prop_f7205a6abb804c4f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
			{Name: "Q", Text: "ideal_quotient_field(«C», adic_null(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "ring_homomorphism(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), " +
			"    field_ring(adic_completion(F, w)), " +
			"    adic_class(F, w))",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			null := a.TermAs[Set[Fun[Nat, Complex]]]("adic_null(F, w)")
			cauchy := a.Conjuncts(
				a.Have(
					"the Cauchy sequences form a ring, and the null sequences a maximal ideal of it",
					"comm_ring_on(«C») ∧ maximal_ideal(«C», adic_null(F, w)) ∧ ring_ideal(«C», adic_null(F, w))",
					By(F, h, AdicCauchyRing.Read(F).At(w), AdicNullMaximal.Read(F).At(w), AdicNullIdeal.Read(F).At(w))),
				"the Cauchy sequences form a ring",
				"the null sequences are a maximal ideal",
				"the null sequences are an ideal")
			quotient := a.Conjuncts(
				a.Have(
					"the quotient is a field, on whose points the coset code is injective",
					"field_on(«Q») ∧ injective_on(«Q».carrier, adic_coset_code)",
					By(
						cauchy[1],
						cauchy[2],
						At(quotient_ring.QuotientFieldOn.Read(cauchy[0]), null),
						At(quotient_ring.IdealCosetsPartition.Read(cauchy[0]), null),
						AdicCosetCodeInjective.At(a.TermAs[Set[Set[Fun[Nat, Complex]]]](
							"left_cosets(«C».add, «C».carrier, adic_null(F, w))")),
						quotient_ring.IdealQuotientFieldDef)),
				"the quotient is a field",
				"the coset code is injective on it")
			homomorphisms := a.Have(
				"the projection onto the quotient and the code into ℂ are ring homomorphisms",
				"ring_homomorphism(«C», "+
					"    ideal_quotient_ring(«C», adic_null(F, w)), "+
					"    ideal_quotient_projection(«C», adic_null(F, w))) ∧ "+
					"ring_homomorphism(field_ring(«Q»), "+
					"    field_ring(transport_field(adic_coset_code, «Q»)), "+
					"    adic_coset_code)",
				By(
					cauchy[2],
					quotient[1],
					At(quotient_ring.ProjectionHomomorphism.Read(cauchy[0]), null),
					At(
						ring_transport.TransportFieldHomomorphism.Read(quotient[0]),
						a.TermAs[Fun[Set[Fun[Nat, Complex]], Complex]]("adic_coset_code"))))
			composite := a.Have(
				"taking classes is the projection followed by the code",
				"adic_class(F, w) = "+
					"λa:(num → complex). adic_coset_code(ideal_quotient_projection(«C», adic_null(F, w), a))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Complex]]("a")
					b.Show(
						"both sides unfold to one coset",
						Simp(Fwd(AdicClassDef), Fwd(quotient_ring.IdealQuotientProjectionDef), Fwd(AdicSequenceRingDef)),
						Refl())
				}))
			a.Show(
				"a composite of ring homomorphisms",
				Simp(Fwd(AdicCompletionDef)),
				By(
					homomorphisms,
					composite,
					quotient_ring.IdealQuotientFieldRing,
					ring_homomorphism.RingHomCompose))
		}),
})}

// AdicClassOntoKernel — every point of the completion is a class, and a class
// is zero exactly when its sequence is null.
var AdicClassOntoKernel = adicClassOntoKernelThm{family.Add(registry.ProofEntry{
	Name: "AdicClassOntoKernel",
	Key:  "prop_858dca544b2cbf36",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
			{Name: "Q", Text: "ideal_quotient_field(«C», adic_null(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "image(adic_class(F, w), adic_cauchy(F, w)) = adic_completion(F, w).carrier ∧ " +
			"(∀a:(num → complex). " +
			"    a ∈ adic_cauchy(F, w) ⇒ " +
			"    (adic_class(F, w, a) = adic_completion(F, w).zero ⇔ a ∈ adic_null(F, w)))",
	},
		func(arg *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			null := arg.TermAs[Set[Fun[Nat, Complex]]]("adic_null(F, w)")
			cauchy := arg.Conjuncts(
				arg.Have(
					"the Cauchy sequences form a ring, and the null sequences an ideal of it",
					"comm_ring_on(«C») ∧ ring_ideal(«C», adic_null(F, w))",
					By(F, h, AdicCauchyRing.Read(F).At(w), AdicNullIdeal.Read(F).At(w))),
				"the Cauchy sequences form a ring",
				"the null sequences are an ideal")
			code := arg.Have(
				"the coset code is injective on the points of the quotient",
				"injective_on(«Q».carrier, adic_coset_code)",
				By(
					cauchy[1],
					At(quotient_ring.IdealCosetsPartition.Read(cauchy[0]), null),
					AdicCosetCodeInjective.At(arg.TermAs[Set[Set[Fun[Nat, Complex]]]](
						"left_cosets(«C».add, «C».carrier, adic_null(F, w))")),
					quotient_ring.IdealQuotientFieldDef))
			onto := arg.Have(
				"the projection maps the Cauchy sequences onto the quotient",
				"image(ideal_quotient_projection(«C», adic_null(F, w)), «C».carrier) = «Q».carrier",
				By(
					cauchy[1],
					At(quotient_ring.IdealQuotientProjection.Read(cauchy[0]), null),
					quotient_ring.IdealQuotientFieldDef,
					quotient_ring.IdealQuotientRingDef))
			classes := arg.Have(
				"the class of a is the code of its coset",
				"∀a:(num → complex). "+
					"    adic_class(F, w, a) = adic_coset_code(ideal_quotient_projection(«C», adic_null(F, w), a))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Complex]]("a")
					b.Show(
						"both sides unfold to one coset",
						Simp(Fwd(AdicClassDef), Fwd(quotient_ring.IdealQuotientProjectionDef), Fwd(AdicSequenceRingDef)),
						Refl())
				}))
			completion := arg.Have(
				"the completion is the code's image of the quotient, its zero the code of the null sequences",
				"adic_completion(F, w).carrier = image(adic_coset_code, «Q».carrier) ∧ "+
					"adic_completion(F, w).zero = adic_coset_code(adic_null(F, w))",
				By(AdicCompletionDef, ring_transport.TransportFieldDef, quotient_ring.IdealQuotientFieldDef))
			image := arg.Have(
				"the classes of the Cauchy sequences are the code's image of their cosets",
				"image(adic_class(F, w), adic_cauchy(F, w)) = "+
					"image(adic_coset_code, image(ideal_quotient_projection(«C», adic_null(F, w)), «C».carrier))",
				Derive(func(b *Argument) {
					composite := b.Have(
						"taking classes is the code after the projection",
						"adic_class(F, w) = adic_coset_code ∘ ideal_quotient_projection(«C», adic_null(F, w))",
						Funext(),
						b.ForEach(func(x *Expr[Fun[Nat, Complex]]) Action {
							return By(classes, functions.ComposeApply)
						}))
					b.Show(
						"images compose, and the ring of Cauchy sequences is carried by them",
						composite.Rw(),
						Simp(Fwd(set_image.ImageCompose), Fwd(module_record.RestrictRingDef)),
						Refl())
				}))
			arg.Show(
				"the classes fill the completion, and the zero class is the null sequences",
				SplitConj(
					Case(
						"every point of the completion is a class",
						By(image, onto, completion)),
					Case(
						"a class is zero exactly when its sequence is null",
						Derive(func(b *Argument) {
							a := b.FixAs[Fun[Nat, Complex]]("a")
							inC := b.Have(
								"a lies in the ring of Cauchy sequences",
								"a ∈ «C».carrier",
								By(b.Assume(), module_record.RestrictRingDef))
							cosets := b.Have(
								"the coset of a and the null sequences are points of the quotient",
								"ideal_quotient_projection(«C», adic_null(F, w), a) ∈ «Q».carrier ∧ adic_null(F, w) ∈ «Q».carrier",
								Derive(func(c *Argument) {
									zero := c.Have(
										"the null sequences are the coset of zero",
										"adic_null(F, w) = ideal_quotient_projection(«C», adic_null(F, w), «C».zero) ∧ "+
											"«C».zero ∈ «C».carrier",
										Derive(func(d *Argument) {
											zeroIn := d.Have(
												"zero is a null Cauchy sequence",
												"«C».zero ∈ adic_null(F, w) ∧ «C».zero ∈ «C».carrier",
												By(comm_ring.ZeroIn.Read(cauchy[0]), d.Unfolded(cauchy[1], ring_ideal.RingIdealDef)))
											d.Show(
												"a coset is the ideal exactly at its members",
												Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
												By(
													cauchy[1],
													zeroIn,
													At(
														quotient_ring.CosetEqIdealIff.Read(cauchy[0]),
														null,
														d.TermAs[Fun[Nat, Complex]]("«C».zero"))))
										}))
									c.Show(
										"both are cosets of points of the ring",
										By(onto, inC, zero, set_basic.InImage))
								}))
							kernel := b.Have(
								"the coset of a is the null sequences exactly when a is null",
								"ideal_quotient_projection(«C», adic_null(F, w), a) = adic_null(F, w) ⇔ a ∈ adic_null(F, w)",
								By(
									inC,
									cauchy[1],
									At(quotient_ring.CosetEqIdealIff.Read(cauchy[0]), null, a),
									At(
										quotient_ring.IdealQuotientProjectionDef.Inst[Fun[Nat, Complex]](),
										b.TermAs[RingOps[Fun[Nat, Complex]]]("«C»"),
										null,
										a)))
							injective := b.Have(
								"the code is injective, so it agrees at the two cosets exactly when they are equal",
								"adic_coset_code(ideal_quotient_projection(«C», adic_null(F, w), a)) = "+
									"adic_coset_code(adic_null(F, w)) ⇔ "+
									"ideal_quotient_projection(«C», adic_null(F, w), a) = adic_null(F, w)",
								Derive(func(c *Argument) {
									coset := c.TermAs[Set[Fun[Nat, Complex]]]("ideal_quotient_projection(«C», adic_null(F, w), a)")
									one := c.Unfolded(code, functions.InjectiveOnDef)
									c.Iff()
									c.Forward(
										"equal codes come from equal cosets",
										func(d *Argument, equal Fact) {
											d.Show(
												"both cosets are points of the quotient",
												By(one.At(coset, null), cosets, equal))
										})
									c.Backward(
										"equal cosets have equal codes",
										func(d *Argument, equal Fact) {
											d.Show(
												"rewrite the one coset as the other",
												By(equal))
										})
								}))
							b.Show(
								"the class of a is the code of its coset, and zero is the code of the null sequences",
								By(classes.At(a), completion, injective, kernel))
						}))))
		}),
})}

// AdicLimitOrderEq — a sequence eventually nonzero and of order k has eventual order k.
var AdicLimitOrderEq = adicLimitOrderEqThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitOrderEq",
	Key:  "prop_5d98e72254a0f49b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(complex). ∀w:(complex → int). ∀a:(num → complex). ∀k:int.",
		Hypotheses: []string{
			"adic_eventual_order(F, w, a, k)",
		},
		Conclusion: "adic_limit_order(F, w, a) = k",
	},
		func(
			arg *Argument,
			F *Expr[FieldOps[Complex]],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			k *Expr[Int],
			eventual Fact,
		) {
			_, order := arg.UnpackAs[Nat](arg.Unfolded(eventual, AdicEventualOrderDef), "m")
			attained := arg.Have(
				"a is eventually of its eventual order",
				"adic_eventual_order(F, w, a, adic_limit_order(F, w, a))",
				By(HilbertDenoted, eventual, AdicLimitOrderDef.At(F, w, a)))
			_, limit := arg.UnpackAs[Nat](arg.Unfolded(attained, AdicEventualOrderDef), "l")
			past := arg.Have(
				"m + l is past both",
				"m ≤ m + l ∧ l ≤ m + l",
				ByArith())
			late := arg.TermAs[Nat]("m + l")
			arg.Show(
				"w(a(m + l)) is both k and the eventual order",
				By(order.At(late), limit.At(late), past))
		}),
})}

// AdicNullDifferenceOrder — a sequence differing from one eventually of order
// k by a null sequence is eventually of order k as well: the difference is
// eventually of larger order.
var AdicNullDifferenceOrder = adicNullDifferenceOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicNullDifferenceOrder",
	Key:  "prop_7c5f73bc70e4710e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex). ∀k:int.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"∀i:num. b(i) ∈ F.carrier",
			"(λi:num. F.sub(b(i), a(i))) ∈ adic_null(F, w)",
			"adic_eventual_order(F, w, a, k)",
		},
		Conclusion: "adic_eventual_order(F, w, b, k)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			k *Expr[Int],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"b lies in F",
				"b − a is null",
				"a is eventually nonzero, of order k")
			differences := NullParts(arg, parts[3])
			_, aOrder := arg.UnpackAs[Nat](arg.Unfolded(parts[4], AdicEventualOrderDef), "m₁")
			arg.Do(Unfold(AdicEventualOrderDef))
			_, near := arg.UnpackAs[Nat](differences[1].At(arg.TermAs[Nat]("num_of_int(abs(k)) + 1")), "m₂")
			bound := arg.Have(
				"k is below |k| + 1",
				"k < &(num_of_int(abs(k)) + 1)",
				ByArith(int_embed.NumOfIntSection.At(arg.TermAs[Int]("abs(k)"))))
			arg.Take(arg.TermAs[Nat]("m₁ + m₂"))
			i := arg.FixAs[Nat]("i")
			late := arg.Assume()
			past := arg.Have(
				"i is past m₁ and m₂",
				"m₁ ≤ i ∧ m₂ ≤ i",
				ByArith(late))
			small := arg.Conjuncts(
				arg.Unfolded(
					arg.Have(
						"b(i) − a(i) lies in the ball of radius |k| + 1",
						"F.sub(b(i), a(i)) ∈ adic_ball(F, w, num_of_int(abs(k)) + 1)",
						By(near.At(i), past)),
					AdicBallDef),
				"b(i) − a(i) lies in F",
				"b(i) − a(i) is zero or of order at least |k| + 1")
			aAt := arg.Have(
				"a(i) is nonzero, of order k",
				"a(i) ≠ F.zero ∧ w(a(i)) = k",
				By(aOrder.At(i), past))
			larger := arg.Have(
				"b(i) − a(i) is zero or of order above w(a(i)) = k",
				"F.sub(b(i), a(i)) = F.zero ∨ w(a(i)) < w(F.sub(b(i), a(i)))",
				small[1].SplitDisj(
					LeftHolds(
						"b(i) − a(i) is zero",
						Given(func(c *Argument, zero Fact) {
							c.Show(
								"the first alternative",
								By(zero))
						})),
					RightHolds(
						"b(i) − a(i) has order at least |k| + 1",
						Given(func(c *Argument, large Fact) {
							c.Show(
								"w(a(i)) = k < |k| + 1 ≤ w(b(i) − a(i))",
								ByArith(aAt, bound, large))
						}))))
			split := arg.Have(
				"b(i) is a(i) plus the difference",
				"b(i) = F.add(a(i), F.sub(b(i), a(i)))",
				ByArith(F, parts[1].At(i), parts[2].At(i)))
			ai := arg.MemberOf[on.F](a.Apply(i), parts[1].At(i))
			difference := arg.MemberOf[on.F](arg.TermAs[Complex]("F.sub(b(i), a(i))"), small[0])
			arg.Show(
				"adding a term of larger order keeps a(i) nonzero and its order",
				By(F, parts[0], split, aAt, larger, valuation_order.OrderSumStrict.Read(F).At(w, ai, difference)))
		}),
})}

// AdicClassOrder — the class of a Cauchy sequence eventually of order k has
// order k: the representative chosen for the class differs from the sequence
// by a null sequence.
var AdicClassOrder = adicClassOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicClassOrder",
	Key:  "prop_22c69659659481cc",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀k:int.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"adic_eventual_order(F, w, a, k)",
		},
		Conclusion: "adic_completion_order(F, w, adic_class(F, w, a)) = k",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			k *Expr[Int],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a is Cauchy",
				"a is eventually nonzero, of order k")
			ops := arg.TermAs[FieldOps[Complex]]("F")
			arg.Show(
				"the order of the class is the eventual order of the representative chosen for it, which is k",
				Simp(Fwd(AdicCompletionOrderDef)),
				Derive(func(c *Argument) {
					chosen := c.Have(
						"the representative chosen for the class of a is a Cauchy sequence of that class",
						"(εc:(num → complex). c ∈ adic_cauchy(F, w) ∧ adic_class(F, w, c) = adic_class(F, w, a)) ∈ "+
							"adic_cauchy(F, w) ∧ "+
							"adic_class(F, "+
							"    w, "+
							"    εc:(num → complex). c ∈ adic_cauchy(F, w) ∧ adic_class(F, w, c) = adic_class(F, w, a)) = "+
							"adic_class(F, w, a)",
						By(HilbertDenoted, parts[1]))
					b, _ := c.LetAs[Fun[Nat, Complex]](
						"b",
						"εc:(num → complex). c ∈ adic_cauchy(F, w) ∧ adic_class(F, w, c) = adic_class(F, w, a)")
					representative := c.Conjuncts(
						chosen,
						"b is Cauchy",
						"b has the class of a")
					homomorphism := c.Have(
						"taking classes is a ring homomorphism",
						"ring_homomorphism(«C», field_ring(adic_completion(F, w)), adic_class(F, w))",
						By(F, parts[0], AdicClassHomomorphism.Read(F).At(w)))
					difference := c.Have(
						"b − a in the ring of Cauchy sequences is the termwise difference",
						"«C».sub(b, a) = (λi:num. F.sub(b(i), a(i))) ∧ b ∈ «C».carrier ∧ a ∈ «C».carrier",
						By(representative[0], parts[1], module_record.RestrictRingDef, AdicSequenceRingDef))
					zero := c.Have(
						"the class of b − a is zero, and b − a is Cauchy",
						"adic_class(F, w, λi:num. F.sub(b(i), a(i))) = adic_completion(F, w).zero ∧ "+
							"(λi:num. F.sub(b(i), a(i))) ∈ adic_cauchy(F, w)",
						Derive(func(d *Argument) {
							mapped := d.Have(
								"the class of b − a is the difference of the classes",
								"adic_class(F, w, «C».sub(b, a)) = "+
									"field_ring(adic_completion(F, w)).sub(adic_class(F, w, b), adic_class(F, w, a)) ∧ "+
									"«C».sub(b, a) ∈ «C».carrier ∧ "+
									"adic_class(F, w, a) ∈ field_ring(adic_completion(F, w)).carrier",
								By(
									difference,
									At(ring_homomorphism.MapSub.Read(homomorphism), b, a),
									At(comm_ring.SubIn.Read(ring_homomorphism.Source.Read(homomorphism)), b, a),
									At(ring_homomorphism.MapIn.Read(homomorphism), a)))
							same := d.Have(
								"the classes of b and a are equal, so their difference is zero",
								"field_ring(adic_completion(F, w)).sub(adic_class(F, w, a), adic_class(F, w, a)) = "+
									"field_ring(adic_completion(F, w)).zero",
								By(
									mapped,
									At(
										comm_ring.SubEqZeroIffOn.Read(ring_homomorphism.Target.Read(homomorphism)),
										d.TermAs[Complex]("adic_class(F, w, a)"),
										d.TermAs[Complex]("adic_class(F, w, a)"))))
							d.Show(
								"read in the completion and in the sequences",
								By(representative[1], same, mapped, difference, field.FieldRingDef, module_record.RestrictRingDef))
						}))
					null := c.Have(
						"b − a is null",
						"(λi:num. F.sub(b(i), a(i))) ∈ adic_null(F, w)",
						By(F, parts[0], zero, AdicClassOntoKernel.Read(F).At(w)))
					terms := c.Have(
						"a and b lie in F termwise",
						"(∀i:num. a(i) ∈ F.carrier) ∧ (∀i:num. b(i) ∈ F.carrier)",
						BySets(parts[1], representative[0], AdicCauchyDef))
					c.Show(
						"b is eventually of order k too, so its eventual order is k",
						By(
							F,
							parts[0],
							terms,
							null,
							parts[2],
							AdicNullDifferenceOrder.Read(F).At(w, a, b, k),
							AdicLimitOrderEq.At(ops, w, b, k)))
				}))
		}),
})}
