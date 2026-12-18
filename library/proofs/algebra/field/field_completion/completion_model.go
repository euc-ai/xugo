// completion_model.go — the completion as a model of the valued field:
// the order on it is a valuation extending the order of F, F embeds by
// constant sequences, a class is in the ball of radius n once its
// sequence eventually is, and F is dense.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicClassValuation — the order of classes of Cauchy sequences that are not
// null obeys the valuation laws: read eventually, orders add under products
// and bound sums from below.
var AdicClassValuation = adicClassValuationThm{family.Add(registry.ProofEntry{
	Name: "AdicClassValuation",
	Key:  "prop_efc775af0169e434",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"b ∈ adic_cauchy(F, w)",
			"a ∉ adic_null(F, w)",
			"b ∉ adic_null(F, w)",
		},
		Conclusion: "adic_completion_order(F, " +
			"    w, " +
			"    adic_completion(F, w).mul(adic_class(F, w, a), adic_class(F, w, b))) = " +
			"adic_completion_order(F, w, adic_class(F, w, a)) + " +
			"adic_completion_order(F, w, adic_class(F, w, b)) ∧ " +
			"(adic_completion(F, w).add(adic_class(F, w, a), adic_class(F, w, b)) ≠ " +
			"    adic_completion(F, w).zero ⇒ " +
			"    COND(adic_completion_order(F, w, adic_class(F, w, a)) ≤ " +
			"        adic_completion_order(F, w, adic_class(F, w, b)), " +
			"        adic_completion_order(F, w, adic_class(F, w, a)), " +
			"        adic_completion_order(F, w, adic_class(F, w, b))) ≤ " +
			"    adic_completion_order(F, " +
			"        w, " +
			"        adic_completion(F, w).add(adic_class(F, w, a), adic_class(F, w, b)))) ∧ " +
			"(adic_completion_order(F, w, adic_class(F, w, a)) ≠ " +
			"    adic_completion_order(F, w, adic_class(F, w, b)) ⇒ " +
			"    adic_completion(F, w).add(adic_class(F, w, a), adic_class(F, w, b)) ≠ " +
			"    adic_completion(F, w).zero ∧ " +
			"    adic_completion_order(F, " +
			"        w, " +
			"        adic_completion(F, w).add(adic_class(F, w, a), adic_class(F, w, b))) = " +
			"    COND(adic_completion_order(F, w, adic_class(F, w, a)) ≤ " +
			"        adic_completion_order(F, w, adic_class(F, w, b)), " +
			"        adic_completion_order(F, w, adic_class(F, w, a)), " +
			"        adic_completion_order(F, w, adic_class(F, w, b))))",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a is Cauchy",
				"b is Cauchy",
				"a is not null",
				"b is not null")
			homomorphism := arg.Have(
				"taking classes is a ring homomorphism",
				"ring_homomorphism(«C», field_ring(adic_completion(F, w)), adic_class(F, w))",
				By(F, parts[0], AdicClassHomomorphism.Read(F).At(w)))
			classes := arg.Conjuncts(
				arg.Have(
					"the product and the sum of the classes are the classes of the termwise product and sum",
					"adic_completion(F, w).mul(adic_class(F, w, a), adic_class(F, w, b)) = "+
						"adic_class(F, w, λi:num. F.mul(a(i), b(i))) ∧ "+
						"adic_completion(F, w).add(adic_class(F, w, a), adic_class(F, w, b)) = "+
						"adic_class(F, w, λi:num. F.add(a(i), b(i)))",
					Derive(func(c *Argument) {
						termwise := c.Have(
							"products and sums of Cauchy sequences are termwise",
							"«C».mul(a, b) = (λi:num. F.mul(a(i), b(i))) ∧ "+
								"«C».add(a, b) = (λi:num. F.add(a(i), b(i))) ∧ "+
								"a ∈ «C».carrier ∧ "+
								"b ∈ «C».carrier",
							By(parts[1], parts[2], module_record.RestrictRingDef, AdicSequenceRingDef))
						c.Show(
							"taking classes keeps products and sums",
							By(
								termwise,
								At(ring_homomorphism.MapMul.Read(homomorphism), a, b),
								At(ring_homomorphism.MapAdd.Read(homomorphism), a, b),
								field.FieldRingDef))
					})),
				"the product of the classes is the class of the product",
				"the sum of the classes is the class of the sum")
			product := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(a(i), b(i))")
			sum := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.add(a(i), b(i))")
			arg.Show(
				"the laws for the classes of the termwise product and sum",
				classes[0].Rw(),
				classes[1].Rw(),
				Derive(func(c *Argument) {
					k, aEventual := c.UnpackAs[Int](
						GroupPremises(parts[0], parts[1], parts[3], AdicEventualOrder.Read(F).At(w, a)), "k")
					l, bEventual := c.UnpackAs[Int](
						GroupPremises(parts[0], parts[2], parts[4], AdicEventualOrder.Read(F).At(w, b)), "l")
					orders := c.Have(
						"the classes of a and b have orders k and l",
						"adic_completion_order(F, w, adic_class(F, w, a)) = k ∧ "+
							"adic_completion_order(F, w, adic_class(F, w, b)) = l",
						By(
							F,
							parts[0],
							parts[1],
							parts[2],
							aEventual,
							bEventual,
							AdicClassOrder.Read(F).At(w, a, k),
							AdicClassOrder.Read(F).At(w, b, l)))
					cauchy := c.Conjuncts(
						c.Have(
							"the termwise product and sum are Cauchy, and a and b lie in F termwise",
							"(λi:num. F.mul(a(i), b(i))) ∈ adic_cauchy(F, w) ∧ "+
								"(λi:num. F.add(a(i), b(i))) ∈ adic_cauchy(F, w) ∧ "+
								"(∀i:num. a(i) ∈ F.carrier) ∧ "+
								"(∀i:num. b(i) ∈ F.carrier)",
							BySets(
								F,
								parts[0],
								parts[1],
								parts[2],
								AdicCauchyProduct.Read(F).At(w, a, b),
								AdicCauchySum.Read(F).At(w, a, b),
								AdicCauchyDef)),
						"the product is Cauchy",
						"the sum is Cauchy",
						"a lies in F",
						"b lies in F")
					laws := c.Conjuncts(
						c.Have(
							"the eventual orders follow the valuation",
							"adic_eventual_order(F, w, λi:num. F.mul(a(i), b(i)), k + l) ∧ "+
								"(∀j:int. adic_eventual_order(F, w, λi:num. F.add(a(i), b(i)), j) ⇒ COND(k ≤ l, k, l) ≤ j) ∧ "+
								"(k ≠ l ⇒ adic_eventual_order(F, w, λi:num. F.add(a(i), b(i)), COND(k ≤ l, k, l)))",
							By(
								F,
								parts[0],
								cauchy[2],
								cauchy[3],
								aEventual,
								bEventual,
								AdicEventualOrderArith.Read(F).At(w, a, b, k, l))),
						"the products are eventually of order k + l",
						"an eventual order of the sums is at least min(k, l)",
						"for k ≠ l the sums are eventually of order min(k, l)")
					productOrder := c.Have(
						"the class of the product has order k + l",
						"adic_completion_order(F, w, adic_class(F, w, λi:num. F.mul(a(i), b(i)))) = k + l",
						By(F, parts[0], cauchy[0], laws[0], AdicClassOrder.Read(F).At(w, product, c.TermAs[Int]("k + l"))))
					lower := c.Have(
						"a nonzero class of the sum has order at least min(k, l)",
						Statement{
							Hypotheses: []string{"adic_class(F, w, λi:num. F.add(a(i), b(i))) ≠ adic_completion(F, w).zero"},
							Conclusion: "COND(k ≤ l, k, l) ≤ " +
								"adic_completion_order(F, w, adic_class(F, w, λi:num. F.add(a(i), b(i))))",
						},
						Derive(func(d *Argument) {
							nonzero := d.Assume()
							notNull := d.Have(
								"so the sum is not null",
								"(λi:num. F.add(a(i), b(i))) ∉ adic_null(F, w)",
								By(F, parts[0], cauchy[1], nonzero, AdicClassOntoKernel.Read(F).At(w)))
							j, sumOrder := d.UnpackAs[Int](
								GroupPremises(parts[0], cauchy[1], notNull, AdicEventualOrder.Read(F).At(w, sum)), "j")
							d.Show(
								"its order is the eventual order j of the sum, at least min(k, l)",
								By(Normalized, F, parts[0], cauchy[1], sumOrder, laws[1], AdicClassOrder.Read(F).At(w, sum, j)))
						}))
					exact := c.Have(
						"for k ≠ l the class of the sum is nonzero, of order min(k, l)",
						Statement{
							Hypotheses: []string{"k ≠ l"},
							Conclusion: "adic_class(F, w, λi:num. F.add(a(i), b(i))) ≠ adic_completion(F, w).zero ∧ " +
								"adic_completion_order(F, w, adic_class(F, w, λi:num. F.add(a(i), b(i)))) = COND(k ≤ l, k, l)",
						},
						Derive(func(d *Argument) {
							apart := d.Assume()
							eventual := d.Have(
								"the sums are eventually of order min(k, l)",
								"adic_eventual_order(F, w, λi:num. F.add(a(i), b(i)), COND(k ≤ l, k, l))",
								By(laws[2], apart))
							smaller := d.TermAs[Int]("COND(k ≤ l, k, l)")
							notNull := d.Have(
								"so the sum is not null, and its class has order min(k, l)",
								"(λi:num. F.add(a(i), b(i))) ∉ adic_null(F, w) ∧ "+
									"adic_completion_order(F, w, adic_class(F, w, λi:num. F.add(a(i), b(i)))) = COND(k ≤ l, k, l)",
								By(
									F,
									parts[0],
									cauchy[1],
									eventual,
									AdicEventualNotNull.Read(F).At(w, sum, smaller),
									AdicClassOrder.Read(F).At(w, sum, smaller)))
							d.Show(
								"a Cauchy sequence that is not null has a nonzero class",
								By(F, parts[0], cauchy[1], notNull, AdicClassOntoKernel.Read(F).At(w)))
						}))
					c.Show(
						"read at the orders k and l of the two classes",
						By(orders, productOrder, lower, exact))
				}))
		}),
})}

// AdicCompletionValuation — the order on the completion is a valuation: every
// nonzero point is the class of a Cauchy sequence that is not null.
var AdicCompletionValuation = adicCompletionValuationThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionValuation",
	Key:  "prop_720b9944c869786e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "valuation_order(field_ring(adic_completion(F, w)), adic_completion_order(F, w))",
	},
		func(arg *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			onto := arg.Conjuncts(
				GroupPremises(h, AdicClassOntoKernel.Read(F).At(w)),
				"every point of the completion is a class",
				"a class is zero exactly when its sequence is null")
			laws := arg.Have(
				"the valuation laws hold at any two nonzero points of the completion",
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ adic_completion(F, w).carrier",
						"y ∈ adic_completion(F, w).carrier",
						"x ≠ adic_completion(F, w).zero",
						"y ≠ adic_completion(F, w).zero",
					},
					Conclusion: "adic_completion_order(F, w, adic_completion(F, w).mul(x, y)) = " +
						"adic_completion_order(F, w, x) + adic_completion_order(F, w, y) ∧ " +
						"(adic_completion(F, w).add(x, y) ≠ adic_completion(F, w).zero ⇒ " +
						"    COND(adic_completion_order(F, w, x) ≤ adic_completion_order(F, w, y), " +
						"        adic_completion_order(F, w, x), " +
						"        adic_completion_order(F, w, y)) ≤ " +
						"    adic_completion_order(F, w, adic_completion(F, w).add(x, y))) ∧ " +
						"(adic_completion_order(F, w, x) ≠ adic_completion_order(F, w, y) ⇒ " +
						"    adic_completion(F, w).add(x, y) ≠ adic_completion(F, w).zero ∧ " +
						"    adic_completion_order(F, w, adic_completion(F, w).add(x, y)) = " +
						"    COND(adic_completion_order(F, w, x) ≤ adic_completion_order(F, w, y), " +
						"        adic_completion_order(F, w, x), " +
						"        adic_completion_order(F, w, y)))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Complex]("x")
					c.FixAs[Complex]("y")
					points := c.Conjuncts(
						c.Assume(),
						"x lies in the completion",
						"y lies in the completion",
						"x is not zero",
						"y is not zero")
					a, xClass := c.ObtainAs[Fun[Nat, Complex]](
						"x is the class of a Cauchy sequence a that is not null",
						"∃a:(num → complex). a ∈ adic_cauchy(F, w) ∧ a ∉ adic_null(F, w) ∧ adic_class(F, w, a) = x",
						By(onto[0], onto[1], points[0], points[2], set_basic.InImage))
					b, yClass := c.ObtainAs[Fun[Nat, Complex]](
						"y is the class of a Cauchy sequence b that is not null",
						"∃b:(num → complex). b ∈ adic_cauchy(F, w) ∧ b ∉ adic_null(F, w) ∧ adic_class(F, w, b) = y",
						By(onto[0], onto[1], points[1], points[3], set_basic.InImage))
					as := c.Conjuncts(
						xClass,
						"a is Cauchy",
						"a is not null",
						"x is the class of a")
					bs := c.Conjuncts(
						yClass,
						"b is Cauchy",
						"b is not null",
						"y is the class of b")
					c.Show(
						"the laws for the classes of a and b",
						By(F, h, as[0], bs[0], as[1], bs[1], as[2], bs[2], AdicClassValuation.Read(F).At(w, a, b)))
				}))
			arg.Show(
				"the valuation laws on the completion",
				By(laws, valuation_order.ValuationOrderDef, field.FieldRingDef))
		}),
})}

// AdicCompletionExtends — on F the order of the completion is w: the class of
// a constant sequence has its constant order.
var AdicCompletionExtends = adicCompletionExtendsThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionExtends",
	Key:  "prop_84c67141a202c3f9",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀x:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"x ∈ F.carrier",
			"x ≠ F.zero",
		},
		Conclusion: "adic_completion_order(F, w, adic_completion_map(F, w, x)) = w(x)",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], x *Expr[Complex], h Fact) {
			parts := a.Conjuncts(
				h,
				"w is an order",
				"x lies in F",
				"x is not zero")
			ops := a.TermAs[FieldOps[Complex]]("F")
			constant := a.Have(
				"the constant sequence x is Cauchy, nonzero and of order w(x) throughout",
				"(λi:num. x) ∈ adic_cauchy(F, w) ∧ adic_eventual_order(F, w, λi:num. x, w(x))",
				Simp(Fwd(AdicEventualOrderDef)),
				By(F, parts[1], parts[2], AdicCauchyConstant.At(ops, w, x)))
			a.Show(
				"the image of x is the class of the constant sequence x, of order w(x)",
				Simp(Fwd(AdicCompletionMapDef)),
				By(
					F,
					parts[0],
					constant,
					AdicClassOrder.Read(F).At(w, a.TermAs[Fun[Nat, Complex]]("λi:num. x"), a.TermAs[Int]("w(x)"))))
		}),
})}

// AdicCompletionMapHomomorphism — F embeds into its completion by a ring
// homomorphism: constant sequences, then classes.
var AdicCompletionMapHomomorphism = adicCompletionMapHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionMapHomomorphism",
	Key:  "prop_c94ddbead2c39114",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "ring_homomorphism(field_ring(F), " +
			"    field_ring(adic_completion(F, w)), " +
			"    adic_completion_map(F, w))",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			constants := a.Have(
				"constant sequences embed F in the ring of Cauchy sequences",
				"ring_homomorphism(field_ring(F), «C», λx:complex. λi:num. x)",
				Simp(Fwd(ring_homomorphism.RingHomomorphism)),
				By(field.RingOn.Read(F), h, AdicCauchyRing.Read(F).At(w), At(AdicCauchyConstant.Read(F), w)))
			classes := a.Have(
				"taking classes is a ring homomorphism",
				"ring_homomorphism(«C», field_ring(adic_completion(F, w)), adic_class(F, w))",
				By(F, h, AdicClassHomomorphism.Read(F).At(w)))
			embedding := a.Have(
				"the embedding takes x to the class of the constant sequence x",
				"adic_completion_map(F, w) = λx:complex. adic_class(F, w, λi:num. x)",
				Funext(),
				a.ForEach(func(x *Expr[Complex]) Action {
					return By(AdicCompletionMapDef)
				}))
			a.Show(
				"the composite of the two",
				embedding.Rw(),
				By(
					constants,
					classes,
					At(
						ring_homomorphism.RingHomCompose.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Nat, Complex]](), TypeBinder.BindC[Complex]()),
						a.TermAs[RingOps[Complex]]("field_ring(F)"),
						a.TermAs[RingOps[Fun[Nat, Complex]]]("«C»"),
						a.TermAs[RingOps[Complex]]("field_ring(adic_completion(F, w))"),
						a.TermAs[Fun2[Complex, Nat, Complex]]("λx:complex. λi:num. x"),
						a.TermAs[Fun[Fun[Nat, Complex], Complex]]("adic_class(F, w)"))))
		}),
})}

// AdicClassBall — the class of a Cauchy sequence eventually in the ball of
// radius n lies in the ball of radius n of the completion.
var AdicClassBall = adicClassBallThm{family.Add(registry.ProofEntry{
	Name: "AdicClassBall",
	Key:  "prop_f87545824cff31fa",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀d:(num → complex). ∀n:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"d ∈ adic_cauchy(F, w)",
			"∃m:num. ∀i:num. m ≤ i ⇒ d(i) ∈ adic_ball(F, w, n)",
		},
		Conclusion: "adic_class(F, w, d) ∈ " +
			"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			d *Arrow[Nat, Complex],
			n *Expr[Nat],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"w is an order",
				"d is Cauchy",
				"d is eventually in the ball of radius n")
			_, inBall := a.UnpackAs[Nat](parts[2], "m₁")
			onto := a.Conjuncts(
				GroupPremises(parts[0], AdicClassOntoKernel.Read(F).At(w)),
				"every point of the completion is a class",
				"a class is zero exactly when its sequence is null")
			point := a.Have(
				"the class of d is a point of the completion",
				"adic_class(F, w, d) ∈ adic_completion(F, w).carrier",
				By(onto[0], parts[1], set_basic.InImage))
			a.Cases(a.TermAs[Bool]("d ∈ adic_null(F, w)"))
			a.When(
				"d is null, so its class is zero",
				func(b *Argument, null Fact) {
					b.Show(
						"zero lies in every ball",
						Simp(Fwd(AdicBallDef)),
						By(onto[1], parts[1], null, point))
				})
			a.Otherwise(
				"d is not null, so eventually nonzero of one order k",
				func(b *Argument, notNull Fact) {
					k, ordered := b.UnpackAs[Int](
						GroupPremises(parts[0], parts[1], notNull, AdicEventualOrder.Read(F).At(w, d)), "k")
					_, order := b.UnpackAs[Nat](b.Unfolded(ordered, AdicEventualOrderDef), "m₂")
					late := b.TermAs[Nat]("m₁ + m₂")
					past := b.Have(
						"m₁ + m₂ is past m₁ and m₂",
						"m₁ ≤ m₁ + m₂ ∧ m₂ ≤ m₁ + m₂",
						ByArith())
					there := b.Conjuncts(
						b.Have(
							"there d lies in the ball, nonzero of order k",
							"d(m₁ + m₂) ∈ adic_ball(F, w, n) ∧ d(m₁ + m₂) ≠ F.zero ∧ w(d(m₁ + m₂)) = k",
							By(inBall.At(late), order.At(late), past)),
						"d(m₁ + m₂) lies in the ball",
						"d(m₁ + m₂) is not zero",
						"d(m₁ + m₂) has order k")
					small := b.Conjuncts(
						b.Unfolded(there[0], AdicBallDef),
						"d(m₁ + m₂) lies in F",
						"d(m₁ + m₂) is zero or of order at least n")
					classOrder := b.Have(
						"the class of d has order k",
						"adic_completion_order(F, w, adic_class(F, w, d)) = k",
						By(F, parts[0], parts[1], ordered, AdicClassOrder.Read(F).At(w, d, k)))
					bound := b.Have(
						"k is at least n",
						"&n ≤ k",
						ByArith(small[1], there[1], there[2]))
					b.Show(
						"its order k is at least n",
						Simp(Fwd(AdicBallDef)),
						By(point, classOrder, bound))
				})
		}),
})}

// AdicCompletionDense — F is dense in its completion: a class is within the
// ball of radius n of the image of a term past the Cauchy modulus at n.
var AdicCompletionDense = adicCompletionDenseThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionDense",
	Key:  "prop_2102acc46cc040e6",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "C", Text: "restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"},
		},
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀y:complex. ∀n:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"y ∈ adic_completion(F, w).carrier",
		},
		Conclusion: "∃x:complex. " +
			"    x ∈ F.carrier ∧ " +
			"    adic_completion(F, w).sub(y, adic_completion_map(F, w, x)) ∈ " +
			"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			y *Expr[Complex],
			n *Expr[Nat],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"y lies in the completion")
			ops := arg.TermAs[FieldOps[Complex]]("F")
			onto := arg.Have(
				"every point of the completion is a class",
				"image(adic_class(F, w), adic_cauchy(F, w)) = adic_completion(F, w).carrier",
				By(F, parts[0], AdicClassOntoKernel.Read(F).At(w)))
			a, representative := arg.ObtainAs[Fun[Nat, Complex]](
				"y is the class of a Cauchy sequence a",
				"∃a:(num → complex). a ∈ adic_cauchy(F, w) ∧ adic_class(F, w, a) = y",
				By(onto, parts[1], set_basic.InImage))
			as := arg.Conjuncts(
				representative,
				"a is Cauchy",
				"y is the class of a")
			terms := cauchyParts(arg, as[0])
			m, near := arg.UnpackAs[Nat](terms[1].At(n), "m")
			x := arg.TermAs[Complex]("a(m)")
			constant := arg.TermAs[Fun[Nat, Complex]]("λi:num. a(m)")
			arg.Take(x)
			embedded := arg.Have(
				"the constant sequence a(m) is Cauchy, and its class is the image of a(m)",
				"(λi:num. a(m)) ∈ adic_cauchy(F, w) ∧ "+
					"a(m) ∈ F.carrier ∧ "+
					"adic_completion_map(F, w, a(m)) = adic_class(F, w, λi:num. a(m))",
				By(F, terms[0].At(m), AdicCauchyConstant.At(ops, w, x), AdicCompletionMapDef.At(ops, w, x)))
			homomorphism := arg.Conjuncts(
				arg.Have(
					"taking classes is a ring homomorphism, and a − a(m) is the termwise difference",
					"ring_homomorphism(«C», field_ring(adic_completion(F, w)), adic_class(F, w)) ∧ "+
						"«C».sub(a, λi:num. a(m)) = (λi:num. F.sub(a(i), a(m))) ∧ "+
						"a ∈ «C».carrier ∧ "+
						"(λi:num. a(m)) ∈ «C».carrier",
					By(
						F,
						parts[0],
						as[0],
						embedded,
						AdicClassHomomorphism.Read(F).At(w),
						module_record.RestrictRingDef,
						AdicSequenceRingDef)),
				"taking classes is a ring homomorphism",
				"a − a(m) is the termwise difference",
				"a is a Cauchy sequence",
				"the constant a(m) is a Cauchy sequence")
			difference := arg.Conjuncts(
				arg.Have(
					"y minus the image of a(m) is the class of a − a(m), a Cauchy sequence",
					"adic_completion(F, w).sub(y, adic_completion_map(F, w, a(m))) = "+
						"adic_class(F, w, λi:num. F.sub(a(i), a(m))) ∧ "+
						"(λi:num. F.sub(a(i), a(m))) ∈ adic_cauchy(F, w)",
					By(
						homomorphism[1],
						as[1],
						embedded,
						homomorphism[2],
						At(ring_homomorphism.MapSub.Read(homomorphism[0]), a, constant),
						At(comm_ring.SubIn.Read(ring_homomorphism.Source.Read(homomorphism[0])), a, constant),
						field.FieldRingDef)),
				"the difference is a class",
				"a − a(m) is Cauchy")
			eventually := arg.Have(
				"past m, a(i) − a(m) lies in the ball of radius n",
				"∃l:num. ∀i:num. l ≤ i ⇒ F.sub(a(i), a(m)) ∈ adic_ball(F, w, n)",
				Derive(func(b *Argument) {
					b.Take(m)
					i := b.FixAs[Nat]("i")
					late := b.Assume()
					b.Show(
						"both i and m are past the modulus m",
						By(near.At(i, m), late, nat_order.LessEqRefl))
				}))
			arg.Show(
				"a(m) lies in F, and the difference is the class of a sequence eventually in the ball",
				By(
					F,
					parts[0],
					difference[0],
					difference[1],
					eventually,
					embedded,
					AdicClassBall.Read(F).At(w, arg.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(a(i), a(m))"), n)))
		}),
})}
