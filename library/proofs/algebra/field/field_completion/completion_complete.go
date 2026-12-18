// completion_complete.go — the completion is complete: a Cauchy sequence of
// the completion is approximated, term by term, by images of elements of
// F; those elements form a Cauchy sequence of F, and its class is the limit.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicBallMono — the balls about zero shrink as the radius grows.
var AdicBallMono = adicBallMonoThm{family.Add(registry.ProofEntry{
	Name: "AdicBallMono",
	Key:  "prop_b3d30ca03be494d4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀w:(A → int). ∀m n:num. ∀x:A.",
		Hypotheses: []string{
			"m ≤ n",
			"x ∈ adic_ball(F, w, n)",
		},
		Conclusion: "x ∈ adic_ball(F, w, m)",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			w *Arrow[A, Int],
			m, n *Expr[Nat],
			x *Expr[A],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"the radius m is at most n",
				"x lies in the ball of radius n")
			inBall := a.Conjuncts(
				a.Unfolded(parts[1], AdicBallDef),
				"x lies in F",
				"x is zero or of order at least n")
			a.Show(
				"x is zero or of order at least n ≥ m",
				Simp(Fwd(AdicBallDef)),
				ByArith(parts[0], inBall[0], inBall[1]))
		}),
})}

// AdicMapBall — an element of F whose image lies in the ball of radius n of
// the completion lies in the ball of radius n of F: the embedding is
// injective and keeps orders.
var AdicMapBall = adicMapBallThm{family.Add(registry.ProofEntry{
	Name: "AdicMapBall",
	Key:  "prop_8acf71a8d1716185",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀d:complex. ∀n:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"d ∈ F.carrier",
			"adic_completion_map(F, w, d) ∈ adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
		},
		Conclusion: "d ∈ adic_ball(F, w, n)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			d *Expr[Complex],
			n *Expr[Nat],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"w is an order",
				"d lies in F",
				"the image of d lies in the ball of radius n")
			completion := a.Conjuncts(
				a.Have(
					"the completion is a field, into which F embeds by a ring homomorphism",
					"field_on(adic_completion(F, w)) ∧ "+
						"ring_homomorphism(field_ring(F), field_ring(adic_completion(F, w)), adic_completion_map(F, w))",
					By(F, parts[0], AdicCompletionFieldOn.Read(F).At(w), AdicCompletionMapHomomorphism.Read(F).At(w))),
				"the completion is a field",
				"the embedding is a ring homomorphism")
			a.Cases(a.TermAs[Bool]("d = F.zero"))
			a.When(
				"d is zero, which lies in every ball",
				func(b *Argument, zero Fact) {
					b.Show(
						"0 lies in F",
						Simp(Fwd(AdicBallDef)),
						By(F, zero, parts[1]))
				})
			a.Otherwise(
				"d is not zero",
				func(b *Argument, nonzero Fact) {
					image := b.Have(
						"the embedding is injective, so the image of d is not zero",
						"adic_completion_map(F, w, d) ≠ adic_completion(F, w).zero",
						By(
							F,
							completion[0],
							nonzero,
							parts[1],
							At(ring_homomorphism.ZeroIffImageZero.Read(completion[1]), d),
							At(
								ring_homomorphism.FieldHomomorphismInjective.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								b.TermAs[FieldOps[Complex]]("F"),
								b.TermAs[FieldOps[Complex]]("adic_completion(F, w)"),
								b.TermAs[Fun[Complex, Complex]]("adic_completion_map(F, w)")),
							field.FieldRingDef))
					dm := b.MemberOf[on.F](d, parts[1])
					order := b.Have(
						"the image of d has order w(d)",
						"adic_completion_order(F, w, adic_completion_map(F, w, d)) = w(d)",
						By(F, parts[0], nonzero, AdicCompletionExtends.Read(F).At(w, dm)))
					small := b.Conjuncts(
						b.Unfolded(parts[2], AdicBallDef),
						"the image of d lies in the completion",
						"the image of d is zero or of order at least n")
					b.Show(
						"w(d) is the order of its image, at least n",
						Simp(Fwd(AdicBallDef)),
						ByArith(small[1], image, order, parts[1]))
				})
		}),
})}

// AdicApproximants — every sequence of the completion has approximants in F:
// the k-th term within the ball of radius k of the image of an element of F,
// chosen termwise by density.
var AdicApproximants = adicApproximantsThm{family.Add(registry.ProofEntry{
	Name: "AdicApproximants",
	Key:  "prop_84d06e8f877fa2ae",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ adic_completion(F, w).carrier",
		},
		Conclusion: "∃x:(num → complex). ∀k:num. " +
			"    x(k) ∈ F.carrier ∧ " +
			"    adic_completion(F, w).sub(a(k), adic_completion_map(F, w, x(k))) ∈ " +
			"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), k)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in the completion")
			near := arg.Have(
				"F is dense, so each a(k) is within the ball of radius k of the image of an element of F",
				"∀k:num. ∃x:complex. "+
					"    x ∈ F.carrier ∧ "+
					"    adic_completion(F, w).sub(a(k), adic_completion_map(F, w, x)) ∈ "+
					"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), k)",
				arg.ForEach(func(k *Expr[Nat]) Action {
					return By(F, parts[0], parts[1].At(k), AdicCompletionDense.Read(F).At(w, a.Apply(k), k))
				}))
			arg.Show(
				"choose the element of F term by term",
				By(near))
		}),
})}

// AdicApproximantsCauchy — the approximants of a Cauchy sequence of the
// completion form a Cauchy sequence of F: the image of a difference of
// approximants is a sum of three small terms.
var AdicApproximantsCauchy = adicApproximantsCauchyThm{family.Add(registry.ProofEntry{
	Name: "AdicApproximantsCauchy",
	Key:  "prop_61e5fe8ac9950f4b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a x:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ adic_completion(F, w).carrier",
			"∀n:num. ∃m:num. ∀i j:num. " +
				"    m ≤ i ∧ m ≤ j ⇒ " +
				"    adic_completion(F, w).sub(a(i), a(j)) ∈ " +
				"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
			"∀k:num. " +
				"    x(k) ∈ F.carrier ∧ " +
				"    adic_completion(F, w).sub(a(k), adic_completion_map(F, w, x(k))) ∈ " +
				"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), k)",
		},
		Conclusion: "x ∈ adic_cauchy(F, w)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, x *Arrow[Nat, Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in the completion",
				"a is Cauchy in the completion",
				"x(k) lies in F, within the ball of radius k of a(k)")
			completion := arg.Conjuncts(
				arg.Have(
					"the completion is a valued field, into which F embeds by a ring homomorphism",
					"field_on(adic_completion(F, w)) ∧ "+
						"valuation_order(field_ring(adic_completion(F, w)), adic_completion_order(F, w)) ∧ "+
						"ring_homomorphism(field_ring(F), field_ring(adic_completion(F, w)), adic_completion_map(F, w))",
					By(
						F,
						parts[0],
						AdicCompletionFieldOn.Read(F).At(w),
						AdicCompletionValuation.Read(F).At(w),
						AdicCompletionMapHomomorphism.Read(F).At(w))),
				"the completion is a field",
				"its order is a valuation",
				"F embeds in it")
			terms := arg.Have(
				"the approximants lie in F",
				"∀i:num. x(i) ∈ F.carrier",
				By(parts[3]))
			K := arg.TermAs[FieldOps[Complex]]("adic_completion(F, w)")
			v := arg.TermAs[Fun[Complex, Int]]("adic_completion_order(F, w)")
			near := arg.Have(
				"past the modulus of a at n and past n, the approximants are within the ball of radius n",
				"∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(x(i), x(j)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					_, aNear := c.UnpackAs[Nat](parts[2].At(n), "m")
					c.Take(c.TermAs[Nat]("m + n"))
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					late := c.Assume()
					past := c.Conjuncts(
						c.Have(
							"i and j are past m and n",
							"m ≤ i ∧ m ≤ j ∧ n ≤ i ∧ n ≤ j",
							ByArith(late)),
						"i is past m",
						"j is past m",
						"i is past n",
						"j is past n")
					pieces := c.Conjuncts(
						c.Have(
							"a(i) − x(i), a(i) − a(j) and a(j) − x(j) lie in the ball of radius n",
							"adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i))) ∈ "+
								"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n) ∧ "+
								"adic_completion(F, w).sub(a(i), a(j)) ∈ "+
								"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n) ∧ "+
								"adic_completion(F, w).sub(a(j), adic_completion_map(F, w, x(j))) ∈ "+
								"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
							By(
								aNear.At(i, j),
								past[0],
								past[1],
								past[2],
								past[3],
								parts[3].At(i),
								parts[3].At(j),
								AdicBallMono.At(
									K,
									v,
									n,
									i,
									c.TermAs[Complex]("adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))")),
								AdicBallMono.At(
									K,
									v,
									n,
									j,
									c.TermAs[Complex]("adic_completion(F, w).sub(a(j), adic_completion_map(F, w, x(j)))")))),
						"a(i) − x(i) lies in the ball",
						"a(i) − a(j) lies in the ball",
						"a(j) − x(j) lies in the ball")
					combined := c.Have(
						"so does (a(i) − a(j)) − (a(i) − x(i)) + (a(j) − x(j))",
						"adic_completion(F, w).add(adic_completion(F, w).sub(adic_completion(F, w).sub(a(i), a(j)), "+
							"        adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))), "+
							"    adic_completion(F, w).sub(a(j), adic_completion_map(F, w, x(j)))) ∈ "+
							"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
						By(
							completion[0],
							completion[1],
							pieces[0],
							pieces[1],
							pieces[2],
							AdicBallClosed.At(
								K,
								v,
								n,
								c.TermAs[Complex]("adic_completion(F, w).sub(a(i), a(j))"),
								c.TermAs[Complex]("adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))")),
							AdicBallClosed.At(
								K,
								v,
								n,
								c.TermAs[Complex](
									"adic_completion(F, w).sub(adic_completion(F, w).sub(a(i), a(j)), "+
										"    adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i))))"),
								c.TermAs[Complex]("adic_completion(F, w).sub(a(j), adic_completion_map(F, w, x(j)))"))))
					xi := c.TermAs[Complex]("x(i)")
					xj := c.TermAs[Complex]("x(j)")
					images := c.Conjuncts(
						c.Have(
							"the images of x(i) and x(j) lie in the completion, "+
								"and the image of x(i) − x(j) is their difference",
							"adic_completion_map(F, w, x(i)) ∈ adic_completion(F, w).carrier ∧ "+
								"adic_completion_map(F, w, x(j)) ∈ adic_completion(F, w).carrier ∧ "+
								"adic_completion_map(F, w, F.sub(x(i), x(j))) = "+
								"adic_completion(F, w).sub(adic_completion_map(F, w, x(i)), adic_completion_map(F, w, x(j))) ∧ "+
								"F.sub(x(i), x(j)) ∈ F.carrier",
							By(
								terms.At(i),
								terms.At(j),
								At(ring_homomorphism.MapIn.Read(completion[2]), xi),
								At(ring_homomorphism.MapIn.Read(completion[2]), xj),
								At(ring_homomorphism.MapSub.Read(completion[2]), xi, xj),
								At(comm_ring.SubIn.Read(ring_homomorphism.Source.Read(completion[2])), xi, xj),
								field.FieldRingDef)),
						"the image of x(i) lies in the completion",
						"the image of x(j) lies in the completion",
						"the image of x(i) − x(j) is the difference of the images",
						"x(i) − x(j) lies in F")
					identity := c.Have(
						"the difference of the images is that combination",
						"adic_completion(F, w).sub(adic_completion_map(F, w, x(i)), adic_completion_map(F, w, x(j))) = "+
							"adic_completion(F, w).add(adic_completion(F, w).sub(adic_completion(F, w).sub(a(i), a(j)), "+
							"        adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))), "+
							"    adic_completion(F, w).sub(a(j), adic_completion_map(F, w, x(j))))",
						Derive(func(d *Argument) {
							d.LetAs[FieldOps[Complex]]("K", "adic_completion(F, w)")
							d.Show(
								"a ring identity in the field K",
								ByArith(completion[0], parts[1].At(i), parts[1].At(j), images[0], images[1]))
						}))
					difference := c.MemberOf[on.F](c.TermAs[Complex]("F.sub(x(i), x(j))"), images[3])
					c.Show(
						"the image of x(i) − x(j) lies in the ball of radius n, so x(i) − x(j) does",
						By(F, parts[0], images[2], identity, combined, AdicMapBall.Read(F).At(w, difference, n)))
				}))
			arg.Show(
				"a sequence in F with the Cauchy property",
				Simp(Fwd(AdicCauchyDef)),
				By(terms, near))
		}),
})}

// AdicCompletionComplete — the completion is complete: a Cauchy sequence
// converges to the class of its approximants.
var AdicCompletionComplete = adicCompletionCompleteThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionComplete",
	Key:  "prop_dc093a2a5f25d9d4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ adic_completion(F, w).carrier",
			"∀n:num. ∃m:num. ∀i j:num. " +
				"    m ≤ i ∧ m ≤ j ⇒ " +
				"    adic_completion(F, w).sub(a(i), a(j)) ∈ " +
				"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
		},
		Conclusion: "∃y:complex. adic_converges(adic_completion(F, w), adic_completion_order(F, w), a, y)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in the completion",
				"a is Cauchy in the completion")
			ops := arg.TermAs[FieldOps[Complex]]("F")
			K := arg.TermAs[FieldOps[Complex]]("adic_completion(F, w)")
			v := arg.TermAs[Fun[Complex, Int]]("adic_completion_order(F, w)")
			x, approximants := arg.ObtainAs[Fun[Nat, Complex]](
				"a has approximants x in F",
				"∃x:(num → complex). ∀k:num. "+
					"    x(k) ∈ F.carrier ∧ "+
					"    adic_completion(F, w).sub(a(k), adic_completion_map(F, w, x(k))) ∈ "+
					"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), k)",
				By(F, parts[0], parts[1], AdicApproximants.Read(F).At(w, a)))
			cauchy := arg.Have(
				"the approximants form a Cauchy sequence of F",
				"x ∈ adic_cauchy(F, w)",
				By(F, parts[0], parts[1], parts[2], approximants, AdicApproximantsCauchy.Read(F).At(w, a, x)))
			xs := cauchyParts(arg, cauchy)
			completion := arg.Conjuncts(
				arg.Have(
					"the completion is a valued field, and taking classes a ring homomorphism onto it",
					"field_on(adic_completion(F, w)) ∧ "+
						"valuation_order(field_ring(adic_completion(F, w)), adic_completion_order(F, w)) ∧ "+
						"ring_homomorphism(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), "+
						"    field_ring(adic_completion(F, w)), "+
						"    adic_class(F, w))",
					By(
						F,
						parts[0],
						AdicCompletionFieldOn.Read(F).At(w),
						AdicCompletionValuation.Read(F).At(w),
						AdicClassHomomorphism.Read(F).At(w))),
				"the completion is a field",
				"its order is a valuation",
				"taking classes is a ring homomorphism")
			arg.Take(arg.TermAs[Complex]("adic_class(F, w, x)"))
			point := arg.Have(
				"the class of x is a point of the completion",
				"adic_class(F, w, x) ∈ adic_completion(F, w).carrier",
				By(
					cauchy,
					At(ring_homomorphism.MapIn.Read(completion[2]), x),
					module_record.RestrictRingDef,
					field.FieldRingDef))
			limit := arg.Have(
				"a converges to the class of x",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_completion(F, w).sub(a(i), adic_class(F, w, x)) ∈ "+
					"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					m, xNear := c.UnpackAs[Nat](xs[1].At(n), "m")
					c.Take(c.TermAs[Nat]("m + n"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Conjuncts(
						c.Have(
							"i is past m and n",
							"m ≤ i ∧ n ≤ i",
							ByArith(late)),
						"i is past m",
						"i is past n")
					xi := c.TermAs[Complex]("x(i)")
					constant := c.TermAs[Fun[Nat, Complex]]("λj:num. x(i)")
					first := c.Have(
						"a(i) is within the ball of radius n of the image of x(i)",
						"adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i))) ∈ "+
							"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
						By(
							past[1],
							approximants.At(i),
							AdicBallMono.At(
								K,
								v,
								n,
								i,
								c.TermAs[Complex]("adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))"))))
					constants := c.Have(
						"the constant sequence x(i) is Cauchy, its class is the "+
							"image of x(i), and its difference with x is termwise",
						"(λj:num. x(i)) ∈ adic_cauchy(F, w) ∧ "+
							"adic_completion_map(F, w, x(i)) = adic_class(F, w, λj:num. x(i)) ∧ "+
							"restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).sub(λj:num. x(i), x) = "+
							"(λj:num. F.sub(x(i), x(j))) ∧ "+
							"(λj:num. x(i)) ∈ restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).carrier ∧ "+
							"x ∈ restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).carrier",
						By(
							F,
							xs[0].At(i),
							cauchy,
							AdicCauchyConstant.At(ops, w, xi),
							AdicCompletionMapDef.At(ops, w, xi),
							module_record.RestrictRingDef,
							AdicSequenceRingDef))
					difference := c.Have(
						"the image of x(i) minus the class of x is the class of x(i) − x, a Cauchy sequence",
						"adic_completion(F, w).sub(adic_completion_map(F, w, x(i)), adic_class(F, w, x)) = "+
							"adic_class(F, w, λj:num. F.sub(x(i), x(j))) ∧ "+
							"(λj:num. F.sub(x(i), x(j))) ∈ adic_cauchy(F, w)",
						By(
							constants,
							At(ring_homomorphism.MapSub.Read(completion[2]), constant, x),
							At(comm_ring.SubIn.Read(ring_homomorphism.Source.Read(completion[2])), constant, x),
							field.FieldRingDef,
							module_record.RestrictRingDef))
					tail := c.Have(
						"past m, x(i) − x(j) lies in the ball of radius n",
						"∃l:num. ∀j:num. l ≤ j ⇒ F.sub(x(i), x(j)) ∈ adic_ball(F, w, n)",
						Derive(func(d *Argument) {
							d.Take(m)
							j := d.FixAs[Nat]("j")
							later := d.Assume()
							d.Show(
								"i and j are past m",
								By(xNear.At(i, j), past[0], later))
						}))
					second := c.Have(
						"so the class of x(i) − x lies in the ball of radius n",
						"adic_class(F, w, λj:num. F.sub(x(i), x(j))) ∈ "+
							"adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
						By(
							F,
							parts[0],
							difference,
							tail,
							AdicClassBall.Read(F).At(w, c.TermAs[Fun[Nat, Complex]]("λj:num. F.sub(x(i), x(j))"), n)))
					split := c.Have(
						"a(i) minus the class of x is the sum of the two differences",
						"adic_completion(F, w).sub(a(i), adic_class(F, w, x)) = "+
							"adic_completion(F, w).add(adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i))), "+
							"    adic_completion(F, w).sub(adic_completion_map(F, w, x(i)), adic_class(F, w, x)))",
						Derive(func(d *Argument) {
							points := d.Have(
								"the image of x(i) and the class of x are points of the completion",
								"adic_completion_map(F, w, x(i)) ∈ adic_completion(F, w).carrier ∧ "+
									"adic_class(F, w, x) ∈ adic_completion(F, w).carrier",
								By(
									constants,
									At(ring_homomorphism.MapIn.Read(completion[2]), x),
									At(ring_homomorphism.MapIn.Read(completion[2]), constant),
									field.FieldRingDef,
									module_record.RestrictRingDef))
							d.LetAs[FieldOps[Complex]]("K", "adic_completion(F, w)")
							d.Show(
								"a ring identity in the field K",
								ByArith(completion[0], parts[1].At(i), points))
						}))
					c.Show(
						"the ball holds the sum of two of its points",
						By(
							completion[0],
							completion[1],
							split,
							first,
							difference,
							second,
							AdicBallClosed.At(
								K,
								v,
								n,
								c.TermAs[Complex]("adic_completion(F, w).sub(a(i), adic_completion_map(F, w, x(i)))"),
								c.TermAs[Complex](
									"adic_completion(F, w).sub(adic_completion_map(F, w, x(i)), adic_class(F, w, x))"))))
				}))
			flipped := arg.Have(
				"so the class of x less a(i) lies eventually in each ball, a ball holding negatives",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_completion(F, w).sub(adic_class(F, w, x), a(i)) ∈ "+
					"    adic_ball(adic_completion(F, w), adic_completion_order(F, w), n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					_, near := c.UnpackAs[Nat](limit.At(n), "m")
					c.Take(c.TermAs[Nat]("m"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					negative := c.Have(
						"the class of x less a(i) is the negative of a(i) less the class",
						"adic_completion(F, w).sub(adic_class(F, w, x), a(i)) = "+
							"adic_completion(F, w).neg(adic_completion(F, w).sub(a(i), adic_class(F, w, x)))",
						Derive(func(d *Argument) {
							d.LetAs[FieldOps[Complex]]("K", "adic_completion(F, w)")
							d.Show(
								"a ring identity in the field K",
								ByArith(completion[0], parts[1].At(i), point))
						}))
					c.Do(negative.Rw())
					d := c.TermAs[Complex]("adic_completion(F, w).sub(a(i), adic_class(F, w, x))")
					c.Show(
						"the ball holds negatives",
						By(completion[0], completion[1], near.At(i), late, AdicBallClosed.At(K, v, n, d, d)))
				}))
			arg.Show(
				"the class of x is the limit",
				Simp(Fwd(AdicConvergesDef)),
				By(point, flipped))
		}),
})}
