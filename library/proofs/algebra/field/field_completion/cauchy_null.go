// cauchy_null.go — the null sequences of a field with an integer valuation
// form a maximal ideal of the ring of Cauchy sequences: a Cauchy sequence
// that is not null is eventually of one order and has a Cauchy inverse.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// NullParts reads a null membership as its two conditions: every term lies
// in F, and the terms eventually lie in each ball about zero.
func NullParts(a *Argument, null Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(null, AdicNullDef),
		"every term lies in F",
		"the terms eventually lie in each ball")
}

// AdicEventualOrder — a Cauchy sequence that is not null is eventually nonzero and of one order.
var AdicEventualOrder = adicEventualOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicEventualOrder",
	Key:  "prop_d5a4db75a6c888c1",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"a ∉ adic_null(F, w)",
		},
		Conclusion: "∃k:int. adic_eventual_order(F, w, a, k)",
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
				"a is Cauchy",
				"a is not null")
			arg.Do(Unfold(AdicEventualOrderDef))
			as := cauchyParts(arg, parts[1])
			n, far := arg.ObtainAs[Nat](
				"some ball is left by terms arbitrarily far out",
				"∃n:num. ∀m:num. ∃i:num. m ≤ i ∧ a(i) ∉ adic_ball(F, w, n)",
				By(arg.Unfolded(parts[2], AdicNullDef), as[0]))
			m, near := arg.UnpackAs[Nat](as[1].At(n), "m")
			i0, late := arg.UnpackAs[Nat](far.At(m), "i₀")
			lates := arg.Conjuncts(
				late,
				"i₀ is past m",
				"a(i₀) lies outside the ball of radius n")
			outside := arg.Have(
				"a(i₀) is nonzero, of order below n",
				"a(i₀) ≠ F.zero ∧ w(a(i₀)) < &n",
				ByArith(arg.Unfolded(lates[1], AdicBallDef), as[0].At(i0)))
			arg.Take(arg.TermAs[Int]("w(a(i₀))"))
			arg.Take(m)
			i := arg.FixAs[Nat]("i")
			past := arg.Assume()
			step := arg.Conjuncts(
				arg.Unfolded(
					arg.Have(
						"a(i) − a(i₀) lies in the ball of radius n",
						"F.sub(a(i), a(i₀)) ∈ adic_ball(F, w, n)",
						By(near.At(i, i0), past, lates[0])),
					AdicBallDef),
				"a(i) − a(i₀) lies in F",
				"a(i) − a(i₀) is zero or of order at least n")
			split := arg.Have(
				"a(i) is a(i₀) plus the difference",
				"a(i) = F.add(a(i₀), F.sub(a(i), a(i₀)))",
				ByArith(F, as[0].At(i0), as[0].At(i)))
			small := arg.Have(
				"the difference is zero or of order above w(a(i₀))",
				"F.sub(a(i), a(i₀)) = F.zero ∨ w(a(i₀)) < w(F.sub(a(i), a(i₀)))",
				step[1].SplitDisj(
					LeftHolds(
						"the difference is zero",
						Given(func(b *Argument, zero Fact) {
							b.Show(
								"the first alternative",
								By(zero))
						})),
					RightHolds(
						"the difference has order at least n",
						Given(func(b *Argument, large Fact) {
							b.Show(
								"w(a(i₀)) < n ≤ w(a(i) − a(i₀))",
								ByArith(outside, large))
						}))))
			ai0 := arg.MemberOf[on.F](a.Apply(i0), as[0].At(i0))
			difference := arg.MemberOf[on.F](arg.TermAs[Complex]("F.sub(a(i), a(i₀))"), step[0])
			arg.Show(
				"adding a term of larger order keeps a(i₀) nonzero and its order",
				By(
					F,
					split,
					outside,
					small,
					parts[0],
					valuation_order.OrderSumStrict.Read(F).At(w, ai0, difference)))
		}),
})}

// AdicCauchyInverse — the termwise inverse of a Cauchy sequence that is not null is Cauchy.
var AdicCauchyInverse = adicCauchyInverseThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyInverse",
	Key:  "prop_b9698cafb6688466",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"a ∉ adic_null(F, w)",
		},
		Conclusion: "(λi:num. F.inv(a(i))) ∈ adic_cauchy(F, w)",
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
				"a is Cauchy",
				"a is not null")
			ring := field.RingOn.Read(F)
			_, ordered := arg.UnpackAs[Int](
				GroupPremises(parts[0], parts[1], parts[2], AdicEventualOrder.Read(F).At(w, a)), "k")
			_, eventual := arg.UnpackAs[Nat](arg.Unfolded(ordered, AdicEventualOrderDef), "m₀")
			as := cauchyParts(arg, parts[1])
			cast := arg.Have(
				"|k| is a natural number",
				"&num_of_int(abs(k)) = abs(k)",
				ByArith(int_embed.NumOfIntSection.At(arg.TermAs[Int]("abs(k)"))))
			inverses := arg.Have(
				"the inverses lie in F",
				"∀i:num. F.inv(a(i)) ∈ F.carrier",
				By(field.InvIn.Read(F), as[0]))
			near := arg.Have(
				"past the order and the modulus at n + 2|k|, the inverses are within the ball",
				"∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(F.inv(a(i)), F.inv(a(j))) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("n")
					_, aNear := c.UnpackAs[Nat](as[1].At(c.TermAs[Nat]("n + 2 * num_of_int(abs(k))")), "m₁")
					c.Take(c.TermAs[Nat]("m₀ + m₁"))
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					late := c.Assume()
					past := c.Conjuncts(
						c.Have(
							"i and j are past m₀ and m₁",
							"m₀ ≤ i ∧ m₀ ≤ j ∧ m₁ ≤ i ∧ m₁ ≤ j",
							ByArith(late)),
						"i is past m₀",
						"j is past m₀",
						"i is past m₁",
						"j is past m₁")
					orders := c.Have(
						"a(i) and a(j) are nonzero, of order k",
						"a(i) ≠ F.zero ∧ w(a(i)) = k ∧ a(j) ≠ F.zero ∧ w(a(j)) = k",
						By(eventual.At(i), eventual.At(j), past[0], past[1]))
					difference := c.Conjuncts(
						c.Unfolded(
							c.Have(
								"a(j) − a(i) lies in the ball of radius n + 2|k|",
								"F.sub(a(j), a(i)) ∈ adic_ball(F, w, n + 2 * num_of_int(abs(k)))",
								By(aNear.At(j, i), past[2], past[3])),
							AdicBallDef),
						"a(j) − a(i) lies in F",
						"a(j) − a(i) is zero or of order at least n + 2|k|")
					inverseOrders := c.Have(
						"the inverses have order −k",
						"w(F.inv(a(i))) = -k ∧ w(F.inv(a(j))) = -k",
						ByArith(orders, as[0].At(i), as[0].At(j), parts[0], F, valuation_order.InverseOrder.Read(F).At(w)))
					ii := c.MemberOf[on.F](c.TermAs[Complex]("F.inv(a(i))"), inverses.At(i))
					ij := c.MemberOf[on.F](c.TermAs[Complex]("F.inv(a(j))"), inverses.At(j))
					product := c.Conjuncts(
						c.Have(
							"1/(a(i)a(j)) lies in F and is zero or of order at least −2k",
							"F.mul(F.inv(a(i)), F.inv(a(j))) ∈ F.carrier ∧ "+
								"(F.mul(F.inv(a(i)), F.inv(a(j))) = F.zero ∨ -k + -k ≤ w(F.mul(F.inv(a(i)), F.inv(a(j)))))",
							ByArith(
								comm_ring.MulIn.Read(ring),
								inverseOrders,
								parts[0],
								valuation_order.OrderProductBound.Read(F).At(w, c.TermAs[Int]("-k"), c.TermAs[Int]("-k"), ii, ij))),
						"1/(a(i)a(j)) lies in F",
						"1/(a(i)a(j)) is zero or of order at least −2k")
					identity := c.Have(
						"1/a(i) − 1/a(j) = (a(j) − a(i)) · 1/(a(i)a(j))",
						"F.sub(F.inv(a(i)), F.inv(a(j))) = F.mul(F.sub(a(j), a(i)), F.mul(F.inv(a(i)), F.inv(a(j))))",
						ByArith(F, orders, as[0].At(i), as[0].At(j)))
					dm := c.MemberOf[on.F](c.TermAs[Complex]("F.sub(a(j), a(i))"), difference[0])
					pm := c.MemberOf[on.F](c.TermAs[Complex]("F.mul(F.inv(a(i)), F.inv(a(j)))"), product[0])
					bound := c.Have(
						"the product has order at least (n + 2|k|) − 2k ≥ n",
						"F.mul(F.sub(a(j), a(i)), F.mul(F.inv(a(i)), F.inv(a(j)))) ∈ F.carrier ∧ "+
							"(F.mul(F.sub(a(j), a(i)), F.mul(F.inv(a(i)), F.inv(a(j)))) = F.zero ∨ "+
							"    &n ≤ w(F.mul(F.sub(a(j), a(i)), F.mul(F.inv(a(i)), F.inv(a(j))))))",
						ByArith(
							product[1],
							difference[1],
							cast,
							parts[0],
							comm_ring.MulIn.Read(ring).At(dm, pm),
							valuation_order.OrderProductBound.Read(F).At(
								w,
								c.TermAs[Int]("n + 2 * num_of_int(abs(k))"),
								c.TermAs[Int]("-k + -k"),
								dm,
								pm)))
					c.Show(
						"1/a(i) − 1/a(j) is that product, which lies in the ball",
						Simp(Fwd(AdicBallDef)),
						By(identity, bound))
				}))
			arg.Show(
				"a sequence in F with the Cauchy property",
				Simp(Fwd(AdicCauchyDef)),
				By(inverses, near))
		}),
})}

// AdicNullSum — the termwise sum of two null sequences is null.
var AdicNullSum = adicNullSumThm{family.Add(registry.ProofEntry{
	Name: "AdicNullSum",
	Key:  "prop_bae5bf498b62cdb4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_null(F, w)",
			"b ∈ adic_null(F, w)",
		},
		Conclusion: "(λi:num. F.add(a(i), b(i))) ∈ adic_null(F, w)",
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
				"a is null",
				"b is null")
			as := NullParts(arg, parts[1])
			bs := NullParts(arg, parts[2])
			terms := arg.Have(
				"the sums lie in F",
				"∀i:num. F.add(a(i), b(i)) ∈ F.carrier",
				By(comm_ring.AddIn.Read(field.RingOn.Read(F)), as[0], bs[0]))
			near := arg.Have(
				"past both moduli, the sums lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.add(a(i), b(i)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					_, aNear := c.UnpackAs[Nat](as[1].At(n), "m₁")
					_, bNear := c.UnpackAs[Nat](bs[1].At(n), "m₂")
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					c.Show(
						"the ball holds the sum of two of its points",
						By(
							F,
							past,
							parts[0],
							aNear.At(i),
							bNear.At(i),
							AdicBallClosed.Read(F).At(w, n, a.Apply(i), b.Apply(i))))
				}))
			arg.Show(
				"a sequence in F eventually in each ball",
				Simp(Fwd(AdicNullDef)),
				By(terms, near))
		}),
})}

// AdicNullScale — a Cauchy sequence times a null sequence is null.
var AdicNullScale = adicNullScaleThm{family.Add(registry.ProofEntry{
	Name: "AdicNullScale",
	Key:  "prop_4fc4495747ef01f6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀r a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"r ∈ adic_cauchy(F, w)",
			"a ∈ adic_null(F, w)",
		},
		Conclusion: "(λi:num. F.mul(r(i), a(i))) ∈ adic_null(F, w)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			r, a *Arrow[Nat, Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"r is Cauchy",
				"a is null")
			_, _, rBounded := arg.Unpack2As[Nat, Nat](
				GroupPremises(parts[0], parts[1], AdicCauchyBounded.Read(F).At(w, r)), "k", "m₁")
			rs := cauchyParts(arg, parts[1])
			as := NullParts(arg, parts[2])
			terms := arg.Have(
				"the products lie in F",
				"∀i:num. F.mul(r(i), a(i)) ∈ F.carrier",
				By(comm_ring.MulIn.Read(field.RingOn.Read(F)), rs[0], as[0]))
			near := arg.Have(
				"past the bound of r and the modulus of a at n + k, the products lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.mul(r(i), a(i)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("n")
					_, aNear := c.UnpackAs[Nat](as[1].At(c.TermAs[Nat]("n + k")), "m₂")
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					small := c.Conjuncts(
						c.Unfolded(
							c.Have(
								"a(i) lies in the ball of radius n + k",
								"a(i) ∈ adic_ball(F, w, n + k)",
								By(aNear.At(i), past)),
							AdicBallDef),
						"a(i) lies in F",
						"a(i) is zero or of order at least n + k")
					ri := c.MemberOf[on.F](r.Apply(i), rs[0].At(i))
					ai := c.MemberOf[on.F](a.Apply(i), small[0])
					c.Show(
						"r(i)a(i) is zero or of order at least −k + (n + k) = n",
						Simp(Fwd(AdicBallDef)),
						ByArith(
							F,
							rBounded.At(i),
							past,
							small[1],
							terms.At(i),
							parts[0],
							valuation_order.OrderProductBound.Read(F).At(
								w, c.TermAs[Int]("-k"), c.TermAs[Int]("n + k"), ri, ai)))
				}))
			arg.Show(
				"a sequence in F eventually in each ball",
				Simp(Fwd(AdicNullDef)),
				By(terms, near))
		}),
})}

// AdicNullCauchy — a null sequence is Cauchy.
var AdicNullCauchy = adicNullCauchyThm{family.Add(registry.ProofEntry{
	Name: "AdicNullCauchy",
	Key:  "prop_25e7bc74dafcb80b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_null(F, w)",
		},
		Conclusion: "a ∈ adic_cauchy(F, w)",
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
				"a is null")
			as := NullParts(arg, parts[1])
			near := arg.Have(
				"past the modulus of a at n, the differences lie in the ball",
				"∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(a(i), a(j)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					m, aNear := c.UnpackAs[Nat](as[1].At(n), "m")
					c.Take(m)
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					late := c.Assume()
					c.Show(
						"the ball holds the difference of two of its points",
						By(
							F,
							late,
							parts[0],
							aNear.At(i),
							aNear.At(j),
							AdicBallClosed.Read(F).At(w, n, a.Apply(i), a.Apply(j))))
				}))
			arg.Show(
				"a sequence in F with the Cauchy property",
				Simp(Fwd(AdicCauchyDef)),
				By(as[0], near))
		}),
})}

// AdicNullEventuallyZero — a sequence in F that is eventually zero is null.
var AdicNullEventuallyZero = adicNullEventuallyZeroThm{family.Add(registry.ProofEntry{
	Name: "AdicNullEventuallyZero",
	Key:  "prop_ce653036265f23eb",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"∀i:num. a(i) ∈ F.carrier",
			"∃m:num. ∀i:num. m ≤ i ⇒ a(i) = F.zero",
		},
		Conclusion: "a ∈ adic_null(F, w)",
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
				"every term lies in F",
				"the terms are eventually zero")
			arg.Show(
				"past the index where the terms vanish, each is 0, which lies in every ball",
				Simp(Fwd(AdicNullDef), Fwd(AdicBallDef)),
				By(parts[0], parts[1], comm_ring.ZeroIn.Read(field.RingOn.Read(F))))
		}),
})}

// AdicOneNotNull — the constant sequence 1 is not null.
var AdicOneNotNull = adicOneNotNullThm{family.Add(registry.ProofEntry{
	Name: "AdicOneNotNull",
	Key:  "prop_399555d309de1e73",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "(λi:num. F.one) ∉ adic_null(F, w)",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			unit := a.Have(
				"1 has order 0",
				"w(F.one) = &0",
				By(F, h, valuation_order.InverseOrder.Read(F).At(w)))
			outside := a.Have(
				"1 lies outside the ball of radius 1",
				"F.one ∉ adic_ball(F, w, 1)",
				Simp(Fwd(AdicBallDef)),
				ByArith(field.OneNotZeroOn.Read(F), unit))
			a.Show(
				"the constant 1 never enters the ball of radius 1",
				Simp(Fwd(AdicNullDef)),
				By(outside, nat_order.LessEqRefl))
		}),
})}

// AdicNullIdeal — the null sequences form an ideal of the ring of Cauchy sequences.
var AdicNullIdeal = adicNullIdealThm{family.Add(registry.ProofEntry{
	Name: "AdicNullIdeal",
	Key:  "prop_435103f8abc57434",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "ring_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), adic_null(F, w))",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			zero := a.Have(
				"the constant 0 is null",
				"(λi:num. F.zero) ∈ adic_null(F, w)",
				By(
					comm_ring.ZeroIn.Read(field.RingOn.Read(F)),
					AdicNullEventuallyZero.Read(F).At(w, a.TermAs[Fun[Nat, Complex]]("λi:num. F.zero"))))
			a.Show(
				"null sequences are Cauchy, hold 0, and are closed under sums and Cauchy multiples",
				Unfold(ring_ideal.RingIdealDef),
				By(F, h, zero, set_basic.SubsetDef, AdicNullCauchy, AdicNullSum, AdicNullScale))
		}),
})}

// AdicNullMaximal — the null sequences form a maximal ideal of the ring of Cauchy sequences.
var AdicNullMaximal = adicNullMaximalThm{family.Add(registry.ProofEntry{
	Name: "AdicNullMaximal",
	Key:  "prop_695b9efb9d1a27bd",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "maximal_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), " +
			"    adic_null(F, w))",
	},
		func(arg *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			ring := field.RingOn.Read(F)
			proper := arg.Have(
				"the null sequences are an ideal without the constant 1",
				"ring_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), adic_null(F, w)) ∧ "+
					"(λi:num. F.one) ∉ adic_null(F, w)",
				By(F, h, AdicNullIdeal, AdicOneNotNull))
			largest := arg.Have(
				"an ideal containing the null sequences is them, or holds 1",
				Statement{
					Binders: "∀J:set(num → complex).",
					Hypotheses: []string{
						"ring_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), J)",
						"adic_null(F, w) ⊆ J",
					},
					Conclusion: "J = adic_null(F, w) ∨ (λi:num. F.one) ∈ J",
				},
				Derive(func(c *Argument) {
					c.FixAs[Set[Fun[Nat, Complex]]]("J")
					js := c.Conjuncts(
						c.Assume(),
						"J is an ideal",
						"J contains the null sequences")
					ideal := c.Conjuncts(
						c.Unfolded(js[0], ring_ideal.RingIdealDef),
						"J consists of Cauchy sequences",
						"J holds 0",
						"J is closed under sums",
						"J is closed under Cauchy multiples")
					c.Cases(c.TermAs[Bool]("J = adic_null(F, w)"))
					c.When(
						"J is the null sequences",
						func(d *Argument, same Fact) {
							d.Show(
								"the first alternative",
								By(Normalized, same))
						})
					c.Otherwise(
						"J is larger",
						func(d *Argument, larger Fact) {
							a, pick := d.ObtainAs[Fun[Nat, Complex]](
								"J holds a sequence a that is not null",
								"∃a:(num → complex). a ∈ J ∧ a ∉ adic_null(F, w)",
								BySets(larger, js[1]))
							picks := d.Conjuncts(
								pick,
								"a lies in J",
								"a is not null")
							cauchy := d.Have(
								"a is Cauchy",
								"a ∈ adic_cauchy(F, w)",
								By(picks[0], ideal[0], set_basic.SubsetDef))
							as := cauchyParts(d, cauchy)
							inverse := d.Have(
								"its termwise inverse is Cauchy",
								"(λi:num. F.inv(a(i))) ∈ adic_cauchy(F, w)",
								By(F, h, cauchy, picks[1], AdicCauchyInverse.Read(F).At(w, a)))
							multiple := d.Have(
								"J holds (1/a)·a",
								"(λi:num. F.mul(F.inv(a(i)), a(i))) ∈ J",
								By(ideal[3].At(d.TermAs[Fun[Nat, Complex]]("λi:num. F.inv(a(i))"), a), inverse, picks[0]))
							_, ordered := d.UnpackAs[Int](
								GroupPremises(h, cauchy, picks[1], AdicEventualOrder.Read(F).At(w, a)), "k")
							_, eventual := d.UnpackAs[Nat](d.Unfolded(ordered, AdicEventualOrderDef), "m")
							vanish := d.Have(
								"from m on, a(i) is nonzero and 1 − (1/a(i))·a(i) = 0",
								"∀i:num. m ≤ i ⇒ F.sub(F.one, F.mul(F.inv(a(i)), a(i))) = F.zero",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									late := e.Assume()
									e.Show(
										"a nonzero a(i) times its inverse is 1",
										ByArith(F, eventual.At(i), late, as[0].At(i)))
								}))
							terms := d.Have(
								"1 − (1/a(i))·a(i) lies in F",
								"∀i:num. F.sub(F.one, F.mul(F.inv(a(i)), a(i))) ∈ F.carrier",
								d.ForEach(func(i *Expr[Nat]) Action {
									return ByArith(
										field.InvIn.Read(F),
										comm_ring.OneIn.Read(ring),
										comm_ring.MulIn.Read(ring),
										comm_ring.SubIn.Read(ring),
										as[0].At(i))
								}))
							correction := d.Have(
								"1 − (1/a)·a is eventually zero, so null",
								"(λi:num. F.sub(F.one, F.mul(F.inv(a(i)), a(i)))) ∈ adic_null(F, w)",
								By(
									F,
									terms,
									vanish,
									AdicNullEventuallyZero.Read(F).At(
										w,
										d.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(F.one, F.mul(F.inv(a(i)), a(i)))"))))
							inJ := d.Have(
								"J holds 1 − (1/a)·a",
								"(λi:num. F.sub(F.one, F.mul(F.inv(a(i)), a(i)))) ∈ J",
								By(correction, js[1], set_basic.SubsetDef))
							sum := d.Have(
								"J holds the sum (1 − (1/a)·a) + (1/a)·a",
								"(λi:num. F.add(F.sub(F.one, F.mul(F.inv(a(i)), a(i))), F.mul(F.inv(a(i)), a(i)))) ∈ J",
								By(
									ideal[2].At(
										d.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(F.one, F.mul(F.inv(a(i)), a(i)))"),
										d.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(F.inv(a(i)), a(i))")),
									inJ,
									multiple))
							one := d.Have(
								"that sum is the constant 1",
								"(λi:num. F.add(F.sub(F.one, F.mul(F.inv(a(i)), a(i))), F.mul(F.inv(a(i)), a(i)))) = λi:num. F.one",
								Funext(),
								d.ForEach(func(i *Expr[Nat]) Action {
									return ByArith(field.InvIn.Read(F), comm_ring.OneIn.Read(ring), as[0].At(i))
								}))
							d.Show(
								"J holds the constant 1",
								By(one, sum))
						})
				}))
			arg.Show(
				"a proper ideal below no other proper ideal",
				Simp(Fwd(ring_ideal.MaximalIdealDef)),
				By(proper, largest))
		}),
})}
