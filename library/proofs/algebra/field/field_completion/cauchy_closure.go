// cauchy_closure.go — the Cauchy sequences of a field with an integer
// valuation are closed under the termwise operations, eventually bounded
// below in order, and form a subring of the termwise ring of sequences.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// cauchyParts reads a Cauchy membership as its two conditions: every term
// lies in F, and the terms are eventually within each ball of each other.
func cauchyParts(a *Argument, cauchy Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(cauchy, AdicCauchyDef),
		"every term lies in F",
		"the terms are eventually within each ball of each other")
}

// AdicCauchyConstant — a constant sequence is Cauchy: its differences are
// all zero.
var AdicCauchyConstant = adicCauchyConstantThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyConstant",
	Key:  "prop_ee3afa77a6afec7f",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(complex). ∀w:(complex → int). ∀x:complex.",
		Hypotheses: []string{"x ∈ F.carrier"},
		Conclusion: "(λi:num. x) ∈ adic_cauchy(F, w)",
	}, func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], x *Expr[Complex], xIn Fact) {
		zero := a.Have(
			"x − x is 0, which lies in F",
			"F.sub(x, x) = F.zero ∧ F.zero ∈ F.carrier",
			ByArith(F, xIn, comm_ring.ZeroIn.Read(field.RingOn.Read(F))))
		a.Show(
			"every difference of terms is 0, which lies in every ball",
			Simp(Fwd(AdicCauchyDef), Fwd(AdicBallDef)),
			By(Normalized, xIn, zero))
	}),
})}

// AdicCauchySum — the termwise sum of two Cauchy sequences is Cauchy: past
// an index where both are within a ball, the difference of the sums is the
// sum of the differences.
var AdicCauchySum = adicCauchySumThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchySum",
	Key:  "prop_c596e745f97e4a1c",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"b ∈ adic_cauchy(F, w)",
		},
		Conclusion: "(λi:num. F.add(a(i), b(i))) ∈ adic_cauchy(F, w)",
	}, func(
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
			"b is Cauchy")
		as := cauchyParts(arg, parts[1])
		bs := cauchyParts(arg, parts[2])
		terms := arg.Have(
			"the sums lie in F",
			"∀i:num. F.add(a(i), b(i)) ∈ F.carrier",
			By(comm_ring.AddIn.Read(field.RingOn.Read(F)), as[0], bs[0]))
		near := arg.Have(
			"past both moduli, the sums are within the ball",
			"∀n:num. ∃m:num. ∀i j:num. "+
				"    m ≤ i ∧ m ≤ j ⇒ F.sub(F.add(a(i), b(i)), F.add(a(j), b(j))) ∈ adic_ball(F, w, n)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				_, aNear := c.UnpackAs[Nat](as[1].At(n), "m₁")
				_, bNear := c.UnpackAs[Nat](bs[1].At(n), "m₂")
				c.Take(c.TermAs[Nat]("m₁ + m₂"))
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				late := c.Assume()
				past := c.Have(
					"i and j are past m₁ and m₂",
					"m₁ ≤ i ∧ m₁ ≤ j ∧ m₂ ≤ i ∧ m₂ ≤ j",
					ByArith(late))
				split := c.Have(
					"the difference of the sums is the sum of the differences",
					"F.sub(F.add(a(i), b(i)), F.add(a(j), b(j))) = F.add(F.sub(a(i), a(j)), F.sub(b(i), b(j)))",
					ByArith(F, as[0].At(i), as[0].At(j), bs[0].At(i), bs[0].At(j)))
				c.Show(
					"the ball holds the sum of two of its points",
					By(
						F,
						split,
						past,
						parts[0],
						aNear.At(i, j),
						bNear.At(i, j),
						AdicBallClosed.Read(F).At(
							w,
							n,
							c.TermAs[Complex]("F.sub(a(i), a(j))"),
							c.TermAs[Complex]("F.sub(b(i), b(j))"))))
			}))
		arg.Show(
			"a sequence in F with the Cauchy property",
			Simp(Fwd(AdicCauchyDef)),
			By(terms, near))
	}),
})}

// AdicCauchyNegation — the termwise negative of a Cauchy sequence is Cauchy:
// the difference of the negatives is the negative of the difference.
var AdicCauchyNegation = adicCauchyNegationThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyNegation",
	Key:  "prop_940d7674549fb808",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
		},
		Conclusion: "(λi:num. F.neg(a(i))) ∈ adic_cauchy(F, w)",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		w *Arrow[Complex, Int],
		a *Arrow[Nat, Complex],
		h Fact,
	) {
		parts := arg.Conjuncts(
			h,
			"w is an order",
			"a is Cauchy")
		as := cauchyParts(arg, parts[1])
		terms := arg.Have(
			"the negatives lie in F",
			"∀i:num. F.neg(a(i)) ∈ F.carrier",
			By(comm_ring.NegIn.Read(field.RingOn.Read(F)), as[0]))
		near := arg.Have(
			"past the modulus of a, the negatives are within the ball",
			"∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(F.neg(a(i)), F.neg(a(j))) ∈ adic_ball(F, w, n)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				m, aNear := c.UnpackAs[Nat](as[1].At(n), "m₁")
				c.Take(m)
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				late := c.Assume()
				flip := c.Have(
					"the difference of the negatives is the negative of the difference",
					"F.sub(F.neg(a(i)), F.neg(a(j))) = F.neg(F.sub(a(i), a(j)))",
					ByArith(F, as[0].At(i), as[0].At(j)))
				difference := c.TermAs[Complex]("F.sub(a(i), a(j))")
				c.Show(
					"the ball holds the negative of each of its points",
					By(
						F,
						flip,
						late,
						parts[0],
						aNear.At(i, j),
						AdicBallClosed.Read(F).At(w, n, difference, difference)))
			}))
		arg.Show(
			"a sequence in F with the Cauchy property",
			Simp(Fwd(AdicCauchyDef)),
			By(terms, near))
	}),
})}

// AdicCauchyBounded — a Cauchy sequence is eventually bounded below in
// order: past an index m where all terms are within the unit ball of a(m),
// every term is a(m) plus an element of order at least 0, so zero or of
// order at least −|w(a(m))|.
var AdicCauchyBounded = adicCauchyBoundedThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyBounded",
	Key:  "prop_7f09044d32f4e9b8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
		},
		Conclusion: "∃k m:num. ∀i:num. m ≤ i ⇒ a(i) = F.zero ∨ -&k ≤ w(a(i))",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		w *Arrow[Complex, Int],
		a *Arrow[Nat, Complex],
		h Fact,
	) {
		parts := arg.Conjuncts(
			h,
			"w is an order",
			"a is Cauchy")
		as := cauchyParts(arg, parts[1])
		m, near := arg.UnpackAs[Nat](as[1].At(arg.TermAs[Nat]("0")), "m")
		cast := arg.Have(
			"|w(a(m))| is a natural number",
			"&num_of_int(abs(w(a(m)))) = abs(w(a(m)))",
			ByArith(int_embed.NumOfIntSection.At(arg.TermAs[Int]("abs(w(a(m)))"))))
		arg.Take(arg.TermAs[Nat]("num_of_int(abs(w(a(m))))"))
		arg.Take(m)
		i := arg.FixAs[Nat]("i")
		late := arg.Assume()
		step := arg.Have(
			"a(i) − a(m) lies in the unit ball",
			"F.sub(a(i), a(m)) ∈ adic_ball(F, w, 0)",
			By(near.At(i, m), late, nat_order.LessEqRefl))
		steps := arg.Conjuncts(
			arg.Unfolded(step, AdicBallDef),
			"a(i) − a(m) lies in F",
			"a(i) − a(m) is zero or of order at least 0")
		am := arg.MemberOf[on.F](arg.TermAs[Complex]("a(m)"), as[0].At(m))
		dm := arg.MemberOf[on.F](arg.TermAs[Complex]("F.sub(a(i), a(m))"), steps[0])
		arg.Show(
			"a(i) = a(m) + (a(i) − a(m)), each zero or of order at least −|w(a(m))|",
			ByArith(
				F,
				cast,
				steps[1],
				as[0].At(i),
				parts[0],
				valuation_order.OrderSumBound.Read(F).At(
					w, arg.TermAs[Int]("-int_of_num(num_of_int(abs(w(a(m)))))"), am, dm)))
	}),
})}

// AdicCauchyProduct — the termwise product of two Cauchy sequences is
// Cauchy: with a eventually of order at least −k and b of order at least
// −l, the difference a(i)b(i) − a(j)b(j) = a(i)(b(i) − b(j)) +
// (a(i) − a(j))b(j) is small once b is within the ball of radius n + k and
// a within the ball of radius n + l.
var AdicCauchyProduct = adicCauchyProductThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyProduct",
	Key:  "prop_1630e5ae87d90447",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"a ∈ adic_cauchy(F, w)",
			"b ∈ adic_cauchy(F, w)",
		},
		Conclusion: "(λi:num. F.mul(a(i), b(i))) ∈ adic_cauchy(F, w)",
	}, func(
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
			"b is Cauchy")
		ring := field.RingOn.Read(F)
		_, _, aBounded := arg.Unpack2As[Nat, Nat](
			GroupPremises(parts[0], parts[1], AdicCauchyBounded.Read(F).At(w, a)), "k", "m₁")
		_, _, bBounded := arg.Unpack2As[Nat, Nat](
			GroupPremises(parts[0], parts[2], AdicCauchyBounded.Read(F).At(w, b)), "l", "m₂")
		as := cauchyParts(arg, parts[1])
		bs := cauchyParts(arg, parts[2])
		terms := arg.Have(
			"the products lie in F",
			"∀i:num. F.mul(a(i), b(i)) ∈ F.carrier",
			By(comm_ring.MulIn.Read(ring), as[0], bs[0]))
		near := arg.Have(
			"past the bounds and the moduli at n + l and n + k, the products are within the ball",
			"∀n:num. ∃m:num. ∀i j:num. "+
				"    m ≤ i ∧ m ≤ j ⇒ F.sub(F.mul(a(i), b(i)), F.mul(a(j), b(j))) ∈ adic_ball(F, w, n)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("n")
				_, aNear := c.UnpackAs[Nat](as[1].At(c.TermAs[Nat]("n + l")), "m₃")
				_, bNear := c.UnpackAs[Nat](bs[1].At(c.TermAs[Nat]("n + k")), "m₄")
				c.Take(c.TermAs[Nat]("m₁ + m₂ + m₃ + m₄"))
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				late := c.Assume()
				past := c.Have(
					"i and j are past every index chosen",
					"m₁ ≤ i ∧ m₂ ≤ j ∧ m₃ ≤ i ∧ m₃ ≤ j ∧ m₄ ≤ i ∧ m₄ ≤ j",
					ByArith(late))
				da := c.Conjuncts(
					c.Unfolded(c.Have(
						"a(i) − a(j) lies in the ball of radius n + l",
						"F.sub(a(i), a(j)) ∈ adic_ball(F, w, n + l)",
						By(aNear.At(i, j), past)), AdicBallDef),
					"a(i) − a(j) lies in F",
					"a(i) − a(j) is zero or of order at least n + l")
				db := c.Conjuncts(
					c.Unfolded(c.Have(
						"b(i) − b(j) lies in the ball of radius n + k",
						"F.sub(b(i), b(j)) ∈ adic_ball(F, w, n + k)",
						By(bNear.At(i, j), past)), AdicBallDef),
					"b(i) − b(j) lies in F",
					"b(i) − b(j) is zero or of order at least n + k")
				ai := c.MemberOf[on.F](a.Apply(i), as[0].At(i))
				bj := c.MemberOf[on.F](b.Apply(j), bs[0].At(j))
				dam := c.MemberOf[on.F](c.TermAs[Complex]("F.sub(a(i), a(j))"), da[0])
				dbm := c.MemberOf[on.F](c.TermAs[Complex]("F.sub(b(i), b(j))"), db[0])
				first := c.Have(
					"a(i)(b(i) − b(j)) has order at least −k + (n + k) = n",
					"F.mul(a(i), F.sub(b(i), b(j))) = F.zero ∨ &n ≤ w(F.mul(a(i), F.sub(b(i), b(j))))",
					ByArith(
						aBounded.At(i),
						past,
						db[1],
						parts[0],
						valuation_order.OrderProductBound.Read(F).At(
							w, c.TermAs[Int]("-&k"), c.TermAs[Int]("&(n + k)"), ai, dbm)))
				second := c.Have(
					"(a(i) − a(j))b(j) has order at least (n + l) − l = n",
					"F.mul(F.sub(a(i), a(j)), b(j)) = F.zero ∨ &n ≤ w(F.mul(F.sub(a(i), a(j)), b(j)))",
					ByArith(
						bBounded.At(j),
						past,
						da[1],
						parts[0],
						valuation_order.OrderProductBound.Read(F).At(
							w, c.TermAs[Int]("&(n + l)"), c.TermAs[Int]("-&l"), dam, bj)))
				split := c.Have(
					"a(i)b(i) − a(j)b(j) = a(i)(b(i) − b(j)) + (a(i) − a(j))b(j), all in F",
					"F.sub(F.mul(a(i), b(i)), F.mul(a(j), b(j))) = "+
						"F.add(F.mul(a(i), F.sub(b(i), b(j))), F.mul(F.sub(a(i), a(j)), b(j))) ∧ "+
						"F.sub(F.mul(a(i), b(i)), F.mul(a(j), b(j))) ∈ F.carrier ∧ "+
						"F.mul(a(i), F.sub(b(i), b(j))) ∈ F.carrier ∧ "+
						"F.mul(F.sub(a(i), a(j)), b(j)) ∈ F.carrier",
					ByArith(
						F,
						ai,
						bj,
						as[0].At(j),
						bs[0].At(i),
						comm_ring.MulIn.Read(ring),
						comm_ring.SubIn.Read(ring)))
				pieces := c.Conjuncts(
					split,
					"the difference splits in two",
					"the difference lies in F",
					"the first piece lies in F",
					"the second piece lies in F")
				p1 := c.MemberOf[on.F](c.TermAs[Complex]("F.mul(a(i), F.sub(b(i), b(j)))"), pieces[2])
				p2 := c.MemberOf[on.F](c.TermAs[Complex]("F.mul(F.sub(a(i), a(j)), b(j))"), pieces[3])
				c.Show(
					"the sum of the two pieces is zero or of order at least n",
					Simp(Fwd(AdicBallDef)),
					By(
						pieces[0],
						pieces[1],
						first,
						second,
						parts[0],
						valuation_order.OrderSumBound.Read(F).At(w, c.TermAs[Int]("&n"), p1, p2)))
			}))
		arg.Show(
			"a sequence in F with the Cauchy property",
			Simp(Fwd(AdicCauchyDef)),
			By(terms, near))
	}),
})}

// AdicCauchyRing — the Cauchy sequences form a subring of the termwise ring
// of sequences: they lie in F termwise, hold the constants 0 and 1, and are
// closed under sums, negatives and products.
var AdicCauchyRing = adicCauchyRingThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchyRing",
	Key:  "prop_6e6475c1dae1d910",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{"valuation_order(field_ring(F), w)"},
		Conclusion: "comm_ring_on(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)))",
	}, func(arg *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], order Fact) {
		ring := field.RingOn.Read(F)
		inF := arg.Have(
			"a Cauchy sequence lies in F termwise",
			"∀a:num → complex. a ∈ adic_cauchy(F, w) ⇒ ∀i:num. a(i) ∈ F.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("a")
				b.Show(
					"its terms lie in F",
					By(b.Unfolded(b.Assume(), AdicCauchyDef)))
			}))
		units := arg.Have(
			"the constants 0 and 1 are Cauchy",
			"(λi:num. F.zero) ∈ adic_cauchy(F, w) ∧ (λi:num. F.one) ∈ adic_cauchy(F, w)",
			By(
				AdicCauchyConstant.Read(F).At(
					w, arg.MemberOf[on.F](arg.TermAs[Complex]("F.zero"), comm_ring.ZeroIn.Read(ring))),
				AdicCauchyConstant.Read(F).At(
					w, arg.MemberOf[on.F](arg.TermAs[Complex]("F.one"), comm_ring.OneIn.Read(ring)))))
		closed := arg.Have(
			"sums, products and negatives of Cauchy sequences are Cauchy",
			Statement{
				Binders:    "∀a b:num → complex.",
				Hypotheses: []string{"a ∈ adic_cauchy(F, w)", "b ∈ adic_cauchy(F, w)"},
				Conclusion: "(λi:num. F.add(a(i), b(i))) ∈ adic_cauchy(F, w) ∧ " +
					"(λi:num. F.mul(a(i), b(i))) ∈ adic_cauchy(F, w) ∧ " +
					"(λi:num. F.neg(a(i))) ∈ adic_cauchy(F, w)",
			},
			By(F, order, AdicCauchySum, AdicCauchyProduct, AdicCauchyNegation))
		arg.Show(
			"a subset of the ring of sequences closed under its operations",
			By(
				inF,
				closed,
				units,
				AdicSequenceRingDef,
				set_basic.SubsetDef,
				comm_ring.ClosedSubsetRingOn.Read(AdicSequenceRingOn.Read(F)).At(
					arg.TermAs[Set[Fun[Nat, Complex]]]("adic_cauchy(F, w)"))))
	}),
})}
