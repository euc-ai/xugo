// adic_ball.go — the balls about zero of an integer order on a field: the
// closed unit ball is a subring with the open unit ball a prime ideal of it,
// and every ball is an additive monoid of the field.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// ballParts reads a membership x ∈ adic_ball(F, w, n) as its two
// conditions: x lies in F, and x is zero or of order at least n.
func ballParts(a *Argument, inBall Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(inBall, AdicBallDef),
		"it lies in the field",
		"it is zero or of order at least the radius")
}

// AdicBallSubring — under a valuation w of F, the closed unit ball is a
// subring of F, and the open unit ball a prime ideal of it. The closed ball
// holds 0 and 1, of order 0, and is closed under sums, negatives and
// products, orders adding under products; the open ball is an ideal of it
// for the same reasons and misses 1; and a product of two elements of order
// 0 has order 0.
var AdicBallSubring = adicBallSubringThm{family.Add(registry.ProofEntry{
	Name: "AdicBallSubring",
	Key:  "prop_e2d53ba53c47b68a",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀w:(A → int).",
		Hypotheses: []string{"valuation_order(field_ring(F), w)"},
		Conclusion: "subring(field_ring(F), adic_ball(F, w, 0)) ∧ " +
			"prime_ideal(restrict_ring(field_ring(F), adic_ball(F, w, 0)), adic_ball(F, w, 1))",
	}, func(a *Argument, F field.FieldFact[on.F], w *Arrow[A, Int], valuation Fact) {
		ring := field.RingOn.Read(F)
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		unit := a.Have(
			"one is nonzero, of order 0",
			"F.one ≠ F.zero ∧ w(F.one) = &0",
			By(valuation, field.OneNotZeroOn.Read(F), valuation_order.InverseOrder.Read(F)))
		order := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
		closed := a.Have(
			"the closed unit ball is a subring of F",
			"subring(field_ring(F), adic_ball(F, w, 0))",
			Simp(Fwd(comm_ring.SubringDef.Inst[A]())),
			SplitConjAll(
				Case(
					"it lies in F",
					BySets(AdicBallDef)),
				Case(
					"it holds 0",
					Simp(Fwd(AdicBallDef)),
					By(comm_ring.ZeroIn.Read(ring))),
				Case(
					"it holds 1, of order 0",
					Simp(Fwd(AdicBallDef)),
					ByArith(unit, comm_ring.OneIn.Read(ring))),
				Case(
					"it holds sums",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball")
						b.Show(
							"a ball is closed under sums",
							By(valuation, in[0], in[1], AdicBallClosed.Read(F).At(w, zero, x, y)))
					})),
				Case(
					"it holds negatives",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						in := b.Assume()
						b.Show(
							"a ball is closed under negatives",
							By(valuation, in, AdicBallClosed.Read(F).At(w, zero, x, x)))
					})),
				Case(
					"it holds products, orders adding",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball")
						xParts := ballParts(b, in[0])
						yParts := ballParts(b, in[1])
						xm := b.MemberOf[on.F](x, xParts[0])
						ym := b.MemberOf[on.F](y, yParts[0])
						b.Do(Simp(Fwd(AdicBallDef)))
						b.Show(
							"xy lies in F and is zero or of order at least 0 + 0",
							By(
								valuation,
								xParts[1],
								yParts[1],
								valuation_order.OrderProductBound.Read(F).At(w, b.TermAs[Int]("&0"), b.TermAs[Int]("&0"), xm, ym),
								comm_ring.MulIn.Read(ring).At(xm, ym)))
					}))))
		ideal := a.Have(
			"the open unit ball is an ideal of the closed one",
			"ring_ideal(restrict_ring(field_ring(F), adic_ball(F, w, 0)), adic_ball(F, w, 1))",
			Simp(Fwd(ring_ideal.RingIdealDef.Inst[A]()), Fwd(module_record.RestrictRingDef)),
			SplitConjAll(
				Case(
					"it lies in the closed ball, the balls shrinking as the radius grows",
					BySets(
						a.Have(
							"0 ≤ 1",
							"0 ≤ 1",
							ByArith()),
						At(AdicBallMono, a.TermAs[FieldOps[A]]("F"), w, zero, one))),
				Case(
					"it holds 0",
					Simp(Fwd(AdicBallDef)),
					By(comm_ring.ZeroIn.Read(ring))),
				Case(
					"it holds sums",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball")
						b.Show(
							"a ball is closed under sums",
							By(valuation, in[0], in[1], AdicBallClosed.Read(F).At(w, one, x, y)))
					})),
				Case(
					"it holds the multiples of its points by the closed ball",
					Derive(func(b *Argument) {
						r := b.FixAs[A]("r")
						x := b.FixAs[A]("x")
						in := b.Conjuncts(
							b.Assume(),
							"r lies in the closed ball",
							"x lies in the open ball")
						rParts := ballParts(b, in[0])
						xParts := ballParts(b, in[1])
						rm := b.MemberOf[on.F](r, rParts[0])
						xm := b.MemberOf[on.F](x, xParts[0])
						b.Do(Simp(Fwd(AdicBallDef)))
						b.Show(
							"rx lies in F and is zero or of order at least 0 + 1",
							By(
								valuation,
								rParts[1],
								xParts[1],
								valuation_order.OrderProductBound.Read(F).At(w, b.TermAs[Int]("&0"), b.TermAs[Int]("&1"), rm, xm),
								comm_ring.MulIn.Read(ring).At(rm, xm)))
					}))))
		a.Show(
			"the closed unit ball is a subring, and the open one a prime ideal of it",
			Simp(Fwd(ring_ideal.PrimeIdealDef.Inst[A]()), Fwd(module_record.RestrictRingDef)),
			SplitConjAll(
				Case(
					"the closed ball is a subring",
					By(closed)),
				Case(
					"the open ball is an ideal of it",
					By(ideal, module_record.RestrictRingDef)),
				Case(
					"it misses 1, of order 0",
					Simp(Fwd(AdicBallDef)),
					ByArith(unit)),
				Case(
					"a product of two elements of order 0 has order 0",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the closed ball",
							"y lies in the closed ball",
							"xy lies in the open ball")
						xParts := ballParts(b, in[0])
						yParts := ballParts(b, in[1])
						xyParts := ballParts(b, in[2])
						b.Do(Simp(Fwd(AdicBallDef)))
						b.Show(
							"were x and y both nonzero of order 0, xy would be nonzero of order 0",
							ByArith(F, order.At(x, y), xParts[0], yParts[0], xParts[1], yParts[1], xyParts[1]))
					}))))
	}),
})}

// AdicBallMonoid — a ball about zero is an additive monoid of the field: it
// holds 0 and the sums of its points, and the field's sum is commutative,
// associative and has 0 for identity on it.
var AdicBallMonoid = adicBallMonoidThm{family.Add(registry.ProofEntry{
	Name: "AdicBallMonoid",
	Key:  "prop_b835f1135627a17f",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀w:(A → int). ∀n:num.",
		Hypotheses: []string{"valuation_order(field_ring(F), w)"},
		Conclusion: "comm_monoid_on(adic_ball(F, w, n), F.add, F.zero)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		w *Arrow[A, Int],
		n *Expr[Nat],
		valuation Fact,
	) {
		ring := field.RingOn.Read(F)
		inField := a.Have(
			"the ball lies in F",
			"∀x:A. x ∈ adic_ball(F, w, n) ⇒ x ∈ F.carrier",
			BySets(AdicBallDef))
		a.Show(
			"it holds 0 and sums, on which the field's addition is a commutative monoid",
			Simp(Fwd(comm_monoid.CommMonoidOn)),
			SplitConjAll(
				Case(
					"it holds 0",
					Simp(Fwd(AdicBallDef)),
					By(comm_ring.ZeroIn.Read(ring))),
				Case(
					"it holds sums",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball")
						b.Show(
							"a ball is closed under sums",
							By(valuation, in[0], in[1], AdicBallClosed.Read(F).At(w, n, x, y)))
					})),
				Case(
					"addition commutes",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						b.FixAs[A]("y")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball")
						b.Show(
							"in F",
							ByArith(F, inField, in[0], in[1]))
					})),
				Case(
					"addition associates",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						b.FixAs[A]("y")
						b.FixAs[A]("z")
						in := b.Conjuncts(
							b.Assume(),
							"x lies in the ball",
							"y lies in the ball",
							"z lies in the ball")
						b.Show(
							"in F",
							ByArith(F, inField, in[0], in[1], in[2]))
					})),
				Case(
					"0 is the identity",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						in := b.Assume()
						b.Show(
							"in F",
							ByArith(F, inField, in))
					}))))
	}),
})}
