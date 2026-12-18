// series.go — series in a field with an integer valuation: partial sums and
// tails in a ball, a convergent series scaled, shifted and raised to a power,
// the Cauchy product of two series, and a triangular double series summed by
// its rows.

package valued_series

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// TailSumInBall — when every term past N lies in the r-th ball of a valued
// field, so does every partial sum past N less the one up to N. By induction
// on the length d of the tail: the tail of length d + 1 is the tail of length
// d plus one more term, and the ball is closed under addition.
var TailSumInBall = tailSumInBallThm{family.Add(registry.ProofEntry{
	Name: "TailSumInBall",
	Key:  "prop_72f9a010449be624",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀t:(num → complex). ∀r N d:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. t(i) ∈ L.carrier",
			"∀i:num. N < i ⇒ t(i) ∈ adic_ball(L, v, r)",
		},
		Conclusion: "L.sub(field_partial_sum(L, t, N + d), field_partial_sum(L, t, N)) ∈ " +
			"adic_ball(L, v, r)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow[Nat, Complex],
		r, N *Expr[Nat],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"v is an order",
			"every term lies in L",
			"every term past N lies in the ball")
		d := ext.As[Nat](a.Binder("d"))
		a.Induct(d)
		a.Base(
			"the empty tail is 0, which lies in every ball",
			Simp(Fwd(nat_arith.AddZero), Fwd(field_completion.AdicBallDef)),
			ByArith(
				comm_ring.SubIn.Read(field.RingOn.Read(L)),
				parts[1],
				field.FieldRingDef,
				field.PartialSumIn.Read(L).At(t, N)))
		a.Step(
			"the tail of length d + 1 is the tail of length d plus the term t(N + d + 1)",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.AddSuc), Fwd(nat_arith.Add1)))
				peel := b.Have(
					"the sum up to N + d + 1 adds the term t(N + d + 1) to the sum up to N + d",
					"field_partial_sum(L, t, N + d + 1) = L.add(t(N + d + 1), field_partial_sum(L, t, N + d))",
					By(L, parts[1], field.PartialSumStep.Read(L).At(t, b.TermAs[Nat]("N + d"))))
				longer := b.Have(
					"so the longer tail is the shorter one plus that term",
					"L.sub(field_partial_sum(L, t, N + d + 1), field_partial_sum(L, t, N)) = "+
						"L.add(t(N + d + 1), L.sub(field_partial_sum(L, t, N + d), field_partial_sum(L, t, N)))",
					ByArith(
						L,
						parts[1],
						parts[1].At(b.TermAs[Nat]("N + d + 1")),
						peel,
						field.PartialSumIn.Read(L).At(t, N),
						field.PartialSumIn.Read(L).At(t, b.TermAs[Nat]("N + d")),
						field.PartialSumIn.Read(L).At(t, b.TermAs[Nat]("N + d + 1"))))
				b.Do(longer.Rw())
				b.Show(
					"the term lies in the ball, as N < N + d + 1, and the ball is closed under addition",
					ByArith(
						L,
						parts[2].At(b.TermAs[Nat]("N + d + 1")),
						ih,
						parts[0],
						field_completion.AdicBallClosed.Read(L).At(
							v,
							r,
							b.TermAs[Complex]("t(N + d + 1)"),
							b.TermAs[Complex]("L.sub(field_partial_sum(L, t, N + d), field_partial_sum(L, t, N))"))))
			})
	}),
})}

// PartialSumInBall — when every term of a sequence lies in the r-th ball of a
// valued field, so does every partial sum: the sum up to k is the first term
// plus the tail past it, both in the ball (TailSumInBall), and the ball is
// closed under addition.
var PartialSumInBall = partialSumInBallThm{family.Add(registry.ProofEntry{
	Name: "PartialSumInBall",
	Key:  "prop_6971b1b0fa8c5a21",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀t:(num → complex). ∀r k:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. t(i) ∈ adic_ball(L, v, r)",
		},
		Conclusion: "field_partial_sum(L, t, k) ∈ adic_ball(L, v, r)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow[Nat, Complex],
		r *Expr[Nat],
		h Fact,
		k *Expr[Nat],
	) {
		parts := a.Conjuncts(
			h,
			"v is an order",
			"every term lies in the ball")
		terms := a.Have(
			"every term lies in L",
			"∀i:num. t(i) ∈ L.carrier",
			a.ForEach(func(i *Expr[Nat]) Action {
				return BySets(parts[1].At(i), field_completion.AdicBallDef)
			}))
		zero := a.TermAs[Nat]("0")
		tail := a.Have(
			"the sum up to k less the first term is the tail past 0, in the ball",
			"L.sub(field_partial_sum(L, t, k), field_partial_sum(L, t, 0)) ∈ adic_ball(L, v, r)",
			By(
				parts[0],
				terms,
				a.Have(
					"every term past 0 lies in the ball",
					"∀i:num. 0 < i ⇒ t(i) ∈ adic_ball(L, v, r)",
					By(parts[1])),
				nat_arith.AddLeftZeroClause,
				TailSumInBall.Read(L).At(v, t, r, zero, k)))
		a.Show(
			"the sum up to k is t(0) plus that tail",
			ByArith(
				L,
				terms,
				tail,
				parts[0],
				field.PartialSumFirst.Read(L).At(t),
				field.PartialSumIn.Read(L).At(t, k),
				parts[1].At(zero),
				field_completion.AdicBallClosed.Read(L).At(
					v,
					r,
					a.TermAs[Complex]("t(0)"),
					a.TermAs[Complex]("L.sub(field_partial_sum(L, t, k), t(0))"))))
	}),
})}

// SeriesRemainderInBall — when every term of a convergent series past N lies
// in the r-th ball of a valued field, so does its sum less the partial sum up
// to N. Far enough out the partial sums lie within the ball of the sum, and
// the tail from N to there lies in the ball term by term.
var SeriesRemainderInBall = seriesRemainderInBallThm{family.Add(registry.ProofEntry{
	Name: "SeriesRemainderInBall",
	Key:  "prop_cc4638bcc1e53e3a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀t:(num → complex). ∀s:complex. ∀r N:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. t(i) ∈ L.carrier",
			"∀i:num. N < i ⇒ t(i) ∈ adic_ball(L, v, r)",
			"adic_series(L, v, t, s)",
		},
		Conclusion: "L.sub(s, field_partial_sum(L, t, N)) ∈ adic_ball(L, v, r)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow[Nat, Complex],
		s *Expr[Complex],
		r, N *Expr[Nat],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"v is an order",
			"every term lies in L",
			"every term past N lies in the ball",
			"the series sums to s")
		sum := a.Conjuncts(
			a.Unfolded(a.Unfolded(parts[3], AdicSeriesDef), field_completion.AdicConvergesDef),
			"s lies in L",
			"the partial sums tend to s")
		M, near := a.ObtainAs[Nat](
			"from some M on, the partial sums lie within the r-th ball of s",
			"∃M:num. ∀n:num. M ≤ n ⇒ L.sub(s, field_partial_sum(L, t, n)) ∈ adic_ball(L, v, r)",
			By(sum[1].At(r)))
		far := a.TermAs[Nat]("N + M")
		head := a.Have(
			"in particular the partial sum up to N + M",
			"L.sub(s, field_partial_sum(L, t, N + M)) ∈ adic_ball(L, v, r)",
			ByArith(near.At(far)))
		tail := a.Have(
			"the tail from N to N + M lies in the ball, term by term",
			"L.sub(field_partial_sum(L, t, N + M), field_partial_sum(L, t, N)) ∈ adic_ball(L, v, r)",
			By(L, parts[1], parts[2], parts[0], TailSumInBall.Read(L).At(v, t, r, N, M)))
		split := a.Have(
			"s less the partial sum up to N is the sum of the two",
			"L.sub(s, field_partial_sum(L, t, N)) = "+
				"L.add(L.sub(s, field_partial_sum(L, t, N + M)), "+
				"    L.sub(field_partial_sum(L, t, N + M), field_partial_sum(L, t, N)))",
			ByArith(
				L,
				parts[1],
				sum[0],
				field.PartialSumIn.Read(L).At(t, N),
				field.PartialSumIn.Read(L).At(t, far)))
		a.Show(
			"and the ball is closed under addition",
			By(
				L,
				split,
				head,
				tail,
				parts[0],
				field_completion.AdicBallClosed.Read(L).At(
					v,
					r,
					a.TermAs[Complex]("L.sub(s, field_partial_sum(L, t, N + M))"),
					a.TermAs[Complex]("L.sub(field_partial_sum(L, t, N + M), field_partial_sum(L, t, N))"))))
	}),
})}

// SingleTermSeries — in a field, the series whose only nonzero term is x, at
// index j, sums to x for any order: from j on its partial sums are x, so x
// less them is 0, which lies in every ball.
var SingleTermSeries = singleTermSeriesThm{family.Add(registry.ProofEntry{
	Name: "SingleTermSeries",
	Key:  "prop_37628bd8f25cdb06",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(complex). ∀v:(complex → int). ∀x:complex. ∀j:num.",
		Hypotheses: []string{"x ∈ L.carrier"},
		Conclusion: "adic_series(L, v, λm:num. COND(m = j, x, L.zero), x)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		x *Expr[Complex],
		j *Expr[Nat],
		xIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		a.Show(
			"x lies in L, and the partial sums tend to it",
			Simp(Fwd(AdicSeriesDef), Fwd(field_completion.AdicConvergesDef)),
			Derive(func(b *Argument) {
				tends := b.Have(
					"from j on x less the partial sums is 0, which lies in every ball",
					"∀r:num. ∃N:num. ∀n:num. "+
						"    N ≤ n ⇒ "+
						"    L.sub(x, field_partial_sum(L, λm:num. COND(m = j, x, L.zero), n)) ∈ adic_ball(L, v, r)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("r")
						c.Take(j)
						n := c.FixAs[Nat]("n")
						late := c.Assume()
						sum := c.Have(
							"the partial sum up to n ≥ j has the single nonzero term x",
							"field_partial_sum(L, λm:num. COND(m = j, x, L.zero), n) = x",
							Simp(Fwd(field.FieldPartialSumDef)),
							By(
								late,
								xIn,
								comm_ring.ZeroIn.Read(fieldRing),
								num_segment.FiniteBelow.At(n),
								finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(fieldRing)).At(
									c.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
									j,
									c.TermAs[Fun[Nat, Complex]]("λm:num. COND(m = j, x, L.zero)"))))
						c.Do(sum.Rw())
						c.Show(
							"x less x is 0, which lies in every ball",
							Simp(Fwd(field_completion.AdicBallDef)),
							ByArith(L, xIn, comm_ring.ZeroIn.Read(fieldRing)))
					}))
				b.Show(
					"x lies in L",
					By(xIn, tends))
			}))
	}),
})}

// SeriesScale — in a valued field, when a series sums to s, the series
// scaled termwise by c sums to cs: the partial sums scale by c, and where s
// less a partial sum lies in the (r + |v(c)|)-th ball, c times it lies in the
// r-th, the order of a product being the sum of the orders of its factors.
var SeriesScale = seriesScaleThm{family.Add(registry.ProofEntry{
	Name: "SeriesScale",
	Key:  "prop_d13498e20760b9b6",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀t:(num → complex). ∀s c:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. t(i) ∈ L.carrier",
			"c ∈ L.carrier",
			"adic_series(L, v, t, s)",
		},
		Conclusion: "adic_series(L, v, λi:num. L.mul(c, t(i)), L.mul(c, s))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow[Nat, Complex],
		s, c *Expr[Complex],
		order, terms, cIn, series Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		limit := a.Conjuncts(
			a.Unfolded(a.Unfolded(series, AdicSeriesDef), field_completion.AdicConvergesDef),
			"s lies in L",
			"the partial sums tend to s")
		scaled := a.Have(
			"the partial sums of the scaled series are c times those of the series",
			"∀k:num. field_partial_sum(L, λi:num. L.mul(c, t(i)), k) = L.mul(c, field_partial_sum(L, t, k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"c passes out of a finite sum",
					Simp(Fwd(field.FieldPartialSumDef)),
					By(
						terms,
						cIn,
						num_segment.FiniteBelow.At(k),
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
							b.TermAs[Set[Nat]]("{i:num | i ≤ k}"),
							c,
							t)))
			}))
		cm := a.MemberOf[on.L](c, cIn)
		tends := a.Have(
			"cs less the partial sums of the scaled series tends to zero",
			"∀r:num. ∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ "+
				"    L.sub(L.mul(c, s), field_partial_sum(L, λi:num. L.mul(c, t(i)), n)) ∈ adic_ball(L, v, r)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				N, near := b.UnpackAs[Nat](limit[1].At(b.TermAs[Nat]("r + num_of_int(|v(c)|)")), "N")
				b.Take(N)
				n := b.FixAs[Nat]("n")
				late := b.Assume()
				factor := b.Have(
					"cs less the partial sum of the scaled series is c times s less the partial sum of the series",
					"L.sub(L.mul(c, s), field_partial_sum(L, λi:num. L.mul(c, t(i)), n)) = "+
						"L.mul(c, L.sub(s, field_partial_sum(L, t, n)))",
					ByArith(L, scaled.At(n), terms, cIn, limit[0], field.PartialSumIn.Read(L).At(t, n)))
				b.Do(factor.Rw())
				distance := b.Conjuncts(
					b.Simplified(GroupPremises(late, near.At(n)), Fwd(field_completion.AdicBallDef)),
					"s less the partial sum lies in L",
					"and is zero or of order at least r + |v(c)|")
				difference := b.TermAs[Complex]("L.sub(s, field_partial_sum(L, t, n))")
				b.Show(
					"so c times it is zero or of order at least v(c) + r + |v(c)|, which is at least r",
					Simp(Fwd(field_completion.AdicBallDef)),
					ByArith(
						order,
						cIn,
						distance[0],
						distance[1],
						comm_ring.MulIn.Read(fieldRing).AsFact().At(c, difference),
						valuation_order.OrderProductBound.Read(L).AsFact().At(
							v,
							v.Apply(c),
							b.TermAs[Int]("&(r + num_of_int(|v(c)|))"),
							c,
							difference),
						int_embed.NumOfIntSection.At(b.TermAs[Int]("|v(c)|")),
						int_ring.AbsNonneg.At(v.Apply(c))))
			}))
		a.Show(
			"cs lies in L, and the partial sums of the scaled series tend to it",
			Simp(Fwd(AdicSeriesDef), Fwd(field_completion.AdicConvergesDef)),
			By(comm_ring.MulIn.Read(fieldRing).At(cm, a.MemberOf[on.L](s, limit[0])), tends))
	}),
})}

// SeriesFirstTerm — in a valued field, let s agree with t except that its
// first term is 0. Then t sums to y exactly when s sums to y − t(0): the
// partial sums of s are those of t less t(0), so the two series have the same
// remainders.
var SeriesFirstTerm = seriesFirstTermThm{family.Add(registry.ProofEntry{
	Name: "SeriesFirstTerm",
	Key:  "prop_f5739305fe936cae",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀s t:(num → complex). ∀y:complex.",
		Hypotheses: []string{
			"∀i:num. t(i) ∈ L.carrier",
			"∀i:num. s(i) = COND(i = 0, L.zero, t(i))",
			"y ∈ L.carrier",
		},
		Conclusion: "adic_series(L, v, t, y) ⇔ adic_series(L, v, s, L.sub(y, t(0)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		s, t *Arrow[Nat, Complex],
		y *Expr[Complex],
		tIn, sTerms, yIn Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		first := t.Apply(a.TermAs[Nat]("0"))
		sIn := a.Have(
			"every term of s lies in L",
			"∀i:num. s(i) ∈ L.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"it is 0 or a term of t",
					By(sTerms.At(i), tIn.At(i), comm_ring.ZeroIn.Read(fieldRing)))
			}))
		partial := a.Have(
			"the partial sums of s are those of t less t(0)",
			"∀k:num. field_partial_sum(L, s, k) = L.sub(field_partial_sum(L, t, k), t(0))",
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"up to 0 they are s(0) = 0 and t(0)",
					ByArith(
						L,
						sTerms.At(b.TermAs[Nat]("0")),
						sIn,
						tIn,
						field.PartialSumFirst.Read(L).At(s),
						field.PartialSumFirst.Read(L).At(t)))
				b.Step(
					"one more term on each side, and s(k + 1) = t(k + 1)",
					func(c *Argument, ih Fact) {
						k := c.TermAs[Nat]("k")
						next := c.TermAs[Nat]("k + 1")
						c.Show(
							"the new terms agree",
							Simp(Fwd(nat_arith.Add1)),
							GroupPremises(sIn, field.PartialSumStep.Read(L).At(s, k)).Rw(),
							GroupPremises(tIn, field.PartialSumStep.Read(L).At(t, k)).Rw(),
							ih.Rw(),
							ByArith(L, sTerms.At(next), sIn.At(next), tIn, field.PartialSumIn.Read(L).At(t, k)))
					})
			}))
		remainder := a.Have(
			"so y − t(0) less a partial sum of s is y less that of t",
			"∀n:num. L.sub(L.sub(y, t(0)), field_partial_sum(L, s, n)) = L.sub(y, field_partial_sum(L, t, n))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"t(0) cancels",
					partial.At(n).Rw(),
					ByArith(L, tIn, yIn, field.PartialSumIn.Read(L).At(t, n)))
			}))
		a.Show(
			"the two series have the same remainders, and both y and y − t(0) lie in L",
			Simp(Fwd(AdicSeriesDef), Fwd(field_completion.AdicConvergesDef), Fwd(remainder)),
			By(yIn, tIn.At(a.TermAs[Nat]("0")), comm_ring.SubIn.Read(fieldRing).AsFact().At(y, first)))
	}),
})}

// AdicBallProduct — under a valuation the product of a point of the m-th
// ball and a point of the n-th ball lies in the (m + n)-th ball: the order of
// a product is the sum of the orders of its factors.
var AdicBallProduct = adicBallProductThm{family.Add(registry.ProofEntry{
	Name: "AdicBallProduct",
	Key:  "prop_5bd42da322d2d5f0",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀m n:num. ∀x y:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"x ∈ adic_ball(L, v, m)",
			"y ∈ adic_ball(L, v, n)",
		},
		Conclusion: "L.mul(x, y) ∈ adic_ball(L, v, m + n)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		m, n *Expr[Nat],
		x, y *Expr[Complex],
		order, xBall, yBall Fact,
	) {
		xs := a.Conjuncts(
			a.Simplified(xBall, Fwd(field_completion.AdicBallDef)),
			"x lies in L",
			"x is zero or of order at least m")
		ys := a.Conjuncts(
			a.Simplified(yBall, Fwd(field_completion.AdicBallDef)),
			"y lies in L",
			"y is zero or of order at least n")
		xm := a.MemberOf[on.L](x, xs[0])
		ym := a.MemberOf[on.L](y, ys[0])
		a.Show(
			"xy lies in L, and is zero or of order at least m + n",
			Simp(Fwd(field_completion.AdicBallDef)),
			ByArith(
				comm_ring.MulIn.Read(field.RingOn.Read(L)).At(xm, ym),
				order,
				xs[1],
				ys[1],
				valuation_order.OrderProductBound.Read(L).At(v, a.TermAs[Int]("&m"), a.TermAs[Int]("&n"), xm, ym)))
	}),
})}

// PartialSumsCauchy — the partial sums of a convergent series in a valued
// field are Cauchy: past the index from which they lie within the r-th ball
// of the sum, any two of them lie within the r-th ball of each other.
var PartialSumsCauchy = partialSumsCauchyThm{family.Add(registry.ProofEntry{
	Name: "PartialSumsCauchy",
	Key:  "prop_24a6a95154f95867",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀t:(num → complex). ∀y:complex. ∀r:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. t(i) ∈ L.carrier",
			"adic_series(L, v, t, y)",
		},
		Conclusion: "∃N:num. ∀m n:num. " +
			"    N ≤ m ∧ N ≤ n ⇒ " +
			"    L.sub(field_partial_sum(L, t, n), field_partial_sum(L, t, m)) ∈ adic_ball(L, v, r)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow[Nat, Complex],
		y *Expr[Complex],
		r *Expr[Nat],
		order, terms, series Fact,
	) {
		limit := a.Conjuncts(
			a.Unfolded(a.Unfolded(series, AdicSeriesDef), field_completion.AdicConvergesDef),
			"y lies in L",
			"the partial sums tend to y")
		N, near := a.UnpackAs[Nat](limit[1].At(r), "N")
		a.Take(N)
		m := a.FixAs[Nat]("m")
		n := a.FixAs[Nat]("n")
		late := a.Assume()
		split := a.Have(
			"the difference of two partial sums is the difference of their distances from y",
			"L.sub(field_partial_sum(L, t, n), field_partial_sum(L, t, m)) = "+
				"L.sub(L.sub(y, field_partial_sum(L, t, m)), L.sub(y, field_partial_sum(L, t, n)))",
			ByArith(
				L,
				terms,
				limit[0],
				field.PartialSumIn.Read(L).At(t, n),
				field.PartialSumIn.Read(L).At(t, m)))
		a.Show(
			"both distances lie in the ball, which is closed under subtraction",
			By(
				near,
				split,
				order,
				late,
				field_completion.AdicBallClosed.Read(L).At(
					v,
					r,
					a.TermAs[Complex]("L.sub(y, field_partial_sum(L, t, m))"),
					a.TermAs[Complex]("L.sub(y, field_partial_sum(L, t, n))"))))
	}),
})}

// CauchyProductSeries — in a valued field, when two series of terms of
// order at least 0 sum to y and z, their Cauchy product sums to yz. Past
// the indices from which both series' partial sums are Cauchy at the r-th
// ball and lie within it of their sums, yz less the n-th partial sum of the
// Cauchy product is (y − S_n(a))(z − S_n(b)) + (y − S_n(a))S_n(b) +
// S_n(a)(z − S_n(b)) plus the sum of a(i)(S_n(b) − S_{n−i}(b)) over i ≤ n,
// and each of these lies in the r-th ball: in the last sum either i is small,
// and the tail of b is, or a(i) is.
var CauchyProductSeries = cauchyProductSeriesThm{family.Add(registry.ProofEntry{
	Name: "CauchyProductSeries",
	Key:  "prop_efb2ef5e1823eae8",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀a b:(num → complex). ∀y z:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. a(i) ∈ adic_ball(L, v, 0)",
			"∀i:num. b(i) ∈ adic_ball(L, v, 0)",
			"adic_series(L, v, a, y)",
			"adic_series(L, v, b, z)",
		},
		Conclusion: "adic_series(L, v, «cauchy», L.mul(y, z))",
		Abbrev: Abbrev{
			{Name: "cauchy", Text: "λk:num. field_partial_sum(L, λi:num. L.mul(a(i), b(k - i)), k)"},
			{Name: "defect", Text: "λm:num. " +
				"    field_partial_sum(L, " +
				"        λi:num. L.mul(a(i), L.sub(field_partial_sum(L, b, m), field_partial_sum(L, b, m - i))), " +
				"        m)"},
		},
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		a, b *Arrow[Nat, Complex],
		y, z *Expr[Complex],
		order, aInt, bInt, seriesA, seriesB Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		aIn := arg.Have(
			"every term of a lies in L",
			"∀i:num. a(i) ∈ L.carrier",
			BySets(aInt, field_completion.AdicBallDef))
		bIn := arg.Have(
			"every term of b lies in L",
			"∀i:num. b(i) ∈ L.carrier",
			BySets(bInt, field_completion.AdicBallDef))
		limitA := arg.Conjuncts(
			arg.Unfolded(arg.Unfolded(seriesA, AdicSeriesDef), field_completion.AdicConvergesDef),
			"y lies in L",
			"the partial sums of a tend to y")
		limitB := arg.Conjuncts(
			arg.Unfolded(arg.Unfolded(seriesB, AdicSeriesDef), field_completion.AdicConvergesDef),
			"z lies in L",
			"the partial sums of b tend to z")
		sumsA := arg.Have(
			"every partial sum of a has order at least 0",
			"∀k:num. field_partial_sum(L, a, k) ∈ adic_ball(L, v, 0)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"a sum of terms of order at least 0",
					By(L, order, aInt, At(Read(PartialSumInBall, L), v, a, c.TermAs[Nat]("0"), k)))
			}))
		sumsB := arg.Have(
			"every partial sum of b has order at least 0",
			"∀k:num. field_partial_sum(L, b, k) ∈ adic_ball(L, v, 0)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"a sum of terms of order at least 0",
					By(L, order, bInt, At(Read(PartialSumInBall, L), v, b, c.TermAs[Nat]("0"), k)))
			}))
		coefficients := arg.Have(
			"every coefficient of the Cauchy product lies in L",
			"∀k:num. «cauchy»(k) ∈ L.carrier",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"a finite sum of products of elements of L",
					By(
						aIn,
						bIn,
						comm_ring.MulIn.Read(fieldRing),
						field.PartialSumIn.Read(L).At(c.TermAs[Fun[Nat, Complex]]("λi:num. L.mul(a(i), b(k - i))"), k)))
			}))
		tends := arg.Have(
			"yz less the partial sums of the Cauchy product tends to zero",
			"∀r:num. ∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ L.sub(L.mul(y, z), field_partial_sum(L, «cauchy», n)) ∈ adic_ball(L, v, r)",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				_, cauchyA := c.UnpackAs[Nat](
					GroupPremises(order, aIn, seriesA, At(Read(PartialSumsCauchy, L), v, a, y, r)),
					"N₁")
				_, cauchyB := c.UnpackAs[Nat](
					GroupPremises(order, bIn, seriesB, At(Read(PartialSumsCauchy, L), v, b, z, r)),
					"N₂")
				_, nearA := c.UnpackAs[Nat](limitA[1].At(r), "M₁")
				_, nearB := c.UnpackAs[Nat](limitB[1].At(r), "M₂")
				smallA := c.Have(
					"past N₁ every term of a lies in the r-th ball",
					"∀i:num. N₁ < i ⇒ a(i) ∈ adic_ball(L, v, r)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						late := d.Assume()
						back := d.Have(
							"i is (i − 1) + 1",
							"i - 1 + 1 = i",
							ByArith(late))
						term := d.Have(
							"a(i) is the partial sum up to i less the one up to i − 1",
							"a(i) = L.sub(field_partial_sum(L, a, i), field_partial_sum(L, a, i - 1))",
							ByArith(
								L,
								aIn,
								back,
								field.PartialSumStep.Read(L).At(a, d.TermAs[Nat]("i - 1")),
								field.PartialSumIn.Read(L).At(a, i),
								field.PartialSumIn.Read(L).At(a, d.TermAs[Nat]("i - 1"))))
						d.Show(
							"two partial sums past N₁ lie within the r-th ball of each other",
							ByArith(cauchyA.At(d.TermAs[Nat]("i - 1"), i), late, term))
					}))
				c.Take(c.TermAs[Nat]("N₁ + N₂ + M₁ + M₂"))
				n := c.FixAs[Nat]("n")
				late := c.Assume()
				tails := c.Have(
					"every term a(i)(S_n(b) − S_{n−i}(b)) lies in the r-th ball",
					"∀i:num. "+
						"    L.mul(a(i), L.sub(field_partial_sum(L, b, n), field_partial_sum(L, b, n - i))) ∈ "+
						"    adic_ball(L, v, r)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						tail := d.TermAs[Complex]("L.sub(field_partial_sum(L, b, n), field_partial_sum(L, b, n - i))")
						d.Cases(d.TermAs[Bool]("i ≤ N₁"))
						d.When(
							"i is at most N₁: then n − i is past N₂, and the tail of b is small",
							func(e *Argument, small Fact) {
								far := e.Have(
									"n − i and n are past N₂",
									"N₂ ≤ n - i ∧ N₂ ≤ n",
									ByArith(small, late))
								e.Show(
									"a(i) has order at least 0 and the tail lies in the r-th ball",
									By(
										L,
										order,
										cauchyB.At(e.TermAs[Nat]("n - i"), n),
										far,
										aInt.At(i),
										At(Read(AdicBallProduct, L), v, e.TermAs[Nat]("0"), r, e.TermAs[Complex]("a(i)"), tail),
										nat_arith.AddLeftZeroClause))
							})
						d.Otherwise(
							"i is past N₁: then a(i) is small",
							func(e *Argument, large Fact) {
								past := e.Have(
									"N₁ < i",
									"N₁ < i",
									ByArith(large))
								tailWhole := e.Have(
									"the tail, a difference of two partial sums of b, has order at least 0",
									"L.sub(field_partial_sum(L, b, n), field_partial_sum(L, b, n - i)) ∈ adic_ball(L, v, 0)",
									By(
										L,
										order,
										sumsB.At(n),
										sumsB.At(e.TermAs[Nat]("n - i")),
										field_completion.AdicBallClosed.Read(L).At(
											v,
											e.TermAs[Nat]("0"),
											e.TermAs[Complex]("field_partial_sum(L, b, n)"),
											e.TermAs[Complex]("field_partial_sum(L, b, n - i)"))))
								e.Show(
									"a(i) lies in the r-th ball and the tail has order at least 0",
									By(
										L,
										order,
										smallA.At(i),
										past,
										tailWhole,
										At(Read(AdicBallProduct, L), v, r, e.TermAs[Nat]("0"), e.TermAs[Complex]("a(i)"), tail),
										nat_arith.AddZero))
							})
					}))
				difference := c.Have(
					"so does their sum",
					"«defect»(n) ∈ adic_ball(L, v, r)",
					By(
						L,
						order,
						tails,
						At(
							Read(PartialSumInBall, L),
							v,
							c.TermAs[Fun[Nat, Complex]](
								"λi:num. L.mul(a(i), L.sub(field_partial_sum(L, b, n), field_partial_sum(L, b, n - i)))"),
							r,
							n)))
				identity := c.Have(
					"the product of the partial sums of a and b is the Cauchy partial sum plus that sum",
					"L.mul(field_partial_sum(L, a, n), field_partial_sum(L, b, n)) = "+
						"L.add(field_partial_sum(L, «cauchy», n), «defect»(n))",
					By(L, aIn, bIn, At(Read(field.CauchyProductPartialSums, L), a, b, n)))
				differenceIn := c.Have(
					"that sum lies in L",
					"«defect»(n) ∈ L.carrier",
					BySets(difference, field_completion.AdicBallDef))
				expansion := c.Have(
					"yz less the Cauchy partial sum is (y − S_n(a))(z − S_n(b)) "+
						"+ (y − S_n(a))S_n(b) + S_n(a)(z − S_n(b)) plus that sum",
					"L.sub(L.mul(y, z), field_partial_sum(L, «cauchy», n)) = "+
						"L.add(L.add(L.add( "+
						"            L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n))), "+
						"            L.mul(L.sub(y, field_partial_sum(L, a, n)), field_partial_sum(L, b, n))), "+
						"        L.mul(field_partial_sum(L, a, n), L.sub(z, field_partial_sum(L, b, n)))), "+
						"    «defect»(n))",
					ByArith(
						L,
						limitA[0],
						limitB[0],
						differenceIn,
						identity,
						aIn,
						bIn,
						coefficients,
						field.PartialSumIn.Read(L).At(a, n),
						field.PartialSumIn.Read(L).At(b, n),
						field.PartialSumIn.Read(L).At(
							c.TermAs[Fun[Nat, Complex]]("«cauchy»"),
							n)))
				distances := c.Conjuncts(
					c.Have(
						"y − S_n(a) and z − S_n(b) lie in the r-th ball, as n is past M₁ and M₂",
						"L.sub(y, field_partial_sum(L, a, n)) ∈ adic_ball(L, v, r) ∧ "+
							"L.sub(z, field_partial_sum(L, b, n)) ∈ adic_ball(L, v, r)",
						ByArith(nearA.At(n), nearB.At(n), late)),
					"y − S_n(a) lies in the r-th ball",
					"z − S_n(b) lies in the r-th ball")
				distanceA := c.TermAs[Complex]("L.sub(y, field_partial_sum(L, a, n))")
				distanceB := c.TermAs[Complex]("L.sub(z, field_partial_sum(L, b, n))")
				both := c.Have(
					"(y − S_n(a))(z − S_n(b)) lies in the (r + r)-th ball",
					"L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n))) ∈ "+
						"adic_ball(L, v, r + r)",
					By(
						L,
						order,
						distances[0],
						distances[1],
						At(Read(AdicBallProduct, L), v, r, r, distanceA, distanceB)))
				first := c.Have(
					"so in the r-th",
					"L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n))) ∈ "+
						"adic_ball(L, v, r)",
					ByArith(
						both,
						field_completion.AdicBallMono.At(
							c.TermAs[FieldOps[Complex]]("L"),
							v,
							r,
							c.TermAs[Nat]("r + r"),
							c.TermAs[Complex](
								"L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n)))"))))
				second := c.Have(
					"(y − S_n(a))S_n(b) lies in the r-th ball",
					"L.mul(L.sub(y, field_partial_sum(L, a, n)), field_partial_sum(L, b, n)) ∈ adic_ball(L, v, r)",
					By(
						L,
						order,
						distances[0],
						sumsB.At(n),
						At(
							Read(AdicBallProduct, L),
							v,
							r,
							c.TermAs[Nat]("0"),
							distanceA,
							c.TermAs[Complex]("field_partial_sum(L, b, n)")),
						nat_arith.AddZero))
				third := c.Have(
					"S_n(a)(z − S_n(b)) lies in the r-th ball",
					"L.mul(field_partial_sum(L, a, n), L.sub(z, field_partial_sum(L, b, n))) ∈ adic_ball(L, v, r)",
					By(
						L,
						order,
						distances[1],
						sumsA.At(n),
						At(
							Read(AdicBallProduct, L),
							v,
							c.TermAs[Nat]("0"),
							r,
							c.TermAs[Complex]("field_partial_sum(L, a, n)"),
							distanceB),
						nat_arith.AddLeftZeroClause))
				c.Do(expansion.Rw())
				firstTwo := c.TermAs[Complex](
					"L.add(L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n))), " +
						"    L.mul(L.sub(y, field_partial_sum(L, a, n)), field_partial_sum(L, b, n)))")
				firstThree := c.TermAs[Complex](
					"L.add(L.add(L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n))), " +
						"        L.mul(L.sub(y, field_partial_sum(L, a, n)), field_partial_sum(L, b, n))), " +
						"    L.mul(field_partial_sum(L, a, n), L.sub(z, field_partial_sum(L, b, n))))")
				c.Show(
					"a sum of four elements of the r-th ball, which is closed under addition",
					By(
						L,
						order,
						first,
						second,
						third,
						difference,
						field_completion.AdicBallClosed.Read(L).At(
							v,
							r,
							c.TermAs[Complex](
								"L.mul(L.sub(y, field_partial_sum(L, a, n)), L.sub(z, field_partial_sum(L, b, n)))"),
							c.TermAs[Complex]("L.mul(L.sub(y, field_partial_sum(L, a, n)), field_partial_sum(L, b, n))")),
						field_completion.AdicBallClosed.Read(L).At(
							v,
							r,
							firstTwo,
							c.TermAs[Complex]("L.mul(field_partial_sum(L, a, n), L.sub(z, field_partial_sum(L, b, n)))")),
						field_completion.AdicBallClosed.Read(L).At(
							v,
							r,
							firstThree,
							c.TermAs[Complex]("«defect»(n)"))))
			}))
		arg.Show(
			"yz lies in L, and the partial sums of the Cauchy product tend to it",
			Simp(Fwd(AdicSeriesDef), Fwd(field_completion.AdicConvergesDef)),
			By(limitA[0], limitB[0], comm_ring.MulIn.Read(fieldRing), tends))
	}),
})}

// CauchyPower — in a valued field, when a series of terms of order at least
// 0, the first of them 0, sums to s, the k-th convolution power of its terms
// is a series summing to sᵏ. By induction on k: the 0-th power is the series
// of the single term 1, and the (k + 1)-th is the Cauchy product of the
// series with the k-th, whose terms have order at least 0 as every
// convolution power of integral terms does.
var CauchyPower = cauchyPowerThm{family.Add(registry.ProofEntry{
	Name: "CauchyPower",
	Key:  "prop_f45975630aadfd6c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). ∀v:(complex → int). ∀a:(num → complex). ∀s:complex. ∀k:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"a(0) = L.zero",
			"∀i:num. a(i) ∈ adic_ball(L, v, 0)",
			"adic_series(L, v, a, s)",
		},
		Conclusion: "adic_series(L, v, «pow»(k), monoid_pow(L.mul, L.one, s, k))",
		Abbrev: Abbrev{
			{Name: "pow", Text: "λk:num. λm:num. polynomial_pow(L.add, L.zero, L.mul, L.one, a, k, m)"},
		},
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		a *Arrow[Nat, Complex],
		s *Expr[Complex],
		order, start, integral, series Fact,
	) {
		fieldRing := field.RingOn.Read(L)
		terms := arg.Have(
			"every term lies in L and is zero or of order at least 0",
			"∀i:num. a(i) ∈ L.carrier ∧ (a(i) = L.zero ∨ &0 ≤ v(a(i)))",
			BySets(integral, field_completion.AdicBallDef))
		k := ext.As[Nat](arg.Binder("k"))
		arg.Induct(k)
		arg.Base(
			"the 0-th power is the series of the single term 1, which sums to 1",
			Simp(
				Fwd(polynomial.PolynomialPowZero.Read(fieldRing)),
				Fwd(vec_space.BasisVectorDef),
				Fwd(comm_monoid.MonoidPowDef)),
			By(
				L,
				comm_ring.OneIn.Read(fieldRing),
				At(Read(SingleTermSeries, L), v, arg.TermAs[Complex]("L.one"), arg.TermAs[Nat]("0"))))
		arg.Step(
			"the (k + 1)-th power is the Cauchy product of the series with the k-th",
			func(b *Argument, ih Fact) {
				powers := b.Have(
					"the coefficients of the k-th power have order at least 0",
					"∀m:num. «pow»(k, m) ∈ adic_ball(L, v, 0)",
					Derive(func(c *Argument) {
						m := c.FixAs[Nat]("m")
						c.Show(
							"as the convolution powers of terms of order at least 0 are",
							Simp(Fwd(field_completion.AdicBallDef)),
							ByArith(
								order,
								terms,
								start,
								ConvolutionPowerOrder.Read(L).At(
									v,
									a,
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("0"),
									k,
									m)))
					}))
				product := b.Have(
					"so the Cauchy product of the series with the k-th power sums to s·sᵏ",
					"adic_series(L, "+
						"    v, "+
						"    λn:num. field_partial_sum(L, λi:num. L.mul(a(i), «pow»(k, n - i)), n), "+
						"    L.mul(s, monoid_pow(L.mul, L.one, s, k)))",
					By(
						L,
						order,
						integral,
						powers,
						series,
						ih,
						CauchyProductSeries.Read(L).At(
							v,
							a,
							b.TermAs[Fun[Nat, Complex]]("«pow»(k)"),
							s,
							b.TermAs[Complex]("monoid_pow(L.mul, L.one, s, k)"))))
				convolution := b.Have(
					"whose coefficients are those of the (k + 1)-th power",
					"∀n:num. «pow»(suc(k), n) = field_partial_sum(L, λi:num. L.mul(a(i), «pow»(k, n - i)), n)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("n")
						c.Show(
							"the product of polynomials convolves their coefficients",
							Simp(Fwd(field.FieldPartialSumDef)),
							By(L, polynomial.PolynomialPowSuc.Read(fieldRing).At(k, a), polynomial.PolynomialMulDef))
					}))
				b.Show(
					"and sᵏ⁺¹ is s·sᵏ",
					By(product, convolution, comm_monoid.MonoidPowDef))
			})
	}),
})}

// TriangularSeriesByRows — a double series in a valued field whose entries
// vanish below the diagonal and tend to zero uniformly in the row, summed by
// rows, has the sum it has by columns. Given r, from some N on every entry
// lies in the r-th ball; past n ≥ N each row sum lies within that ball of its
// partial sum up to n, and the column sums up to n are those partial sums
// added over the rows up to n, the square of rows and columns up to n being
// summed either way. So the row sums up to n differ from the column sums up
// to n by a sum of n + 1 elements of the ball.
var TriangularSeriesByRows = triangularSeriesByRowsThm{family.Add(registry.ProofEntry{
	Name: "TriangularSeriesByRows",
	Key:  "prop_4e653b4b2ac57454",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(complex). " +
			"∀v:(complex → int). " +
			"∀t:(num → num → complex). " +
			"∀R:(num → complex). " +
			"∀y:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀k m:num. t(k, m) ∈ L.carrier",
			"∀k m:num. m < k ⇒ t(k, m) = L.zero",
			"∀r:num. ∃N:num. ∀k m:num. N < m ⇒ t(k, m) ∈ adic_ball(L, v, r)",
			"∀k:num. adic_series(L, v, t(k), R(k))",
			"adic_series(L, v, λm:num. field_partial_sum(L, λk:num. t(k, m), m), y)",
		},
		Conclusion: "adic_series(L, v, R, y)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[Complex, Int],
		t *Arrow2[Nat, Nat, Complex],
		R *Arrow[Nat, Complex],
		y *Expr[Complex],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"v is an order",
			"every entry lies in L",
			"below the diagonal the entries vanish",
			"the entries tend to zero uniformly in the row",
			"row k sums to R(k)",
			"the column sums sum to y")
		columns := a.Conjuncts(
			a.Unfolded(a.Unfolded(parts[5], AdicSeriesDef), field_completion.AdicConvergesDef),
			"y lies in L",
			"the partial sums of the column sums tend to y")
		monoid := comm_ring.AddMonoidOn.Read(field.RingOn.Read(L))
		field_ := a.TermAs[FieldOps[Complex]]("L")
		rowSums := a.Have(
			"every row sum lies in L",
			"∀k:num. R(k) ∈ L.carrier",
			a.ForEach(func(k *Expr[Nat]) Action {
				return By(parts[4].At(k), AdicSeriesDef, field_completion.AdicConvergesDef)
			}))
		tends := a.Have(
			"the partial sums of the row sums tend to y",
			"∀r:num. ∃N:num. ∀n:num. N ≤ n ⇒ L.sub(y, field_partial_sum(L, R, n)) ∈ adic_ball(L, v, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				_, small := b.UnpackAs[Nat](parts[3].At(r), "N")
				_, near := b.UnpackAs[Nat](columns[1].At(r), "M")
				b.Take(b.TermAs[Nat]("N + M"))
				n := b.FixAs[Nat]("n")
				late := b.Assume()
				pastN := b.Have(
					"past n every entry lies in the r-th ball",
					"∀k i:num. n < i ⇒ t(k, i) ∈ adic_ball(L, v, r)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						i := c.FixAs[Nat]("i")
						past := c.Assume()
						c.Show(
							"as N ≤ n < i",
							ByArith(small.At(k, i), past, late))
					}))
				remainders := b.Have(
					"so each row sum lies within the r-th ball of its partial sum up to n",
					"∀k:num. L.sub(R(k), field_partial_sum(L, t(k), n)) ∈ adic_ball(L, v, r)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						c.Show(
							"its terms past n lie in the ball",
							By(
								L,
								parts[1],
								pastN,
								parts[4],
								parts[0],
								At(
									SeriesRemainderInBall,
									field_,
									v,
									c.TermAs[Fun[Nat, Complex]]("t(k)"),
									c.TermAs[Complex]("R(k)"),
									r,
									n)))
					}))
				truncate := b.Have(
					"up to n, a column may run over all the rows up to n: past the column the entries vanish",
					Statement{
						Binders:    "∀m:num.",
						Hypotheses: []string{"m ≤ n"},
						Conclusion: "field_partial_sum(L, λk:num. t(k, m), m) = field_partial_sum(L, λk:num. t(k, m), n)",
					},
					Derive(func(c *Argument) {
						m := c.FixAs[Nat]("m")
						bound := c.Assume()
						within := c.Have(
							"the rows up to m are among those up to n",
							"{k:num | k ≤ m} ⊆ {k:num | k ≤ n}",
							BySets(bound, nat_order.LessEqTrans))
						vanish := c.Have(
							"the entries of column m in the rows past m vanish",
							"∀k:num. k ∈ {k:num | k ≤ n} ∧ k ∉ {k:num | k ≤ m} ⇒ t(k, m) = L.zero",
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								outside := d.Assume()
								d.Show(
									"as m < k",
									BySets(parts[2].At(k, m), outside, nat_order.NotLessEq))
							}))
						c.Show(
							"a sum is unchanged by terms that vanish",
							Simp(Fwd(field.FieldPartialSumDef)),
							By(
								parts[1],
								vanish,
								within,
								num_segment.FiniteBelow.At(n),
								field.FieldRingDef,
								At(
									finite_sum.ModuleSumSupport.Read(monoid),
									c.TermAs[Set[Nat]]("{k:num | k ≤ n}"),
									c.TermAs[Set[Nat]]("{k:num | k ≤ m}"),
									c.TermAs[Fun[Nat, Complex]]("λk:num. t(k, m)"))))
					}))
				square := b.Have(
					"so the column sums up to n add up the square of rows and columns "+
						"up to n, which is the sum of the rows' partial sums up to n",
					"field_partial_sum(L, λm:num. field_partial_sum(L, λk:num. t(k, m), m), n) = "+
						"field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n)",
					CalcEq(
						Leg(
							b.TermAs[Complex]("field_partial_sum(L, λm:num. field_partial_sum(L, λk:num. t(k, m), n), n)"),
							"each column runs over the rows up to n",
							By(
								truncate,
								field.FieldPartialSumDef,
								At(
									finite_sum.ModuleSumCongruence,
									b.TermAs[Op[Complex]]("L.add"),
									b.TermAs[Complex]("L.zero"),
									b.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
									b.TermAs[Fun[Nat, Complex]]("λm:num. field_partial_sum(L, λk:num. t(k, m), m)"),
									b.TermAs[Fun[Nat, Complex]]("λm:num. field_partial_sum(L, λk:num. t(k, m), n)")))),
						FinalLeg(
							"and the two finite sums interchange",
							Simp(Fwd(field.FieldPartialSumDef)),
							By(
								parts[1],
								num_segment.FiniteBelow.At(n),
								At(
									finite_sum.ModuleSumSwap.Read(monoid),
									b.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
									b.TermAs[Set[Nat]]("{k:num | k ≤ n}"),
									b.TermAs[Fun2[Nat, Nat, Complex]]("λm:num. λk:num. t(k, m)"))))))
				split := b.Have(
					"each row sum is its remainder past n plus its partial sum up to n",
					"∀k:num. R(k) = L.add(L.sub(R(k), field_partial_sum(L, t(k), n)), field_partial_sum(L, t(k), n))",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						c.Show(
							"both lie in L",
							ByArith(
								L,
								parts[1].At(k),
								rowSums.At(k),
								field.PartialSumIn.Read(L).At(c.TermAs[Fun[Nat, Complex]]("t(k)"), n)))
					}))
				inL := b.Have(
					"both lie in L",
					"∀k:num. "+
						"    L.sub(R(k), field_partial_sum(L, t(k), n)) ∈ L.carrier ∧ "+
						"    field_partial_sum(L, t(k), n) ∈ L.carrier",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						c.Show(
							"a difference of elements of L, and a finite sum of them",
							By(
								comm_ring.SubIn.Read(field.RingOn.Read(L)),
								parts[1].At(k),
								rowSums.At(k),
								field.PartialSumIn.Read(L).At(c.TermAs[Fun[Nat, Complex]]("t(k)"), n),
								field.FieldRingDef))
					}))
				rows := b.Have(
					"so the row sums up to n are the sum of the remainders plus the sum of the rows' partial sums",
					"field_partial_sum(L, R, n) = "+
						"L.add(field_partial_sum(L, λk:num. L.sub(R(k), field_partial_sum(L, t(k), n)), n), "+
						"    field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n))",
					CalcEq(
						Leg(
							b.TermAs[Complex](
								"field_partial_sum(L, "+
									"    λk:num. L.add(L.sub(R(k), field_partial_sum(L, t(k), n)), field_partial_sum(L, t(k), n)), "+
									"    n)"),
							"row by row",
							By(split, field.FieldPartialSumDef)),
						FinalLeg(
							"a sum of sums is the sum of the two sums",
							By(
								L,
								field.FieldPartialSumDef,
								inL,
								num_segment.FiniteBelow.At(n),
								field.FieldRingDef,
								At(
									finite_sum.ModuleSumAdd.Read(monoid),
									b.TermAs[Set[Nat]]("{k:num | k ≤ n}"),
									b.TermAs[Fun[Nat, Complex]]("λk:num. L.sub(R(k), field_partial_sum(L, t(k), n))"),
									b.TermAs[Fun[Nat, Complex]]("λk:num. field_partial_sum(L, t(k), n)"))))))
				remainderSum := b.TermAs[Fun[Nat, Complex]]("λk:num. L.sub(R(k), field_partial_sum(L, t(k), n))")
				tails := b.Have(
					"the sum of the remainders lies in the r-th ball",
					"field_partial_sum(L, λk:num. L.sub(R(k), field_partial_sum(L, t(k), n)), n) ∈ adic_ball(L, v, r)",
					By(L, remainders, parts[0], At(PartialSumInBall, field_, v, remainderSum, r, n)))
				tailsIn := b.Have(
					"so it lies in L",
					"field_partial_sum(L, λk:num. L.sub(R(k), field_partial_sum(L, t(k), n)), n) ∈ L.carrier",
					BySets(tails, field_completion.AdicBallDef))
				squareIn := b.Have(
					"the sum of the rows' partial sums lies in L",
					"field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n) ∈ L.carrier",
					By(
						L,
						inL,
						field.PartialSumIn.Read(L).At(
							b.TermAs[Fun[Nat, Complex]]("λk:num. field_partial_sum(L, t(k), n)"), n)))
				columnsNear := b.Have(
					"it is the sum of the column sums up to n, which lies within the r-th ball of y",
					"L.sub(y, field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n)) ∈ adic_ball(L, v, r)",
					square.RwRev(),
					ByArith(near.At(n), late))
				difference := b.Have(
					"y less the row sums up to n is y less the column sums up to n, less the sum of the remainders",
					"L.sub(y, field_partial_sum(L, R, n)) = "+
						"L.sub(L.sub(y, field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n)), "+
						"    field_partial_sum(L, λk:num. L.sub(R(k), field_partial_sum(L, t(k), n)), n))",
					ByArith(L, rowSums, rows, columns[0], tailsIn, squareIn, field.PartialSumIn.Read(L).At(R, n)))
				b.Show(
					"both lie in the r-th ball, which is closed under subtraction",
					By(
						L,
						difference,
						columnsNear,
						tails,
						parts[0],
						field_completion.AdicBallClosed.Read(L).At(
							v,
							r,
							b.TermAs[Complex]("L.sub(y, field_partial_sum(L, λk:num. field_partial_sum(L, t(k), n), n))"),
							b.TermAs[Complex]("field_partial_sum(L, λk:num. L.sub(R(k), field_partial_sum(L, t(k), n)), n)"))))
			}))
		a.Show(
			"y lies in L, and the partial sums of the row sums tend to it",
			Simp(Fwd(AdicSeriesDef), Fwd(field_completion.AdicConvergesDef)),
			By(columns[0], tends))
	}),
})}
