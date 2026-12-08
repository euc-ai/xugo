package real_taylor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// RealSegmentTowerBound — a tower of functions H(k, u) on the unit
// interval, indexed by a level k and by the words u that a predicate A
// admits at that level: if level q is bounded by B, every admissible
// function of positive level below q vanishes at zero, and below q each
// admissible function has a derivative S(k, u) at most L times any bound of
// the admissible functions one level up, then the level-zero increment over
// the interval is at most B·L^q. Down the levels each step is the mean value
// theorem from zero, where the function vanishes.
var RealSegmentTowerBound = realSegmentTowerBoundThm{family.Add(registry.ProofEntry{
	Name: "RealSegmentTowerBound",
	Key:  "prop_f8f7f8db3ab72584",
	Build: family.Theorem(Statement{
		Binders: "∀q:num. " +
			"∀B L:real. " +
			"∀A:(num → (num → num) → bool). " +
			"∀H S:(num → (num → num) → real → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"0 < q",
			"&0 ≤ B",
			"&0 ≤ L",
			"∀u:(num → num). ∀t:real. A(q, u) ∧ &0 ≤ t ∧ t ≤ &1 ⇒ |H(q, u, t)| ≤ B",
			"∀k:num. ∀u:(num → num). 0 < k ∧ k < q ∧ A(k, u) ⇒ H(k, u, &0) = &0",
			"∀k:num. ∀u:(num → num). ∀t b:real. " +
				"    k < q ∧ " +
				"    A(k, u) ∧ " +
				"    &0 ≤ t ∧ " +
				"    t ≤ &1 ∧ " +
				"    (∀v:(num → num). A(suc(k), v) ⇒ |H(suc(k), v, t)| ≤ b) ⇒ " +
				"    real_derivative_at(H(k, u), t, S(k, u, t)) ∧ |S(k, u, t)| ≤ L * b",
			"A(0, w)",
		},
		Conclusion: "|H(0, w, &1) - H(0, w, &0)| ≤ B * L ^ q",
	}, func(
		a *Argument,
		q *Expr[Nat],
		B, L *Expr[Real],
		_ *Expr[Fun2[Nat, Fun[Nat, Nat], Bool]],
		_, _ *Expr[Fun3[Nat, Fun[Nat, Nat], Real, Real]],
		w *Expr[Fun[Nat, Nat]],
		positiveOrder, nonnegativeB, nonnegativeL, top, vanishes, recurrence, admissible Fact,
	) {
		type word = Fun[Nat, Nat]
		zero := a.TermAs[Real]("&0")
		one := a.TermAs[Real]("&1")
		unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
		towerBound := a.Have(
			"the order k bound gains one factor L per level above it, on the "+
				"value at the top and on its increment from zero below the top",
			Statement{
				Binders: "∀p k:num. ∀v:(num → num). ∀t:real.",
				Hypotheses: []string{
					"k + p = q",
					"A(k, v)",
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "|H(k, v, t) - COND(p = 0, &0, H(k, v, &0))| ≤ B * L ^ p",
			},
			Derive(func(b *Argument) {
				b.Induct("p")
				b.Base(
					"at the top level the given absolute bound applies",
					func(c *Argument) {
						c.FixAs[Nat]("k")
						v := c.FixAs[word]("v")
						t := c.FixAs[Real]("t")
						given := c.Assume()
						c.Do(ByArith(given, top.At(v, t), real_pow.PowExpZeroClause.At(L)))
					})
				b.Step(
					"the next level bounds the slope of the current level",
					func(c *Argument, ih Fact) {
						k := c.FixAs[Nat]("k")
						v := c.FixAs[word]("v")
						t := c.FixAs[Real]("t")
						given := c.Conjuncts(
							c.Assume(),
							"the levels add to q",
							"v is admissible at level k",
							"the endpoint is nonnegative",
							"the endpoint is at most one")
						next := c.TermAs[Nat]("suc(k)")
						bound := c.TermAs[Real]("B * L ^ p")
						oneLevelUp := c.Have(
							"the successor level leaves p more levels",
							"suc(k) + p = q",
							ByArith(given[0]))
						lower := c.Have(
							"the current level is below the top level",
							"k < q",
							ByArith(given[0]))
						nextBound := c.Have(
							"all admissible words at the successor level are bounded throughout the segment",
							"∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ ∀u:(num → num). A(suc(k), u) ⇒ |H(suc(k), u, s)| ≤ B * L ^ p",
							Derive(func(d *Argument) {
								s := d.FixAs[Real]("s")
								inRange := d.Assume()
								u := d.FixAs[word]("u")
								active := d.Assume()
								ihAt := d.Have(
									"apply induction one level up",
									"|H(suc(k), u, s) - COND(p = 0, &0, H(suc(k), u, &0))| ≤ B * L ^ p",
									By(ih.At(next, u, s), oneLevelUp, inRange, active))
								d.Cases(d.Term("p = 0"))
								d.When(
									"at the top the bound is already absolute",
									func(e *Argument, atTop Fact) {
										e.Do(ByArith(atTop, ihAt))
									})
								d.Otherwise(
									"below the top the function at zero vanishes",
									func(e *Argument, belowTop Fact) {
										middle := e.Have(
											"the successor level lies strictly between zero and q",
											"0 < suc(k) ∧ suc(k) < q",
											ByArith(belowTop, oneLevelUp))
										zeroAtStart := e.Have(
											"the successor level vanishes at the base of the segment",
											"H(suc(k), u, &0) = &0",
											By(vanishes.At(next, u), middle, active))
										e.Do(ByArith(belowTop, zeroAtStart, ihAt))
									})
							}))
						slope := c.Have(
							"the derivative exists and is bounded on the unit interval",
							Statement{
								Binders: "∀s:real.",
								Hypotheses: []string{
									"s ∈ ⟦&0, &1⟧",
								},
								Conclusion: "real_derivative_at(H(k, v), s, S(k, v, s)) ∧ |S(k, v, s)| ≤ L * (B * L ^ p)",
							},
							Derive(func(d *Argument) {
								s := d.FixAs[Real]("s")
								inUnit := d.Assume()
								d.Do(By(
									recurrence.At(k, v, s, bound),
									given[1],
									lower,
									inUnit,
									nextBound.At(s),
									real_topology.ClosedIntervalMembership.At(s, zero, one)))
							}))
						c.Cases(c.Term("t = &0"))
						c.When(
							"the increment at zero vanishes",
							func(d *Argument, atZero Fact) {
								d.Do(ByArith(
									atZero,
									nonnegativeB,
									nonnegativeL,
									real_pow.PowNonneg.At(L, d.TermAs[Nat]("suc(p)")),
									real_sgn_abs.AbsOfZero))
							})
						c.Otherwise(
							"the mean value theorem gives the increment at a positive endpoint",
							func(d *Argument, nonzero Fact) {
								derivative := d.Have(
									"the function has this derivative throughout the unit interval",
									"∀s:real. s ∈ ⟦&0, &1⟧ ⇒ real_derivative_at(H(k, v), s, S(k, v, s))",
									Derive(func(e *Argument) {
										s := e.FixAs[Real]("s")
										e.Do(By(e.Assume(), slope.At(s)))
									}))
								endpoints := d.Have(
									"zero and t are ordered points of the interval",
									"(real_of_num(0) ∈ ⟦&0, &1⟧) ∧ (t ∈ ⟦&0, &1⟧) ∧ &0 < t",
									ByArith(
										nonzero,
										given[2],
										given[3],
										real_topology.ClosedIntervalMembership.At(zero, zero, one),
										real_topology.ClosedIntervalMembership.At(t, zero, one)))
								z, increment := d.ObtainAs[Real](
									"one intermediate point supplies the increment",
									"∃z:real. &0 < z ∧ z < t ∧ H(k, v, t) - H(k, v, &0) = S(k, v, z) * (t - &0)",
									By(
										derivative,
										endpoints,
										real_topology.ClosedIntervalIsInterval.At(zero, one),
										real_derivative.MeanValueOnInterval.At(d.TermAs[Fun[Real, Real]]("H(k, v)"),
											d.TermAs[Fun[Real, Real]]("S(k, v)"), unit, zero, t)),
									Named("z"))
								pieces := d.Conjuncts(
									increment,
									"the mean value point is positive",
									"the point is below t",
									"the exact mean value formula")
								inside := d.Have(
									"the mean value point is in the unit interval",
									"z ∈ ⟦&0, &1⟧",
									ByArith(pieces[0], pieces[1], given[3], real_topology.ClosedIntervalMembership.At(z, zero, one)))
								slopeBound := d.Have(
									"the mean value slope obeys the uniform bound",
									"|S(k, v, z)| ≤ L * (B * L ^ p)",
									By(inside, slope.At(z)))
								absSlope := d.TermAs[Real]("|S(k, v, z)|")
								scaled := d.Have(
									"multiplying the slope magnitude by t costs at most the slope magnitude",
									"|S(k, v, z)| * t ≤ |S(k, v, z)| * &1",
									By(
										given[3],
										real_sgn_abs.AbsNonneg.At(d.TermAs[Real]("S(k, v, z)")),
										real_order_ring.LessEqMulLeft.At(absSlope, t, one)))
								timePositive := d.Have(
									"the difference from zero is nonnegative",
									"&0 ≤ t - &0",
									ByArith(given[2]))
								absTime := d.Have(
									"take the absolute value of the time difference",
									"|t - &0| = t - &0",
									By(timePositive, real_sgn_abs.AbsFixedIffNonneg.At(d.TermAs[Real]("t - &0"))))
								absIncrement := d.Have(
									"take the absolute value of the mean value formula",
									"|H(k, v, t) - H(k, v, &0)| = |S(k, v, z)| * t",
									ByArith(
										pieces[2],
										absTime,
										real_sgn_abs.AbsMul.At(d.TermAs[Real]("S(k, v, z)"),
											d.TermAs[Real]("t - &0"))))
								d.Do(Simp(Fwd(real_pow.PowExpSucClause)), ByArith(absIncrement, scaled, slopeBound))
							})
					})
			}))
		orderZero := a.Have(
			"specialize to order zero and the endpoint one",
			"0 + q = q ∧ real_of_num(0) ≤ &1 ∧ real_of_num(1) ≤ &1",
			ByArith())
		atEnd := a.Have(
			"the zero-order increment has q factors of L",
			"|H(0, w, &1) - COND(q = 0, &0, H(0, w, &0))| ≤ B * L ^ q",
			By(orderZero, admissible, towerBound.At(q, a.TermAs[Nat]("0"), w, one)))
		a.Do(ByArith(positiveOrder, atEnd))
	}),
})}
