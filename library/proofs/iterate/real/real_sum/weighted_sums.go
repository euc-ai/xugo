// weighted_sums.go — sums of weighted values Σ c(i)·f(i): weights that are
// d times others give d times the sum, weights that are natural numbers
// add and subtract as the naturals do, a single weight at one point gives
// one term, a bound on a weighted difference rearranges to a comparison of
// the two weighted sums, and deviations bounded above by c whose weighted
// sum vanishes are bounded below by −(Σ weights)·c.

package real_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaledWeights — when the weights c(i) are d·w(i) on the first m indices,
// Σᵢ c(i)·f(i) is d times Σᵢ w(i)·f(i): the terms agree after regrouping,
// and d factors out of the sum.
var ScaledWeights = scaledWeightsThm{family.Add(registry.ProofEntry{
	Name: "ScaledWeights",
	Key:  "prop_48edf8382b54f54d",
	Build: family.Theorem(Statement{
		Binders:    "∀m:num. ∀d:real. ∀w c f:(num → real).",
		Hypotheses: []string{"∀i:num. i < m ⇒ c(i) = d * w(i)"},
		Conclusion: "Σ_{i<m} c(i) * f(i) = d * (Σ_{i<m} w(i) * f(i))",
	}, func(
		arg *Argument,
		m *Expr[Nat],
		d *Expr[Real],
		w, c, f *Arrow[Nat, Real],
		scaled Fact,
	) {
		rowSet := arg.TermAs[Set[Nat]]("{i:num | i < m}")
		termwise := arg.Have(
			"termwise, c(i)·f(i) = d·(w(i)·f(i))",
			"∀i:num. i ∈ {i:num | i < m} ⇒ c(i) * f(i) = d * (w(i) * f(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				isRow := b.Have(
					"i is a row",
					"i < m",
					BySets(b.Assume()))
				b.Show(
					"regroup the product",
					By(Normalized, isRow, scaled.At(i), real_construction.MulAssoc.At(d, w.Apply(i), f.Apply(i))))
			}))
		congruent := arg.Have(
			"so the sums agree",
			"Σ_{i<m} c(i) * f(i) = Σ_{i<m} d * (w(i) * f(i))",
			By(
				termwise,
				Congruence.At(
					rowSet,
					arg.TermAs[Fun[Nat, Real]]("λi:num. c(i) * f(i)"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. d * (w(i) * f(i))"))))
		arg.Show(
			"and d factors out of the sum",
			By(congruent, ScalarLeft.At(d, arg.TermAs[Fun[Nat, Real]]("λi:num. w(i) * f(i)"), rowSet)))
	}),
})}

// RealOfNatWeightedDifference — over the reals, Σᵢ c(i)·(L(i) − R(i)) is the
// difference of the natural sums Σᵢ c(i)·L(i) and Σᵢ c(i)·R(i).
var RealOfNatWeightedDifference = realOfNatWeightedDifferenceThm{family.Add(registry.ProofEntry{
	Name: "RealOfNatWeightedDifference",
	Key:  "prop_f51d27956db99e1d",
	Build: family.Theorem("∀m:num. ∀c L R:(num → num). "+
		"    Σ_{i<m} real_of_num(c(i)) * (real_of_num(L(i)) - real_of_num(R(i))) = "+
		"    real_of_num(Σ_{i<m} c(i) * L(i)) - real_of_num(Σ_{i<m} c(i) * R(i))", func(
		arg *Argument,
		m *Expr[Nat],
		c, L, R *Arrow[Nat, Nat],
	) {
		rowSet := arg.TermAs[Set[Nat]]("{i:num | i < m}")
		termwise := arg.Have(
			"termwise, c(i)·(L(i) − R(i)) = c(i)·L(i) − c(i)·R(i)",
			"∀i:num. "+
				"    real_of_num(c(i)) * (real_of_num(L(i)) - real_of_num(R(i))) = "+
				"    real_of_num(c(i) * L(i)) - real_of_num(c(i) * R(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"the real number of a product is the product",
					ByArith(
						real_construction.OfNumMul.At(c.Apply(i), L.Apply(i)),
						real_construction.OfNumMul.At(c.Apply(i), R.Apply(i))))
			}))
		congruent := arg.Have(
			"so the sums agree",
			"Σ_{i<m} real_of_num(c(i)) * (real_of_num(L(i)) - real_of_num(R(i))) = "+
				"Σ_{i<m} (real_of_num(c(i) * L(i)) - real_of_num(c(i) * R(i)))",
			By(
				termwise,
				CongruenceEverywhere.At(
					rowSet,
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i)) * (real_of_num(L(i)) - real_of_num(R(i)))"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i) * L(i)) - real_of_num(c(i) * R(i))"))))
		arg.Show(
			"a sum of differences, and the real number of a natural sum",
			By(
				congruent,
				num_segment.FiniteBelowStrict.At(m),
				Sub.At(
					rowSet,
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i) * L(i))"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(c(i) * R(i))")),
				RealOfNatSum.At(rowSet, arg.TermAs[Fun[Nat, Nat]]("λi:num. c(i) * L(i)")),
				RealOfNatSum.At(rowSet, arg.TermAs[Fun[Nat, Nat]]("λi:num. c(i) * R(i)"))))
	}),
})}

// WeightedDifferenceBound — Σⱼ (L(j) − R(j))·y(j) ≤ t − l rearranges to
// l + Σⱼ L(j)·y(j) ≤ t + Σⱼ R(j)·y(j): the sum of differences is the
// difference of the sums.
var WeightedDifferenceBound = weightedDifferenceBoundThm{family.Add(registry.ProofEntry{
	Name: "WeightedDifferenceBound",
	Key:  "prop_80a25a9c8f70afd",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀l t:real. ∀L R y:(num → real).",
		Hypotheses: []string{"Σ_{j<n} (L(j) - R(j)) * y(j) ≤ t - l"},
		Conclusion: "l + Σ_{j<n} L(j) * y(j) ≤ t + Σ_{j<n} R(j) * y(j)",
	}, func(
		arg *Argument,
		n *Expr[Nat],
		l, t *Expr[Real],
		L, R, y *Arrow[Nat, Real],
		bounded Fact,
	) {
		columnSet := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		termwise := arg.Have(
			"termwise, (L(j) − R(j))·y(j) = L(j)·y(j) − R(j)·y(j)",
			"∀j:num. (L(j) - R(j)) * y(j) = L(j) * y(j) - R(j) * y(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"distribute",
					ByArith())
			}))
		difference := arg.Have(
			"so the sum is a difference of sums",
			"Σ_{j<n} (L(j) - R(j)) * y(j) = Σ_{j<n} (L(j) * y(j) - R(j) * y(j))",
			By(
				termwise,
				CongruenceEverywhere.At(
					columnSet,
					arg.TermAs[Fun[Nat, Real]]("λj:num. (L(j) - R(j)) * y(j)"),
					arg.TermAs[Fun[Nat, Real]]("λj:num. L(j) * y(j) - R(j) * y(j)"))))
		arg.Show(
			"move the constants and the sums across",
			ByArith(
				difference,
				bounded,
				num_segment.FiniteBelowStrict.At(n),
				Sub.At(
					columnSet,
					arg.TermAs[Fun[Nat, Real]]("λj:num. L(j) * y(j)"),
					arg.TermAs[Fun[Nat, Real]]("λj:num. R(j) * y(j)"))))
	}),
})}

// RealOfNatDelta — the weighted sum over S whose only nonzero weight is k,
// at a point x of S, is k·f(x).
var RealOfNatDelta = realOfNatDeltaThm{family.Add(registry.ProofEntry{
	Name: "RealOfNatDelta",
	Key:  "prop_db8b0716ed851517",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀x:A. ∀k:num. ∀f:(A → real).",
		Hypotheses: []string{"x ∈ S"},
		Conclusion: "Σ_{t∈S} real_of_num(COND(t = x, k, 0)) * f(t) = real_of_num(k) * f(x)",
	}, func(arg *Argument, S *Expr[Set[A]], x *Expr[A], k *Expr[Nat], f *Arrow[A, Real], xInS Fact) {
		termwise := arg.Have(
			"each term is k·f(x) at x and 0 elsewhere",
			"∀t:A. real_of_num(COND(t = x, k, 0)) * f(t) = COND(t = x, real_of_num(k) * f(x), &0)",
			Derive(func(b *Argument) {
				b.FixAs[A]("t")
				b.Cases(b.TermAs[Bool]("t = x"))
				b.When(
					"at x",
					func(c *Argument, atX Fact) {
						c.Show(
							"the entry k",
							By(Normalized, atX))
					})
				b.Otherwise(
					"elsewhere",
					func(c *Argument, notX Fact) {
						c.Show(
							"the entry 0",
							ByArith(notX))
					})
			}))
		asDelta := arg.Have(
			"so the sum has a single term",
			"Σ_{t∈S} real_of_num(COND(t = x, k, 0)) * f(t) = Σ_{t∈S} COND(t = x, real_of_num(k) * f(x), &0)",
			By(
				termwise,
				CongruenceEverywhere.At(
					S,
					arg.TermAs[Fun[A, Real]]("λt:A. real_of_num(COND(t = x, k, 0)) * f(t)"),
					arg.TermAs[Fun[A, Real]]("λt:A. COND(t = x, real_of_num(k) * f(x), &0)"))))
		arg.Show(
			"which is k·f(x) as x ∈ S",
			By(asDelta, xInS, Delta.At(arg.TermAs[Real]("real_of_num(k) * f(x)"), S, x)))
	}),
})}

// RealOfNatWeightsAdd — over a finite set, the sum weighted by F + G is the
// sum weighted by F plus the sum weighted by G.
var RealOfNatWeightsAdd = realOfNatWeightsAddThm{family.Add(registry.ProofEntry{
	Name: "RealOfNatWeightsAdd",
	Key:  "prop_1d6d3f8bc37ef063",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀F G:(A → num). ∀f:(A → real).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "Σ_{t∈S} real_of_num(F(t) + G(t)) * f(t) = " +
			"Σ_{t∈S} real_of_num(F(t)) * f(t) + Σ_{t∈S} real_of_num(G(t)) * f(t)",
	}, func(arg *Argument, S *Expr[Set[A]], F, G *Arrow[A, Nat], f *Arrow[A, Real], finite Fact) {
		termwise := arg.Have(
			"termwise, (F(t) + G(t))·f(t) = F(t)·f(t) + G(t)·f(t)",
			"∀t:A. real_of_num(F(t) + G(t)) * f(t) = real_of_num(F(t)) * f(t) + real_of_num(G(t)) * f(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("t")
				b.Show(
					"the real number of a sum is the sum",
					ByArith(real_construction.OfNumAdd.At(F.Apply(t), G.Apply(t))))
			}))
		congruent := arg.Have(
			"so the sum is a sum of termwise sums",
			"Σ_{t∈S} real_of_num(F(t) + G(t)) * f(t) = "+
				"Σ_{t∈S} (real_of_num(F(t)) * f(t) + real_of_num(G(t)) * f(t))",
			By(
				termwise,
				CongruenceEverywhere.At(
					S,
					arg.TermAs[Fun[A, Real]]("λt:A. real_of_num(F(t) + G(t)) * f(t)"),
					arg.TermAs[Fun[A, Real]]("λt:A. real_of_num(F(t)) * f(t) + real_of_num(G(t)) * f(t)"))))
		arg.Show(
			"which splits",
			By(
				congruent,
				finite,
				Add.At(
					arg.TermAs[Fun[A, Real]]("λt:A. real_of_num(F(t)) * f(t)"),
					arg.TermAs[Fun[A, Real]]("λt:A. real_of_num(G(t)) * f(t)"),
					S)))
	}),
})}

// WeightedDeviationBound — deviations s(u) over a finite set P, with weights
// m(u) ≥ 1 and weighted sum Σ m(u) s(u) = 0, that are all at most c ≥ 0 are at
// least −(Σ m)·c as well: m(u) s(u) is minus the weighted sum of the others,
// which is at most (Σ m − m(u))·c, and a negative s(u) is at least m(u) s(u).
var WeightedDeviationBound = weightedDeviationBoundThm{family.Add(registry.ProofEntry{
	Name: "WeightedDeviationBound",
	Key:  "prop_dec12d7ee9c2d332",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(A). ∀m s:(A → real). ∀c:real. ∀u:A.",
		Hypotheses: []string{
			"finite(P)",
			"∀v:A. v ∈ P ⇒ &1 ≤ m(v)",
			"Σ_{v∈P} m(v) * s(v) = &0",
			"∀v:A. v ∈ P ⇒ s(v) ≤ c",
			"&0 ≤ c",
			"u ∈ P",
		},
		Conclusion: "|s(u)| ≤ (Σ_{v∈P} m(v)) * c",
	}, func(
		a *Argument,
		P *Expr[Set[A]],
		m, s *Arrow[A, Real],
		c *Expr[Real],
		u *Expr[A],
		finite, heavy, balanced, bounded, cNonneg, member Fact,
	) {
		others := a.TermAs[Set[A]]("delete(P, u)")
		weighted := a.TermAs[Fun[A, Real]]("λv:A. m(v) * s(v)")
		finiteOthers := a.Have(
			"the other points are finitely many",
			"finite(delete(P, u))",
			By(finite, finite_set.FiniteSubset, set_order.DeleteSubset))
		termwise := a.Have(
			"each other term m(v) s(v) is at most m(v) c",
			"∀v:A. v ∈ delete(P, u) ⇒ m(v) * s(v) ≤ m(v) * c",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				other := b.Assume()
				inP := b.Have(
					"v lies in P",
					"v ∈ P",
					BySets(other))
				b.Show(
					"m(v) ≥ 1 and s(v) ≤ c",
					ByArith(heavy.At(v), bounded.At(v), inP))
			}))
		othersBound := a.Have(
			"so the weighted sum of the others is at most (Σ_{v≠u} m(v))·c",
			"Σ_{v∈delete(P, u)} m(v) * s(v) ≤ (Σ_{v∈delete(P, u)} m(v)) * c",
			By(
				finiteOthers,
				termwise,
				Monotone.At(others, weighted, a.TermAs[Fun[A, Real]]("λv:A. m(v) * c")),
				ScalarRight.At(c, m, others)))
		split := a.Have(
			"the weighted sum is the term at u plus the others",
			"Σ_{v∈delete(P, u)} m(v) * s(v) = Σ_{v∈P} m(v) * s(v) - m(u) * s(u) ∧ "+
				"Σ_{v∈delete(P, u)} m(v) = Σ_{v∈P} m(v) - m(u)",
			By(finite, member, Delete.At(P, weighted, u), Delete.At(P, m, u)))
		othersWeight := a.Have(
			"the other weights are nonnegative",
			"&0 ≤ Σ_{v∈delete(P, u)} m(v)",
			Derive(func(b *Argument) {
				positive := b.Have(
					"every weight is positive",
					"∀v:A. v ∈ delete(P, u) ⇒ &0 ≤ m(v)",
					Derive(func(d *Argument) {
						v := d.FixAs[A]("v")
						other := d.Assume()
						inP := d.Have(
							"v lies in P",
							"v ∈ P",
							BySets(other))
						d.Show(
							"m(v) ≥ 1",
							ByArith(heavy.At(v), inP))
					}))
				b.Show(
					"a sum of nonnegative reals",
					By(positive, Nonneg.At(others, m)))
			}))
		weightAtU := a.Have(
			"m(u) ≥ 1",
			"&1 ≤ m(u)",
			By(heavy.At(u), member))
		a.Cases(a.Term("&0 ≤ s(u)"))
		a.When(
			"s(u) ≥ 0: it is at most c ≤ (Σ m)·c",
			func(b *Argument, nonnegative Fact) {
				b.Show(
					"Σ m ≥ m(u) ≥ 1 and c ≥ 0",
					ByArith(nonnegative, bounded.At(u), member, cNonneg, split, othersWeight, weightAtU))
			})
		a.Otherwise(
			"s(u) < 0: then s(u) ≥ m(u) s(u) = −Σ_{v≠u} m(v) s(v) ≥ −(Σ m)·c",
			func(b *Argument, negative Fact) {
				b.Show(
					"the term at u balances the others",
					ByArith(negative, balanced, split, othersBound, othersWeight, weightAtU, cNonneg))
			})
	}),
})}
