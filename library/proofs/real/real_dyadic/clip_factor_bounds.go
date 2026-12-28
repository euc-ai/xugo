package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipFactorBounds — a number at most 2^(C·w) in size, expanded in at most 2^(C·w) terms 2^e(j)·v(j)
// with integers v(j) at most 2^(C·w) in size, splits into a deep part, the terms with 2·e(j) ≤ −L·w,
// at most 2^-(2B(C + 2)·w) in size once 8B(C + 2) ≤ L, and the rest, at most 2^(C·w + 1) in size: a
// deep term is at most 2^(−4B(C + 2)·w)·2^(C·w), there are at most 2^(C·w) of them, and the rest is
// the number less its deep part.
var ClipFactorBounds = clipFactorBoundsThm{family.Add(registry.ProofEntry{
	Name: "ClipFactorBounds",
	Key:  "prop_1d7a8799b8f55c6f",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀e v:(num → int). ∀x:real. ∀B C L w:num.",
		Hypotheses: []string{
			"0 < B",
			"8 * B * (C + 2) ≤ L",
			"n ≤ 2 ^ (C * w)",
			"|x| ≤ &2 ^ (C * w)",
			"∀j:num. j < n ⇒ |v(j)| ≤ 2 ^ (C * w)",
			"x = Σ_{j<n} «term»(j)",
		},
		Conclusion: "|Σ_{j∈«deep»} «term»(j)| ≤ real_zpow(&2, -(2 * B * (C + 2) * w)) ∧ " +
			"|Σ_{j∈«rest»} «term»(j)| ≤ real_zpow(&2, C * w + 1)",
		Abbrev: Abbrev{
			{Name: "term", Text: "λj:num. real_zpow(&2, e(j)) * real_of_int(v(j))"},
			{Name: "deep", Text: "{j:num | j < n ∧ 2 * e(j) ≤ -(L * w)}"},
			{Name: "rest", Text: "{j:num | j < n ∧ ¬(2 * e(j) ≤ -(L * w))}"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			e, v *Arrow[Nat, Int],
			x *Expr[Real],
			B, C, L, w *Expr[Nat],
			positive, wide, few, boundedX, boundedV, expansion Fact,
		) {
			two := a.TermAs[Real]("&2")
			cw := a.TermAs[Nat]("C * w")
			deep := a.TermAs[Set[Nat]]("«deep»")
			below := a.TermAs[Set[Nat]]("{j:num | j < n}")
			term := a.TermAs[Fun[Nat, Real]]("«term»")
			deepTermBound := a.TermAs[Real]("real_zpow(&2, -(3 * B * (C + 2) * w))")

			scaled := a.Have(
				"8B(C + 2) ≤ L, scaled by w",
				"8 * B * (C + 2) * w ≤ L * w",
				ByArith(wide))
			room := a.Have(
				"C·w ≤ B(C + 2)·w, as B ≥ 1",
				"C * w ≤ B * (C + 2) * w",
				ByArith(positive))
			coefficients := a.Have(
				"each coefficient, read in the reals, is at most 2^(C·w) in size",
				"∀j:num. j < n ⇒ |real_of_int(v(j))| ≤ real_zpow(&2, C * w)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inRange := b.Assume()
					b.Show(
						"the integer bound passes to the reals, and &2^(C·w) is 2^(C·w)",
						ByArith(
							boundedV.At(j),
							inRange,
							real_int.LessEqBridge.At(b.TermAs[Int]("|v(j)|"), b.TermAs[Int]("2 ^ (C * w)")),
							real_int.AbsBridge.At(v.Apply(j)),
							real_int.OfNumBridge.At(b.TermAs[Nat]("2 ^ (C * w)")),
							real_pow.OfNumPow.At(b.TermAs[Nat]("2"), cw),
							real_zpow.ZpowOfNum.At(two, cw)))
				}))

			// The deep part: few terms, each tiny.
			perTerm := a.Have(
				"a deep term is at most 2^(−3B(C + 2)·w) in size",
				"∀j:num. j ∈ «deep» ⇒ |«term»(j)| ≤ real_zpow(&2, -(3 * B * (C + 2) * w))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					member := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"j < n, and 2·e(j) ≤ −L·w ≤ −8B(C + 2)·w gives e(j) ≤ −4B(C + 2)·w",
							"j < n ∧ e(j) ≤ -(4 * B * (C + 2) * w)",
							ByArith(member, scaled)),
						"j is below n",
						"e(j) is at most −4B(C + 2)·w")
					power := b.TermAs[Real]("real_zpow(&2, e(j))")
					coefficient := b.TermAs[Real]("real_of_int(v(j))")
					b.Show(
						"2^e(j)·|v(j)| ≤ 2^(−4B(C + 2)·w)·2^(C·w) ≤ 2^(−3B(C + 2)·w)",
						ByArith(
							coefficients.At(j),
							parts[0],
							room,
							parts[1],
							real_zpow.ZpowMonoExp.At(two, e.Apply(j), b.TermAs[Int]("-(4 * B * (C + 2) * w)")),
							real_zpow.ZpowPos.At(two, e.Apply(j)),
							real_sgn_abs.AbsMul.At(power, coefficient),
							real_sgn_abs.AbsFixedIffNonneg.At(power),
							real_sgn_abs.AbsNonneg.At(coefficient),
							real_order_ring.LessEqMul2.At(
								power,
								b.TermAs[Real]("real_zpow(&2, -(4 * B * (C + 2) * w))"),
								b.TermAs[Real]("|real_of_int(v(j))|"),
								b.TermAs[Real]("real_zpow(&2, C * w)")),
							real_zpow.ZpowAdd.At(two, b.TermAs[Int]("-(4 * B * (C + 2) * w)"), b.TermAs[Int]("C * w")),
							real_zpow.ZpowMonoExp.At(
								two,
								b.TermAs[Int]("-(4 * B * (C + 2) * w) + C * w"),
								b.TermAs[Int]("-(3 * B * (C + 2) * w)"))))
				}))
			among := a.Have(
				"the deep terms are among the first n",
				"«deep» ⊆ {j:num | j < n}",
				BySets())
			count := a.Have(
				"so there are finitely many deep terms, at most n",
				"finite(«deep») ∧ card(«deep») ≤ n",
				ByArith(
					among,
					num_segment.FiniteBelowStrict.At(n),
					num_segment.CardBelowStrict.At(n),
					finite_set.FiniteSubset.At(deep, below),
					cardinality.CardSubset.At(deep, below)))
			triangle := a.Have(
				"so the deep part is at most card(«deep»)·2^(−3B(C + 2)·w) in size",
				"|Σ_{j∈«deep»} «term»(j)| ≤ &card(«deep») * real_zpow(&2, -(3 * B * (C + 2) * w))",
				By(perTerm, count, real_sum.TriangleBound.At(deep, term, deepTermBound)))
			powers := a.Have(
				"2^(C·w)·2^(−3B(C + 2)·w) ≤ 2^(−2B(C + 2)·w), as C·w ≤ B(C + 2)·w",
				"real_zpow(&2, C * w) * real_zpow(&2, -(3 * B * (C + 2) * w)) ≤ "+
					"real_zpow(&2, -(2 * B * (C + 2) * w))",
				ByArith(
					room,
					real_zpow.ZpowAdd.At(two, a.TermAs[Int]("C * w"), a.TermAs[Int]("-(3 * B * (C + 2) * w)")),
					real_zpow.ZpowMonoExp.At(
						two,
						a.TermAs[Int]("C * w + -(3 * B * (C + 2) * w)"),
						a.TermAs[Int]("-(2 * B * (C + 2) * w)"))))
			fewDeep := a.Have(
				"and there are at most n ≤ 2^(C·w) deep terms",
				"&card(«deep») ≤ real_zpow(&2, C * w)",
				ByArith(count, few, real_pow.OfNumPow.At(a.TermAs[Nat]("2"), cw), real_zpow.ZpowOfNum.At(two, cw)))
			low := a.Have(
				"so the deep part is at most 2^(−2B(C + 2)·w) in size",
				"|Σ_{j∈«deep»} «term»(j)| ≤ real_zpow(&2, -(2 * B * (C + 2) * w))",
				ByArith(
					triangle,
					powers,
					fewDeep,
					real_zpow.ZpowPos.At(two, a.TermAs[Int]("-(3 * B * (C + 2) * w)")),
					real_order_ring.LessEqMulRight.At(
						a.TermAs[Real]("&card(«deep»)"),
						a.TermAs[Real]("real_zpow(&2, C * w)"),
						deepTermBound)))

			// The rest: the number less its deep part.
			deepTest := a.TermAs[Fun[Nat, Bool]]("λj:num. 2 * e(j) ≤ -(L * w)")
			restTest := a.TermAs[Fun[Nat, Bool]]("λj:num. ¬(2 * e(j) ≤ -(L * w))")
			split := a.Have(
				"x is its deep part plus the rest",
				"x = Σ_{j∈«deep»} «term»(j) + Σ_{j∈«rest»} «term»(j)",
				ByArith(
					expansion,
					real_sum.Restrict.At(below, deepTest, term),
					real_sum.Restrict.At(below, restTest, term),
					num_segment.FiniteBelowStrict.At(n),
					real_sum.Add.At(
						a.TermAs[Fun[Nat, Real]]("λj:num. COND(2 * e(j) ≤ -(L * w), «term»(j), &0)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. COND(¬(2 * e(j) ≤ -(L * w)), «term»(j), &0)"),
						below),
					real_sum.CongruenceEverywhere))
			doubled := a.Have(
				"2^(C·w + 1) is twice 2^(C·w)",
				"real_zpow(&2, C * w + 1) = &2 * &2 ^ (C * w)",
				ByArith(
					real_zpow.ZpowAdd.At(two, a.TermAs[Int]("C * w"), a.TermAs[Int]("1")),
					real_zpow.ZpowOne.At(two),
					real_zpow.ZpowOfNum.At(two, cw)))
			lowBelow := a.Have(
				"and the bound on the deep part is below 2^(C·w)",
				"real_zpow(&2, -(2 * B * (C + 2) * w)) ≤ &2 ^ (C * w)",
				ByArith(
					real_zpow.ZpowMonoExp.At(two, a.TermAs[Int]("-(2 * B * (C + 2) * w)"), a.TermAs[Int]("C * w")),
					real_zpow.ZpowOfNum.At(two, cw)))
			a.Show(
				"the deep part is small, and the rest is at most |x| plus the deep part",
				SplitConj(
					Case(
						"the deep part",
						By(low)),
					Case(
						"the rest is at most 2^(C·w) + 2^(C·w) = 2^(C·w + 1)",
						ByArith(split, boundedX, low, doubled, lowBelow))))
		}),
})}
