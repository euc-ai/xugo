package port_surgery

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// PairArea — the area of two lists of two entries is the skew product of their entries.
var PairArea = pairAreaThm{family.Add(registry.ProofEntry{
	Name: "PairArea",
	Key:  "prop_b000fe8b0dfb7a84",
	Build: family.Theorem("∀p q:(num → real). port_area(2, p, q) = p(0) * q(1) - q(0) * p(1)",
		func(a *Argument, p, q *Arrow[Nat, Real]) {
			peels := a.Have(
				"each index adds its skew products with the earlier entries",
				"port_area(2, p, q) = port_area(1, p, q) + (Σ_{i<1} p(i)) * q(1) - (Σ_{i<1} q(i)) * p(1) ∧ "+
					"port_area(1, p, q) = port_area(0, p, q) + (Σ_{i<0} p(i)) * q(0) - (Σ_{i<0} q(i)) * p(0)",
				By(
					port_map.PortAreaSucc.At(a.TermAs[Nat]("1"), p, q),
					port_map.PortAreaSucc.At(a.TermAs[Nat]("0"), p, q)))
			empty := a.Have(
				"the empty list has no area",
				"port_area(0, p, q) = &0",
				Unfold(port_map.PortAreaDef),
				By(real_sum.BelowClauses))
			belowP := a.Have(
				"the sums of p peel off one entry at a time",
				"Σ_{i<0} p(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} p(i) = Σ_{i<k} p(i) + p(k)",
				By(real_sum.BelowClauses.At(p)))
			belowQ := a.Have(
				"and so do those of q",
				"Σ_{i<0} q(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} q(i) = Σ_{i<k} q(i) + q(k)",
				By(real_sum.BelowClauses.At(q)))
			first := a.Have(
				"the sums below 1 are the first entries",
				"Σ_{i<1} p(i) = Σ_{i<0} p(i) + p(0) ∧ Σ_{i<1} q(i) = Σ_{i<0} q(i) + q(0)",
				By(belowP, belowQ))
			a.Show(
				"so only the skew product of the two entries is left",
				ByArith(peels, empty, belowP, belowQ, first))
		}),
})}

// ClosedFourArea — the area of two closed lists of four entries is the skew product of their first
// two entries plus that of their last two. The area is the sum of the six skew products of pairs of
// entries (PortAreaSucc), and the four that pair an entry of the first half with one of the second
// cancel, the second half of each list being minus its first.
var ClosedFourArea = closedFourAreaThm{family.Add(registry.ProofEntry{
	Name: "ClosedFourArea",
	Key:  "prop_b611ec312a051efb",
	Build: family.Theorem(Statement{
		Binders: "∀p q:(num → real).",
		Hypotheses: []string{
			"Σ_{i<4} p(i) = &0",
			"Σ_{i<4} q(i) = &0",
		},
		Conclusion: "port_area(4, p, q) = p(0) * q(1) - q(0) * p(1) + (p(2) * q(3) - q(2) * p(3))",
	}, func(a *Argument, p, q *Arrow[Nat, Real], closedP, closedQ Fact) {
		peels := a.Have(
			"each index adds its skew products with the earlier entries",
			"port_area(4, p, q) = port_area(3, p, q) + (Σ_{i<3} p(i)) * q(3) - (Σ_{i<3} q(i)) * p(3) ∧ "+
				"port_area(3, p, q) = port_area(2, p, q) + (Σ_{i<2} p(i)) * q(2) - (Σ_{i<2} q(i)) * p(2) ∧ "+
				"port_area(2, p, q) = port_area(1, p, q) + (Σ_{i<1} p(i)) * q(1) - (Σ_{i<1} q(i)) * p(1) ∧ "+
				"port_area(1, p, q) = port_area(0, p, q) + (Σ_{i<0} p(i)) * q(0) - (Σ_{i<0} q(i)) * p(0)",
			By(
				port_map.PortAreaSucc.At(a.TermAs[Nat]("3"), p, q),
				port_map.PortAreaSucc.At(a.TermAs[Nat]("2"), p, q),
				port_map.PortAreaSucc.At(a.TermAs[Nat]("1"), p, q),
				port_map.PortAreaSucc.At(a.TermAs[Nat]("0"), p, q)))
		empty := a.Have(
			"the empty list has no area",
			"port_area(0, p, q) = &0",
			Unfold(port_map.PortAreaDef),
			By(real_sum.BelowClauses))
		belowP := a.Have(
			"the sums of p peel off one entry at a time",
			"Σ_{i<0} p(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} p(i) = Σ_{i<k} p(i) + p(k)",
			By(real_sum.BelowClauses.At(p)))
		belowQ := a.Have(
			"and so do those of q",
			"Σ_{i<0} q(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} q(i) = Σ_{i<k} q(i) + q(k)",
			By(real_sum.BelowClauses.At(q)))
		prefixes := a.Have(
			"the sums below 1, 2 and 3",
			"Σ_{i<1} p(i) = Σ_{i<0} p(i) + p(0) ∧ "+
				"Σ_{i<2} p(i) = Σ_{i<1} p(i) + p(1) ∧ "+
				"Σ_{i<3} p(i) = Σ_{i<2} p(i) + p(2) ∧ "+
				"Σ_{i<1} q(i) = Σ_{i<0} q(i) + q(0) ∧ "+
				"Σ_{i<2} q(i) = Σ_{i<1} q(i) + q(1) ∧ "+
				"Σ_{i<3} q(i) = Σ_{i<2} q(i) + q(2)",
			By(belowP, belowQ))
		expanded := a.Have(
			"so the area is the sum of the six skew products, and the last entries close the lists",
			"port_area(4, p, q) = "+
				"p(0) * q(1) - "+
				"q(0) * p(1) + "+
				"(p(0) * q(2) - q(0) * p(2)) + "+
				"(p(1) * q(2) - q(1) * p(2)) + "+
				"(p(0) * q(3) - q(0) * p(3)) + "+
				"(p(1) * q(3) - q(1) * p(3)) + "+
				"(p(2) * q(3) - q(2) * p(3)) ∧ "+
				"p(3) = -(p(0) + p(1) + p(2)) ∧ "+
				"q(3) = -(q(0) + q(1) + q(2))",
			ByArith(
				peels,
				empty,
				belowP,
				belowQ,
				prefixes,
				closedP,
				closedQ,
				At(real_sum.SumBelowFour, p),
				At(real_sum.SumBelowFour, q)))
		a.Show(
			"the four skew products across the two halves cancel",
			ByArith(expanded))
	}),
})}

// AreaPairChange — changing two consecutive entries k and k + 1 of two lists, keeping their sums,
// changes the area by the change in the pair's own skew product. Split the lists before k and
// after k + 1 (PortAreaConcat): the blocks before and after the pair are unchanged, and so are the
// cross terms, which read the pair only through its sums.
var AreaPairChange = areaPairChangeThm{family.Add(registry.ProofEntry{
	Name: "AreaPairChange",
	Key:  "prop_937a673fa9145c2f",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀x y x' y':(num → real).",
		Hypotheses: []string{
			"k + 1 < n",
			"∀i:num. i < n ∧ ¬(i = k) ∧ ¬(i = k + 1) ⇒ x'(i) = x(i) ∧ y'(i) = y(i)",
			"x'(k) + x'(k + 1) = x(k) + x(k + 1)",
			"y'(k) + y'(k + 1) = y(k) + y(k + 1)",
		},
		Conclusion: "port_area(n, x', y') = " +
			"port_area(n, x, y) + " +
			"(x'(k) * y'(k + 1) - y'(k) * x'(k + 1)) - " +
			"(x(k) * y(k + 1) - y(k) * x(k + 1))",
	}, areaPairChangeSections),
})}

func areaPairChangeSections(ctx *Script, headline string) *GoalStackNode {
	// The area of two lists of k entries, then a pair, then m more: the areas of the three blocks
	// and the cross terms, which read a block through its sum and the pair through its two entries.
	blocks := ctx.Lemma(Statement{
		Binders:    "∀n k m:num. ∀x y:(num → real).",
		Hypotheses: []string{"n = k + (2 + m)"},
		Conclusion: "port_area(n, x, y) = " +
			"port_area(k, x, y) + " +
			"(x(k) * y(k + 1) - " +
			"    y(k) * x(k + 1) + " +
			"    port_area(m, λi:num. x(k + (2 + i)), λi:num. y(k + (2 + i))) + " +
			"    ((x(k) + x(k + 1)) * (Σ_{i<m} y(k + (2 + i))) - " +
			"        (y(k) + y(k + 1)) * Σ_{i<m} x(k + (2 + i)))) + " +
			"((Σ_{i<k} x(i)) * (y(k) + y(k + 1) + Σ_{i<m} y(k + (2 + i))) - " +
			"    (Σ_{i<k} y(i)) * (x(k) + x(k + 1) + Σ_{i<m} x(k + (2 + i))))",
	}, func(a *Argument, n, k, m *Expr[Nat], x, y *Arrow[Nat, Real], length Fact) {
		two := a.TermAs[Nat]("2")
		xFrom := a.TermAs[Fun[Nat, Real]]("λi:num. x(k + i)")
		yFrom := a.TermAs[Fun[Nat, Real]]("λi:num. y(k + i)")
		split := a.Have(
			"the lists split before k and again after k + 1",
			"port_area(n, x, y) = "+
				"port_area(k, x, y) + "+
				"(port_area(2, λi:num. x(k + i), λi:num. y(k + i)) + "+
				"    port_area(m, λi:num. x(k + (2 + i)), λi:num. y(k + (2 + i))) + "+
				"    ((Σ_{i<2} x(k + i)) * (Σ_{i<m} y(k + (2 + i))) - "+
				"        (Σ_{i<2} y(k + i)) * Σ_{i<m} x(k + (2 + i)))) + "+
				"((Σ_{i<k} x(i)) * (Σ_{i<2 + m} y(k + i)) - (Σ_{i<k} y(i)) * Σ_{i<2 + m} x(k + i))",
			By(
				length,
				port_map.PortAreaConcat.At(k, a.TermAs[Nat]("2 + m"), x, y),
				port_map.PortAreaConcat.At(two, m, xFrom, yFrom)))
		pairSums := a.Have(
			"the pair's sums are its two entries",
			"Σ_{i<2} x(k + i) = x(k) + x(k + 1) ∧ Σ_{i<2} y(k + i) = y(k) + y(k + 1)",
			ByArith(At(real_sum.SumBelowTwo, xFrom), At(real_sum.SumBelowTwo, yFrom)))
		pairArea := a.Have(
			"and its area their skew product",
			"port_area(2, λi:num. x(k + i), λi:num. y(k + i)) = x(k) * y(k + 1) - y(k) * x(k + 1)",
			ByArith(At(PairArea, xFrom, yFrom)))
		runSums := a.Have(
			"the run after k sums as the pair and the last block",
			"Σ_{i<2 + m} x(k + i) = x(k) + x(k + 1) + Σ_{i<m} x(k + (2 + i)) ∧ "+
				"Σ_{i<2 + m} y(k + i) = y(k) + y(k + 1) + Σ_{i<m} y(k + (2 + i))",
			ByArith(pairSums, real_sum.BelowSplit.At(two, m, xFrom), real_sum.BelowSplit.At(two, m, yFrom)))
		a.Show(
			"so the split reads the pair through its two entries",
			ByArith(split, pairSums, pairArea, runSums))
	})

	return ctx.Theorem(headline, func(
		a *Argument,
		n, k *Expr[Nat],
		x, y, xʹ, yʹ *Arrow[Nat, Real],
		pair, agree, sumX, sumY Fact,
	) {
		m, mDef := a.LetAs[Nat]("m", "n - (k + 2)")
		length := a.Have(
			"n is k, then the pair, then m more",
			"n = k + (2 + m)",
			ByArith(pair, mDef))
		before := a.Have(
			"before k the lists agree",
			"∀i:num. i < k ⇒ x'(i) = x(i) ∧ y'(i) = y(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				early := b.Assume()
				away := b.Have(
					"i lies below n and off the pair",
					"i < n ∧ ¬(i = k) ∧ ¬(i = k + 1)",
					ByArith(early, pair))
				b.Show(
					"so the lists agree at i",
					By(agree.At(i), away))
			}))
		after := a.Have(
			"after k + 1 they agree",
			"∀i:num. i < m ⇒ x'(k + (2 + i)) = x(k + (2 + i)) ∧ y'(k + (2 + i)) = y(k + (2 + i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				late := b.Assume()
				away := b.Have(
					"k + 2 + i lies below n and off the pair",
					"k + (2 + i) < n ∧ ¬(k + (2 + i) = k) ∧ ¬(k + (2 + i) = k + 1)",
					ByArith(late, mDef, pair))
				b.Show(
					"so the lists agree there",
					By(agree.At(b.TermAs[Nat]("k + (2 + i)")), away))
			}))
		head := a.Have(
			"so the first blocks have equal areas and sums",
			"port_area(k, x', y') = port_area(k, x, y) ∧ "+
				"Σ_{i<k} x'(i) = Σ_{i<k} x(i) ∧ "+
				"Σ_{i<k} y'(i) = Σ_{i<k} y(i)",
			By(before, port_map.PortAreaCongruence.At(k, xʹ, yʹ, x, y), real_sum.Congruence))
		tail := a.Have(
			"and so do the last blocks",
			"port_area(m, λi:num. x'(k + (2 + i)), λi:num. y'(k + (2 + i))) = "+
				"port_area(m, λi:num. x(k + (2 + i)), λi:num. y(k + (2 + i))) ∧ "+
				"Σ_{i<m} x'(k + (2 + i)) = Σ_{i<m} x(k + (2 + i)) ∧ "+
				"Σ_{i<m} y'(k + (2 + i)) = Σ_{i<m} y(k + (2 + i))",
			By(
				after,
				port_map.PortAreaCongruence.At(
					m,
					a.TermAs[Fun[Nat, Real]]("λi:num. x'(k + (2 + i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. y'(k + (2 + i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. x(k + (2 + i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. y(k + (2 + i))")),
				real_sum.Congruence))
		crosses := a.Have(
			"so the cross terms, which read the blocks through their sums and the pair through its sum, agree",
			"(x'(k) + x'(k + 1)) * (Σ_{i<m} y'(k + (2 + i))) = "+
				"(x(k) + x(k + 1)) * (Σ_{i<m} y(k + (2 + i))) ∧ "+
				"(y'(k) + y'(k + 1)) * (Σ_{i<m} x'(k + (2 + i))) = "+
				"(y(k) + y(k + 1)) * (Σ_{i<m} x(k + (2 + i))) ∧ "+
				"(Σ_{i<k} x'(i)) * (y'(k) + y'(k + 1) + Σ_{i<m} y'(k + (2 + i))) = "+
				"(Σ_{i<k} x(i)) * (y(k) + y(k + 1) + Σ_{i<m} y(k + (2 + i))) ∧ "+
				"(Σ_{i<k} y'(i)) * (x'(k) + x'(k + 1) + Σ_{i<m} x'(k + (2 + i))) = "+
				"(Σ_{i<k} y(i)) * (x(k) + x(k + 1) + Σ_{i<m} x(k + (2 + i)))",
			By(head, tail, sumX, sumY))
		a.Show(
			"every term but the pair's own skew product agrees",
			ByArith(length, At(blocks, n, k, m, xʹ, yʹ), At(blocks, n, k, m, x, y), head, tail, crosses))
	})
}
