package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PortAreaPrimitive — the area of two balanced sequences, read through a
// cyclic primitive of the first: when x and y sum to zero over the first n
// indices and q steps by x(i) from each index i to its cyclic successor, the
// area is the pairing of y with 2q + x. The prefix sums X of x write the area
// as the pairing of y with X(i) + X(i + 1), less X(n) times the total of y; q
// is X shifted by q(0), and the shift pairs to zero against the balanced y.
var PortAreaPrimitive = portAreaPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "PortAreaPrimitive",
	Key:  "prop_550afba09fe9122d",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀x y q:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n} x(i) = &0",
			"Σ_{i<n} y(i) = &0",
			"∀i:num. i < n ⇒ q(rem(i + 1, n)) - q(i) = x(i)",
		},
		Conclusion: "port_area(n, x, y) = Σ_{i<n} (&2 * q(i) + x(i)) * y(i)",
	}, portAreaPrimitiveSections),
})}

func portAreaPrimitiveSections(ctx *Script, headline string) *GoalStackNode {
	prefixArea := ctx.Lemma(
		"∀x y:(num → real). ∀n:num. "+
			"    port_area(n, x, y) = "+
			"    Σ_{i<n} (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) - (Σ_{i<n} x(i)) * Σ_{i<n} y(i)",
		func(a *Argument, x, y *Arrow[Nat, Real]) {
			a.Induct("n")
			a.Base(
				"over no indices the area, the pairing and the prefix sums all vanish",
				Simp(Fwd(PortAreaDef), Fwd(real_sum.BelowClauses)),
				ByArith())
			a.Step(
				"one more index adds its cross terms, which factor through the prefix sums",
				func(b *Argument, ih Fact) {
					n := b.TermAs[Nat]("n")
					below := b.TermAs[Set[Nat]]("{i:num | i < n}")
					area := b.Have(
						"index n adds its cross terms with the earlier indices to the area",
						"port_area(suc(n), x, y) = port_area(n, x, y) + Σ_{i<n} (x(i) * y(n) - y(i) * x(n))",
						By(
							PortAreaDef.At(n, x, y),
							PortAreaDef.At(b.TermAs[Nat]("suc(n)"), x, y),
							real_sum.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λk:num. Σ_{i<k} (x(i) * y(k) - y(i) * x(k))"))))
					cross := b.Have(
						"the cross terms factor through the prefix sums",
						"Σ_{i<n} (x(i) * y(n) - y(i) * x(n)) = (Σ_{i<n} x(i)) * y(n) - (Σ_{i<n} y(i)) * x(n)",
						By(
							real_sum.Sub.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λi:num. x(i) * y(n)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. y(i) * x(n)")),
							num_segment.FiniteBelowStrict.At(n),
							real_sum.ScalarRight.At(b.TermAs[Real]("y(n)"), x, below),
							real_sum.ScalarRight.At(b.TermAs[Real]("x(n)"), y, below)))
					pairing := b.Have(
						"index n adds its weight to the pairing",
						"Σ_{i<suc(n)} (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) = "+
							"Σ_{i<n} (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + (Σ_{j<n} x(j) + Σ_{j<suc(n)} x(j)) * y(n)",
						By(real_sum.BelowClauses.At(
							b.TermAs[Fun[Nat, Real]]("λi:num. (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i)"))))
					prefixes := b.Have(
						"the prefix sums of x and y each gain their value at n",
						"Σ_{i<suc(n)} x(i) = Σ_{i<n} x(i) + x(n) ∧ Σ_{i<suc(n)} y(i) = Σ_{i<n} y(i) + y(n)",
						By(real_sum.BelowClauses.At(x), real_sum.BelowClauses.At(y)))
					expanded := b.Have(
						"so the product of the totals and the new weight expand",
						"(Σ_{i<suc(n)} x(i)) * Σ_{i<suc(n)} y(i) = (Σ_{i<n} x(i) + x(n)) * (Σ_{i<n} y(i) + y(n)) ∧ "+
							"(Σ_{j<n} x(j) + Σ_{j<suc(n)} x(j)) * y(n) = (Σ_{j<n} x(j) + (Σ_{j<n} x(j) + x(n))) * y(n)",
						By(prefixes))
					b.Show(
						"the new cross terms are the growth of the pairing less that of the product",
						ByArith(ih, area, cross, pairing, expanded))
				})
		})
	fromPrefix := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀x q:(num → real). ∀i:num.",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ q(rem(j + 1, n)) - q(j) = x(j)",
			"i < n",
		},
		Conclusion: "q(i) = q(0) + Σ_{j<i} x(j)",
	}, func(a *Argument, n *Expr[Nat], x, q *Arrow[Nat, Real], cyclic Fact) {
		a.Induct("i")
		a.Base(
			"at 0 the prefix sum is empty",
			ByArith(real_sum.BelowClauses.At(x)))
		a.Step(
			"before the wrap, q and the prefix sum both grow by x(i)",
			func(b *Argument, ih Fact) {
				i := b.TermAs[Nat]("i")
				next := b.Assume()
				below := b.Have(
					"i is an index as well",
					"i < n",
					ByArith(next, nat_arith.Add1.At(i)))
				step := b.Have(
					"the successor of i does not wrap, so q steps by x(i)",
					"q(suc(i)) - q(i) = x(i)",
					By(
						Normalized,
						cyclic.At(i),
						below,
						next,
						nat_arith.Add1.At(i),
						nat_div_mod.ModLessThan.At(b.TermAs[Nat]("i + 1"), n)))
				prefix := b.Have(
					"the prefix sum grows by x(i)",
					"Σ_{j<suc(i)} x(j) = Σ_{j<i} x(j) + x(i)",
					By(real_sum.BelowClauses.At(x)))
				b.Show(
					"so the offset q(0) persists",
					ByArith(below, step, prefix, ih))
			})
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		n *Expr[Nat],
		x, y, q *Arrow[Nat, Real],
		xBalanced, yBalanced, cyclic Fact,
	) {
		below := a.TermAs[Set[Nat]]("{i:num | i < n}")
		weights := a.Have(
			"at each index 2q + x is the sum of the prefix sums before and after it, shifted by 2q(0)",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < n"},
				Conclusion: "(&2 * q(i) + x(i)) * y(i) = " +
					"(Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + &2 * q(0) * y(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				index := b.Assume()
				offset := b.Have(
					"q is the prefix sum shifted by q(0)",
					"q(i) = q(0) + Σ_{j<i} x(j)",
					By(cyclic, index, At(fromPrefix, n, x, q, i)))
				step := b.Have(
					"and it steps by x(i), as the prefix sum does",
					"Σ_{j<suc(i)} x(j) = Σ_{j<i} x(j) + x(i)",
					By(real_sum.BelowClauses.At(x)))
				weight := b.Have(
					"so 2q(i) + x(i) is the sum of the two prefix sums plus 2q(0)",
					"&2 * q(i) + x(i) = Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j) + &2 * q(0)",
					ByArith(offset, step))
				b.Show(
					"pair it with y(i)",
					ByArith(Scaled(b.TermAs[Real]("y(i)"), weight)))
			}))
		reweighted := a.Have(
			"summed over the indices, the pairing with 2q + x is the prefix pairing plus the shift term",
			"Σ_{i<n} (&2 * q(i) + x(i)) * y(i) = "+
				"Σ_{i<n} ((Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + &2 * q(0) * y(i))",
			BySets(
				weights,
				real_sum.Congruence.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. (&2 * q(i) + x(i)) * y(i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + &2 * q(0) * y(i)"))))
		split := a.Have(
			"the finite sum splits into the two pairings",
			"Σ_{i<n} ((Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + &2 * q(0) * y(i)) = "+
				"Σ_{i<n} (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i) + Σ_{i<n} &2 * q(0) * y(i)",
			By(
				real_sum.Add.At(
					a.TermAs[Fun[Nat, Real]]("λi:num. (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &2 * q(0) * y(i)"),
					below),
				num_segment.FiniteBelowStrict.At(n)))
		shift := a.Have(
			"the constant shift pairs to zero against the balanced y",
			"Σ_{i<n} &2 * q(0) * y(i) = &0",
			ByArith(yBalanced, real_sum.ScalarLeft.At(a.TermAs[Real]("&2 * q(0)"), y, below)))
		area := a.Have(
			"x is balanced, so the area is the prefix pairing",
			"port_area(n, x, y) = Σ_{i<n} (Σ_{j<i} x(j) + Σ_{j<suc(i)} x(j)) * y(i)",
			ByArith(xBalanced, At(prefixArea, x, y, n)))
		a.Show(
			"the area is the pairing with 2q + x",
			ByArith(area, reweighted, split, shift))
	})
}
