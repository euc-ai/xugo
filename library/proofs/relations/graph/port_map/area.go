package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PortAreaSucc — one more index adds to the area the skew product of the new
// entry with the sums of the earlier ones: the area's new row of skew products
// with the earlier indices factors through those sums.
var PortAreaSucc = portAreaSuccThm{family.Add(registry.ProofEntry{
	Name: "PortAreaSucc",
	Key:  "prop_bae7ce4bb40e7e85",
	Build: family.Theorem("∀n:num. ∀x y:(num → real). "+
		"    port_area(suc(n), x, y) = port_area(n, x, y) + (Σ_{i<n} x(i)) * y(n) - (Σ_{i<n} y(i)) * x(n)",
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real]) {
			a.Show(
				"the last index contributes the skew product of the prefix sums with the last entry",
				Simp(
					Fwd(PortAreaDef),
					Fwd(real_sum.BelowClauses),
					Fwd(num_segment.FiniteBelowStrict),
					Fwd(real_sum.Sub),
					Rev(real_sum.ScalarRight)),
				Simp(Fwd(real_ring.RealSubDef), Fwd(real_construction.AddAssoc)),
				Basic())
		}),
})}

// PortAreaConcat — the area of a concatenation is the sum of the areas of its
// two blocks and a cross term, the determinant of the two blocks' sums: by
// induction on the second block, its new last entry forms skew products with
// every earlier entry (PortAreaSucc), and those with the first block add up to
// the cross term through the first block's sums.
var PortAreaConcat = portAreaConcatThm{family.Add(registry.ProofEntry{
	Name: "PortAreaConcat",
	Key:  "prop_569d638331e47895",
	Build: family.Theorem("∀n m:num. ∀x y:(num → real). "+
		"    port_area(n + m, x, y) = "+
		"    port_area(n, x, y) + "+
		"    port_area(m, λi:num. x(n + i), λi:num. y(n + i)) + "+
		"    ((Σ_{i<n} x(i)) * (Σ_{i<m} y(n + i)) - (Σ_{i<n} y(i)) * Σ_{i<m} x(n + i))",
		func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real]) {
			a.Induct(m)
			a.Base(
				"an empty second block has zero area and zero sums",
				Simp(
					Fwd(nat_arith.AddZero),
					Fwd(PortAreaDef),
					Fwd(real_sum.BelowClauses),
					Fwd(real_ring.MulRightZero),
					Fwd(real_ring.SubRefl),
					Fwd(real_ring.AddRightId)),
				Basic())
			a.Step(
				"a new last entry forms skew products with the first "+
					"block and with the earlier entries of the second",
				func(b *Argument, ih Fact) {
					b.Show(
						"split the sums before the new entry into the two blocks",
						Simp(
							Fwd(nat_arith.AddSuc),
							Fwd(PortAreaSucc),
							Fwd(real_sum.BelowClauses),
							Fwd(real_sum.BelowSplit)),
						ByArith(ih))
				})
		}),
})}

// PortAreaSplit — the area of a concatenation whose first block is balanced is
// the sum of the areas of the two blocks, and reversing and negating a list
// negates its area: the cross term of PortAreaConcat vanishes when the first
// block sums to zero, and reversal reindexes the triangle of index pairs by
// i ↦ n − 1 − i, which exchanges the two ends of every pair.
var PortAreaSplit = portAreaSplitThm{family.Add(registry.ProofEntry{
	Name: "PortAreaSplit",
	Key:  "prop_e1e0b6a41f037b4e",
	Reading: "The oriented area of a concatenation whose first block is " +
		"balanced is the sum of the areas of the two blocks. Reversing the " +
		"order and negating both coordinates changes the sign of the area.",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n} x(i) = &0",
			"Σ_{i<n} y(i) = &0",
		},
		Conclusion: "port_area(n + m, x, y) = " +
			"port_area(n, x, y) + port_area(m, λi:num. x(n + i), λi:num. y(n + i)) ∧ " +
			"port_area(n, λi:num. -x(n - 1 - i), λi:num. -y(n - 1 - i)) = -port_area(n, x, y)",
		Abbrev: Abbrev{
			{Name: "below", Text: "λk:num. {r:num | r < k}"},
			{Name: "fibres", Text: "λj:num. {i:num | i < j}"},
			{Name: "dependent triangle", Text: "{(j, i):prod(num, num) | j:num, i:num | j < n ∧ i < j}"},
			{Name: "triangle", Text: "λk:num. {p:prod(num, num) | fst(p) < k ∧ snd(p) < fst(p)}"},
			{Name: "skew", Text: "λp:prod(num, num). x(snd(p)) * y(fst(p)) - y(snd(p)) * x(fst(p))"},
			{Name: "by endpoints", Text: "λj i:num. x(i) * y(j) - y(i) * x(j)"},
			{Name: "reverse pair", Text: "λp:prod(num, num). (n - 1 - snd(p), n - 1 - fst(p))"},
			{Name: "reversed", Text: "λf:(num → real). λi:num. -f(n - 1 - i)"},
			{Name: "reverse skew", Text: "λp:prod(num, num). " +
				"    (-x(n - 1 - snd(p))) * (-y(n - 1 - fst(p))) - (-y(n - 1 - snd(p))) * (-x(n - 1 - fst(p)))"},
			{Name: "negative skew", Text: "λp:prod(num, num). " +
				"    -(x(snd(p)) * y(fst(p)) - y(snd(p)) * x(fst(p)))"},
		},
	}, portAreaSplitSections),
})}

func portAreaSplitSections(ctx *Script, headline string) *GoalStackNode {
	triangleCoordinates := ctx.Lemma("∀n:num. «dependent triangle» = «triangle»(n)",
		func(a *Argument, n *Expr[Nat]) {
			a.Do(BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
		})
	areaAsSum := ctx.Lemma("∀n:num. ∀x y:(num → real). port_area(n, x, y) = sum(«triangle»(n), «skew»)",
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real]) {
			endpoints := a.TermAs[Fun2[Nat, Nat, Real]]("«by endpoints»")
			fibres := a.Have(
				"each ending index has finitely many earlier indices",
				"∀j:num. j ∈ «below»(n) ⇒ finite({i:num | i < j})",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Assume()
					b.Do(By(num_segment.FiniteBelowStrict))
				}),
			)
			fubini := a.Have(
				"finite Fubini collects the two sums over the index pairs",
				"iterated_op(real_add, "+
					"    «below»(n), "+
					"    λj:num. iterated_op(real_add, {i:num | i < j}, λi:num. x(i) * y(j) - y(i) * x(j))) = "+
					"iterated_op(real_add, «dependent triangle», λ(j:num, i:num). x(i) * y(j) - y(i) * x(j))",
				By(
					fibres,
					real_ring.MonoidalAdd,
					num_segment.FiniteBelowStrict,
					monoidal.Fubini.At(
						a.TermAs[Op[Real]]("real_add"),
						a.TermAs[Set[Nat]]("«below»(n)"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("«fibres»"), endpoints),
				),
			)
			pairSum := a.Have(
				"read the summand through the two projections",
				"(Σ_{j<n} Σ_{i<j} (x(i) * y(j) - y(i) * x(j))) = sum(«dependent triangle», «skew»)",
				Simp(Fwd(real_sum.RealSumDef)),
				By(fubini, pairs.PairedLambda.At(endpoints)),
			)
			a.Show(
				"the definition of area gives the sum on the triangle",
				Simp(Fwd(PortAreaDef)),
				By(pairSum, At(triangleCoordinates, n)))
		})

	reverseBounds := ctx.Lemma(Statement{
		Binders:    "∀n i j:num.",
		Hypotheses: []string{"i < j", "j < n"},
		Conclusion: "n - 1 - j < n - 1 - i ∧ " +
			"n - 1 - i < n ∧ " +
			"n - 1 - (n - 1 - i) = i ∧ " +
			"n - 1 - (n - 1 - j) = j",
	}, func(a *Argument, n, i, j *Expr[Nat], bounds Fact) {
		a.Do(SplitConj(
			Case(
				"reversal exchanges the order of the endpoints and is reversible at the earlier index",
				ByArith(bounds)),
			Case(
				"a second application also restores the later index",
				ByArith(bounds)),
		))
	})
	reversal := ctx.Lemma(
		"∀n:num. ∀x y:(num → real). port_area(n, «reversed»(x), «reversed»(y)) = -port_area(n, x, y)",
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real]) {
			triangle := a.TermAs[Set[dart]]("«triangle»(n)")
			reverse := a.TermAs[Fun[dart, dart]]("«reverse pair»")
			involution := a.Have(
				"reverse the two endpoints and exchange them to preserve the triangle",
				Statement{
					Binders:    "∀p:prod(num, num).",
					Hypotheses: []string{"p ∈ «triangle»(n)"},
					Conclusion: "«reverse pair»(p) ∈ «triangle»(n) ∧ «reverse pair»(«reverse pair»(p)) = p",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[dart]("p")
					within := b.Assume()
					indices := b.Have(
						"the endpoints lie in order below the length",
						"snd(p) < fst(p) ∧ fst(p) < n",
						BySets(within))
					reversed := b.Have(
						"the reversed indices are in range and a second reversal restores each",
						"n - 1 - fst(p) < n - 1 - snd(p) ∧ "+
							"n - 1 - snd(p) < n ∧ "+
							"n - 1 - (n - 1 - snd(p)) = snd(p) ∧ "+
							"n - 1 - (n - 1 - fst(p)) = fst(p)",
						By(indices, At(reverseBounds, n, b.TermAs[Nat]("snd(p)"), b.TermAs[Nat]("fst(p)"))),
					)
					b.Do(SplitConj(
						Case(
							"the reversed pair lies in the triangle",
							BySets(reversed, pairs.Fst, pairs.Snd)),
						Case(
							"reversing both endpoints twice restores the pair",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(reversed, pairs.PairEta.At(p))),
					))
				}),
			)
			transport := a.Have(
				"after reindexing, the reversed summand is the negative of the original summand",
				Statement{
					Binders:    "∀p:prod(num, num).",
					Hypotheses: []string{"p ∈ «triangle»(n)"},
					Conclusion: "«reverse pair»(p) ∈ «triangle»(n) ∧ " +
						"«reverse pair»(«reverse pair»(p)) = p ∧ " +
						"«negative skew»(«reverse pair»(p)) = «reverse skew»(p)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[dart]("p")
					within := b.Assume()
					b.Do(SplitConj(
						Case(
							"the reverse pair and its inverse stay in range",
							By(within, involution.At(p))),
						Case(
							"the two minus signs cancel in each product and exchanging endpoints negates the difference",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							ByArith()),
					))
				}),
			)
			reindexed := a.Have(
				"reindex the triangle by its reverse involution",
				"sum(«triangle»(n), «reverse skew») = sum(«triangle»(n), «negative skew»)",
				Simp(Fwd(real_sum.RealSumDef)),
				By(
					transport,
					involution,
					real_ring.MonoidalAdd,
					monoidal.Reindex.At(
						a.TermAs[Op[Real]]("real_add"), triangle, triangle,
						a.TermAs[Fun[dart, Real]]("«reverse skew»"),
						a.TermAs[Fun[dart, Real]]("«negative skew»"), reverse, reverse)),
			)
			outsideSign := a.Have(
				"take the common minus sign outside the triangle sum",
				"sum(«triangle»(n), «reverse skew») = -sum(«triangle»(n), «skew»)",
				By(reindexed, real_sum.Neg.At(a.TermAs[Fun[dart, Real]]("«skew»"), triangle)),
			)
			a.Show(
				"translate back to the two areas",
				By(
					outsideSign,
					At(
						areaAsSum, n, a.TermAs[Fun[Nat, Real]]("«reversed»(x)"), a.TermAs[Fun[Nat, Real]]("«reversed»(y)")),
					At(areaAsSum, n, x, y)))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		n, m *Expr[Nat],
		x, y *Arrow[Nat, Real],
		balance Fact,
	) {
		a.Do(SplitConj(
			Case(
				"a balanced first block makes the cross term vanish",
				ByArith(balance, PortAreaConcat.At(n, m, x, y))),
			Case(
				"negating and reversing the list changes the sign of its area",
				By(reversal)),
		))
	})
}
