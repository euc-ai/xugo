package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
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

// PortAreaCongruence — the oriented area of two lists reads only their entries
// below its length: each skew product in the area pairs two indices below the
// length, where the lists agree, so the rows of skew products sum equally, and
// so do the rows' totals.
var PortAreaCongruence = portAreaCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortAreaCongruence",
	Key:  "prop_449ef6ca778fb840",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x y u v:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ x(i) = u(i) ∧ y(i) = v(i)",
		},
		Conclusion: "port_area(n, x, y) = port_area(n, u, v)",
		Abbrev: Abbrev{
			{Name: "skew of x and y", Text: "λi j:num. x(i) * y(j) - y(i) * x(j)"},
			{Name: "skew of u and v", Text: "λi j:num. u(i) * v(j) - v(i) * u(j)"},
		},
	},
		func(a *Argument, n *Expr[Nat], x, y, u, v *Arrow[Nat, Real], agree Fact) {
			rows := a.Have(
				"for an ending index below n, the rows of skew products sum equally",
				"∀j:num. j ∈ {k:num | k < n} ⇒ Σ_{i<j} «skew of x and y»(i, j) = Σ_{i<j} «skew of u and v»(i, j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					end := b.Assume()
					terms := b.Have(
						"both indices of each skew product lie below n, where the lists agree",
						"∀i:num. i ∈ {k:num | k < j} ⇒ «skew of x and y»(i, j) = «skew of u and v»(i, j)",
						b.ForEach(func(i *Expr[Nat]) Action {
							return BySets(agree.At(i), agree.At(j), end, nat_order.LessThanTrans)
						}))
					b.Show(
						"so the row ending at j sums equally",
						By(
							terms,
							real_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{i:num | i < j}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. «skew of x and y»(i, j)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. «skew of u and v»(i, j)"))))
				}))
			a.Show(
				"so do the sums of the rows over their ending indices",
				Unfold(PortAreaDef),
				By(
					rows,
					real_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} «skew of x and y»(i, j)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} «skew of u and v»(i, j)"))))
		}),
})}

// PortAreaRotation — the area of a closed list of vectors does not depend on
// where the list starts: when x and y sum to zero, starting at index n instead
// of 0 keeps their area. The rotated lists are closed too, so each order splits
// into its two runs (PortAreaClosedSplit), and the two orders have the same
// runs, swapped.
var PortAreaRotation = portAreaRotationThm{family.Add(registry.ProofEntry{
	Name: "PortAreaRotation",
	Key:  "prop_7cc98437f9d2dc16",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n + m} x(i) = &0",
			"Σ_{i<n + m} y(i) = &0",
		},
		Conclusion: "port_area(m + n, " +
			"    λi:num. x(COND(i < m, n + i, i - m)), " +
			"    λi:num. y(COND(i < m, n + i, i - m))) = " +
			"port_area(n + m, x, y)",
		Abbrev: Abbrev{
			{Name: "rotation", Text: "λn m i:num. COND(i < m, n + i, i - m)"},
		},
	},
		func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real], closedX, closedY Fact) {
			rotatedX := a.TermAs[Fun[Nat, Real]]("λi:num. x(«rotation»(n, m, i))")
			rotatedY := a.TermAs[Fun[Nat, Real]]("λi:num. y(«rotation»(n, m, i))")
			runX := a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)")
			runY := a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)")
			wrappedX := a.TermAs[Fun[Nat, Real]]("λi:num. x(«rotation»(n, m, m + i))")
			wrappedY := a.TermAs[Fun[Nat, Real]]("λi:num. y(«rotation»(n, m, m + i))")
			belowM := a.TermAs[Set[Nat]]("{i:num | i < m}")
			belowN := a.TermAs[Set[Nat]]("{i:num | i < n}")
			head := a.Have(
				"the rotated lists begin with the runs of x and y from n",
				"∀i:num. i < m ⇒ x(«rotation»(n, m, i)) = x(n + i) ∧ y(«rotation»(n, m, i)) = y(n + i)",
				a.ForEach(func(i *Expr[Nat]) Action { return Basic() }))
			tail := a.Have(
				"the rotated lists end with the runs of x and y before n",
				"∀i:num. i < n ⇒ x(«rotation»(n, m, m + i)) = x(i) ∧ y(«rotation»(n, m, m + i)) = y(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					shifted := b.Have(
						"the index m + i is not below m and returns to i",
						"¬(m + i < m) ∧ m + i - m = i",
						ByArith())
					b.Show(
						"so the rotated lists read x and y at i",
						By(Normalized, shifted))
				}))
			sums := a.Have(
				"so the runs of the rotated lists sum as the runs of x and y",
				"Σ_{i<m} x(«rotation»(n, m, i)) = Σ_{i<m} x(n + i) ∧ "+
					"Σ_{i<m} y(«rotation»(n, m, i)) = Σ_{i<m} y(n + i) ∧ "+
					"Σ_{i<n} x(«rotation»(n, m, m + i)) = Σ_{i<n} x(i) ∧ "+
					"Σ_{i<n} y(«rotation»(n, m, m + i)) = Σ_{i<n} y(i)",
				BySets(
					tail,
					real_sum.Congruence.At(belowM, rotatedX, runX),
					real_sum.Congruence.At(belowM, rotatedY, runY),
					real_sum.Congruence.At(belowN, wrappedX, x),
					real_sum.Congruence.At(belowN, wrappedY, y)))
			closed := a.Have(
				"hence the rotated lists are closed",
				"Σ_{i<m + n} x(«rotation»(n, m, i)) = &0 ∧ Σ_{i<m + n} y(«rotation»(n, m, i)) = &0",
				ByArith(
					closedX,
					closedY,
					sums,
					real_sum.BelowSplit.At(n, m, x),
					real_sum.BelowSplit.At(n, m, y),
					real_sum.BelowSplit.At(m, n, rotatedX),
					real_sum.BelowSplit.At(m, n, rotatedY)))
			a.Show(
				"both orders split into the same two runs, swapped",
				ByArith(
					head,
					tail,
					closed,
					closedX,
					closedY,
					PortAreaClosedSplit.At(m, n, rotatedX, rotatedY),
					PortAreaClosedSplit.At(n, m, x, y),
					PortAreaCongruence.At(m, rotatedX, rotatedY, runX, runY),
					PortAreaCongruence.At(n, wrappedX, wrappedY, x, y)))
		}),
})}

// PortAreaDropLast — dropping the last entry of a closed list keeps its area:
// that entry is the negative of the sum of the entries before it, so its skew
// products with those sums (PortAreaSucc) cancel.
var PortAreaDropLast = portAreaDropLastThm{family.Add(registry.ProofEntry{
	Name: "PortAreaDropLast",
	Key:  "prop_f9d1ec360d2b5838",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<suc(n)} x(i) = &0",
			"Σ_{i<suc(n)} y(i) = &0",
		},
		Conclusion: "port_area(suc(n), x, y) = port_area(n, x, y)",
	}, func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], closed Fact) {
		last := a.Have(
			"each last entry is the negative of the sum before it",
			"x(n) = -Σ_{i<n} x(i) ∧ y(n) = -Σ_{i<n} y(i)",
			ByArith(closed, real_sum.BelowClauses.At(x), real_sum.BelowClauses.At(y)))
		a.Show(
			"so the last entry's skew products with the sums before it cancel",
			ByArith(last, PortAreaSucc.At(n, x, y)))
	}),
})}

// PortAreaClosedSplit — the area of a closed list is the sum of the areas of
// the two runs it splits into: the runs have opposite sums, so the cross term
// of PortAreaConcat, the determinant of the two sums, vanishes.
var PortAreaClosedSplit = portAreaClosedSplitThm{family.Add(registry.ProofEntry{
	Name: "PortAreaClosedSplit",
	Key:  "prop_d6eaaf1c2318ac9d",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n + m} x(i) = &0",
			"Σ_{i<n + m} y(i) = &0",
		},
		Conclusion: "port_area(n + m, x, y) = " +
			"port_area(n, x, y) + port_area(m, λi:num. x(n + i), λi:num. y(n + i))",
	}, func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real], closed Fact) {
		opposite := a.Have(
			"the sums of the two runs are opposite",
			"Σ_{i<m} x(n + i) = -Σ_{i<n} x(i) ∧ Σ_{i<m} y(n + i) = -Σ_{i<n} y(i)",
			ByArith(closed, real_sum.BelowSplit.At(n, m, x), real_sum.BelowSplit.At(n, m, y)))
		a.Show(
			"so the cross term, the determinant of the two run sums, vanishes",
			ByArith(opposite, PortAreaConcat.At(n, m, x, y)))
	}),
})}

// PortAreaGlue — two closed lists whose last entries cancel glue, without
// those entries, into a closed list whose area is the sum of theirs: each
// block of the glued list sums to minus the entry its list lost, so the glued
// list is closed and splits into its blocks (PortAreaClosedSplit), and each
// block has the area of its list, whose last entry adds none
// (PortAreaDropLast).
var PortAreaGlue = portAreaGlueThm{family.Add(registry.ProofEntry{
	Name: "PortAreaGlue",
	Key:  "prop_7120322e6653acab",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y p q r s:(num → real).",
		Hypotheses: []string{
			"Σ_{i<suc(n)} p(i) = &0",
			"Σ_{i<suc(n)} q(i) = &0",
			"Σ_{i<suc(m)} r(i) = &0",
			"Σ_{i<suc(m)} s(i) = &0",
			"p(n) = -r(m)",
			"q(n) = -s(m)",
			"∀i:num. i < n ⇒ x(i) = p(i) ∧ y(i) = q(i)",
			"∀i:num. i < m ⇒ x(n + i) = r(i) ∧ y(n + i) = s(i)",
		},
		Conclusion: "Σ_{i<n + m} x(i) = &0 ∧ " +
			"Σ_{i<n + m} y(i) = &0 ∧ " +
			"port_area(n + m, x, y) = port_area(suc(n), p, q) + port_area(suc(m), r, s)",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		x, y, p, q, r, s *Arrow[Nat, Real],
		closedP, closedQ, closedR, closedS, cancelX, cancelY, head, tail Fact,
	) {
		before := a.TermAs[Set[Nat]]("{i:num | i < n}")
		after := a.TermAs[Set[Nat]]("{i:num | i < m}")
		shiftX := a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)")
		shiftY := a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)")
		blocks := a.Have(
			"before its last entry, each list sums as its block of the glued list",
			"Σ_{i<n} x(i) = Σ_{i<n} p(i) ∧ "+
				"Σ_{i<n} y(i) = Σ_{i<n} q(i) ∧ "+
				"Σ_{i<m} x(n + i) = Σ_{i<m} r(i) ∧ "+
				"Σ_{i<m} y(n + i) = Σ_{i<m} s(i)",
			BySets(
				head,
				tail,
				real_sum.Congruence.At(before, x, p),
				real_sum.Congruence.At(before, y, q),
				real_sum.Congruence.At(after, shiftX, r),
				real_sum.Congruence.At(after, shiftY, s)))
		closed := a.Have(
			"the cancelling last entries drop out, so the glued list is closed",
			"Σ_{i<n + m} x(i) = &0 ∧ Σ_{i<n + m} y(i) = &0",
			ByArith(
				cancelX,
				cancelY,
				closedR,
				closedS,
				closedP,
				closedQ,
				blocks,
				real_sum.BelowClauses.At(p),
				real_sum.BelowClauses.At(q),
				real_sum.BelowClauses.At(r),
				real_sum.BelowClauses.At(s),
				real_sum.BelowSplit.At(n, m, x),
				real_sum.BelowSplit.At(n, m, y)))
		a.Show(
			"the glued area adds its two blocks, which have the areas of the two lists",
			By(
				head,
				tail,
				closedR,
				closedS,
				closedP,
				closedQ,
				closed,
				PortAreaClosedSplit.At(n, m, x, y),
				PortAreaCongruence.At(n, x, y, p, q),
				PortAreaCongruence.At(m, shiftX, shiftY, r, s),
				PortAreaDropLast.At(n, p, q),
				PortAreaDropLast.At(m, r, s)))
	}),
})}

// PortTotalUnion — over two disjoint finite sets of vertices, the total of two
// dart functions on the union is the sum of their totals on the two sets: the
// total adds the local areas of the vertices, and a sum over a disjoint union
// adds the sums over its parts.
var PortTotalUnion = portTotalUnionThm{family.Add(registry.ProofEntry{
	Name: "PortTotalUnion",
	Key:  "prop_59a9ab2d75bd59c0",
	Build: family.Theorem(Statement{
		Binders:    "∀U W:set(num). ∀f g:(prod(num, num) → real).",
		Hypotheses: []string{"finite(U)", "finite(W)", "disjoint(U, W)"},
		Conclusion: "port_total(U ∪ W, f, g) = port_total(U, f, g) + port_total(W, f, g)",
	}, func(
		a *Argument,
		U, W *Expr[Set[Nat]],
		f, g *Arrow[dart, Real],
		finiteU, finiteW, disjoint Fact,
	) {
		areaAtVertex := a.TermAs[Fun[Nat, Real]](
			"λv:num. port_area(4, λi:num. f((v, i)), λi:num. g((v, i)))")
		a.Show(
			"the local areas add over the disjoint union",
			Simp(Fwd(PortTotalDef)),
			By(finiteU, finiteW, disjoint, real_sum.Union.At(U, W, areaAtVertex)))
	}),
})}

// PortAreaZeroPadding — padding a list with zero entries leaves its oriented
// area unchanged: by induction on the padded length, each zero entry forms
// zero skew products with the prefix sums.
var PortAreaZeroPadding = portAreaZeroPaddingThm{family.Add(registry.ProofEntry{
	Name: "PortAreaZeroPadding",
	Key:  "prop_b74e57438694fd1b",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"n ≤ m",
			"∀i:num. n ≤ i ∧ i < m ⇒ x(i) = &0 ∧ y(i) = &0",
		},
		Conclusion: "port_area(m, x, y) = port_area(n, x, y)",
	},
		func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real]) {
			a.Induct(m)
			a.Base(
				"a list padded to length zero is empty",
				func(b *Argument) {
					padding := b.Assume()
					empty := b.Have(
						"the unpadded length is zero",
						"n = 0",
						ByArith(padding))
					b.Show(
						"both areas are of length zero",
						By(Normalized, empty))
				})
			a.Step(
				"one more zero entry adds no skew products",
				func(b *Argument, ih Fact) {
					padding := b.Assume()
					parts := b.Conjuncts(
						padding,
						"the unpadded length is at most m + 1",
						"the entries from n to m vanish")
					b.Cases(b.TermAs[Bool]("n = suc(m)"))
					b.When(
						"no padding: the two lengths agree",
						func(c *Argument, unpadded Fact) {
							c.Show(
								"the two areas are of one list",
								By(Normalized, unpadded))
						})
					b.Otherwise(
						"the padding reaches index m",
						func(c *Argument, padded Fact) {
							shorter := c.Have(
								"the unpadded length is at most m",
								"n ≤ m",
								ByArith(padded, parts[0]))
							zeroBelow := c.Have(
								"the entries from n to below m vanish",
								"∀i:num. n ≤ i ∧ i < m ⇒ x(i) = &0 ∧ y(i) = &0",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									inPadding := d.Assume()
									d.Show(
										"an index below m is below m + 1",
										By(At(parts[1], i), inPadding, At(nat_order.LessThanSucClause, i, m)))
								}))
							prefix := c.Have(
								"padding to length m leaves the area",
								"port_area(m, x, y) = port_area(n, x, y)",
								By(ih, shorter, zeroBelow))
							lastZero := c.Have(
								"the entries at index m vanish",
								"x(m) = &0 ∧ y(m) = &0",
								By(At(parts[1], m), shorter, At(nat_order.LessThanSucClause, m, m)))
							c.Show(
								"a zero last entry forms zero skew products",
								ByArith(prefix, lastZero, At(PortAreaSucc, m, x, y)))
						})
				})
		}),
})}
