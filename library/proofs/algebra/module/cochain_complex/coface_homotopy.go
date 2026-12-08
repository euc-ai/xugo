// coface_homotopy.go — operators h(n, i) from degree n + 1 of one
// alternating coface complex to degree n of another that satisfy the
// cosimplicial homotopy identities give a cochain homotopy: their
// alternating sum. The refinement maps of Čech complexes are homotopic this
// way, through the prism.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CofaceCochainHomotopy — let Q and Q' be complexes whose differentials are
// the alternating sums of cofaces δ and δ', and let h(n, i), for i ≤ n,
// be linear maps from degree n + 1 of Q to degree n of Q' with
// h(n, 0) ∘ δ(n, 0) = f(n), h(n, n) ∘ δ(n, n + 1) = g(n),
// h(n, i) ∘ δ(n, i + 1) = h(n, i + 1) ∘ δ(n, i + 1), and, one degree up,
// h(n + 1, i) ∘ δ(n + 1, j) = δ'(n, j) ∘ h(n, i − 1) for j < i and
// = δ'(n, j − 1) ∘ h(n, i) for i + 1 < j. Then H(m) = Σ_{i < m} (−1)ⁱ h(m − 1, i)
// is a cochain homotopy from f to g: in d'H + Hd the composites through the
// last two identities cancel against d'H in pairs, and the remaining ones
// telescope through the adjacent identity to h(n, 0) ∘ δ(n, 0) − h(n, n) ∘ δ(n, n + 1).
var CofaceCochainHomotopy = cofaceCochainHomotopyThm{family.Add(registry.ProofEntry{
	Name: "CofaceCochainHomotopy",
	Key:  "prop_b17d951b2819dd95",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀δ:(num → num → B → B). " +
			"∀δ':(num → num → C → C). " +
			"∀f g:(num → B → C). " +
			"∀h:(num → num → B → C).",
		Hypotheses: []string{
			"∀n i:num. " +
				"    i ≤ n + 1 ⇒ module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), δ(n, i))",
			"∀n i:num. " +
				"    i ≤ n + 1 ⇒ " +
				"    module_homomorphism(R, complex_module(Q', n), complex_module(Q', n + 1), δ'(n, i))",
			"∀n i:num. " +
				"    i ≤ n ⇒ module_homomorphism(R, complex_module(Q, n + 1), complex_module(Q', n), h(n, i))",
			"∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ h(n, 0, δ(n, 0, u)) = f(n, u) ∧ h(n, n, δ(n, n + 1, u)) = g(n, u)",
			"∀n i:num. ∀u:B. u ∈ Q.terms(n) ∧ i < n ⇒ h(n, i, δ(n, i + 1, u)) = h(n, i + 1, δ(n, i + 1, u))",
			"∀n i j:num. ∀u:B. " +
				"    u ∈ Q.terms(n + 1) ∧ j < i ∧ i ≤ n + 1 ⇒ " +
				"    h(n + 1, i, δ(n + 1, j, u)) = δ'(n, j, h(n, i - 1, u))",
			"∀n i j:num. ∀u:B. " +
				"    u ∈ Q.terms(n + 1) ∧ i + 1 < j ∧ j ≤ n + 2 ⇒ " +
				"    h(n + 1, i, δ(n + 1, j, u)) = δ'(n, j - 1, h(n, i, u))",
			"∀n:num. ∀u:B. " +
				"    u ∈ Q.terms(n) ⇒ " +
				"    Q.d(n, u) = " +
				"    module_sum(Q.add, Q.zero, 0 .. n + 1, λi:num. Q.smul(alternating_sign(i), δ(n, i, u)))",
			"∀n:num. ∀v:C. " +
				"    v ∈ Q'.terms(n) ⇒ " +
				"    Q'.d(n, v) = " +
				"    module_sum(Q'.add, Q'.zero, 0 .. n + 1, λi:num. Q'.smul(alternating_sign(i), δ'(n, i, v)))",
		},
		Conclusion: "cochain_homotopy(R, Q, Q', f, g, «H»)",
		Abbrev: Abbrev{
			{Name: "H", Text: "λm:num. λu:B. " +
				"    module_sum(Q'.add, " +
				"        Q'.zero, " +
				"        {i:num | i < m}, " +
				"        λi:num. Q'.smul(alternating_sign(i), h(m - 1, i, u)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The double sums of the homotopy identity, the signs taken into
		// the entries: the rows i < k + 1 of composites p(i, j) = h(k, i) ∘
		// δ(k, j) and the rows j ≤ k of composites q(j, i) = δ'(k − 1, j) ∘
		// h(k − 1, i). The identities pair every entry off the two diagonals
		// j = i, i + 1 of p with an entry of q of opposite sign, and pair the
		// diagonals with each other, leaving the two corners.
		telescope := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀p q:(num → num → B). ∀k:num.",
			Hypotheses: []string{
				"module_on(R, M)",
				"∀i j:num. i ≤ k ∧ j ≤ k + 1 ⇒ p(i, j) ∈ M.carrier",
				"∀j i:num. j ≤ k ∧ i < k ⇒ q(j, i) ∈ M.carrier",
				"∀i j:num. j < i ∧ i ≤ k ⇒ p(i, j) = -q(j, i - 1)",
				"∀i j:num. i + 1 < j ∧ j ≤ k + 1 ⇒ p(i, j) = -q(j - 1, i)",
				"∀i:num. i < k ⇒ p(i, i + 1) = -p(i + 1, i + 1)",
			},
			Conclusion: "module_sum(M.add, " +
				"    M.zero, " +
				"    0 .. k, " +
				"    λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))) + " +
				"module_sum(M.add, " +
				"    M.zero, " +
				"    {i:num | i < k + 1}, " +
				"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))) = " +
				"p(0, 0) + p(k, k + 1)",
		}, func(a *Argument, R *Expr[RingOps[A]], M *Expr[ModuleOps[A, B]], p, q *Arrow2[Nat, Nat, B],
			moduleM module.ModuleFact[on.R, on.M]) {
			zero := a.TermAs[Nat]("0")
			// The two recursions of a finite sum, opened at a family F of terms.
			segmentClauses := func(c *Argument, F *Expr[Fun[Nat, B]]) []Fact {
				return c.Conjuncts(
					finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(moduleM)).At(F),
					"a sum over 0 .. 0 is its one term",
					"a sum over 0 .. n + 1 adds its last term to the sum over 0 .. n")
			}
			belowClauses := func(c *Argument, F *Expr[Fun[Nat, B]]) []Fact {
				return c.Conjuncts(
					c.Simplified(
						finite_sum.ModuleSumBelowClauses.Read(module.AddMonoidOn.Read(moduleM)).At(F),
						Fwd(nat_arith.Add1)),
					"a sum below 0 is zero",
					"a sum below k + 1 adds its last term to the sum below k")
			}
			zeroIn := group.OneIn.Read(module.AddGroupOn.Read(moduleM))
			a.Induct("k")
			a.Base(
				"with one row and no second rectangle the sum is the row p(0, 0) + p(0, 1)",
				func(b *Argument) {
					given := b.Conjuncts(
						b.Assume(),
						"the entries of p",
						"the entries of q",
						"the entries below",
						"the entries above",
						"the diagonal")
					one := b.TermAs[Nat]("0 + 1")
					entries := b.Have(
						"the row lies in M",
						"∀j:num. j ≤ 0 + 1 ⇒ p(0, j) ∈ M.carrier",
						ByArith(given[0]))
					corners := b.Have(
						"its two entries lie in M",
						"p(0, 0) ∈ M.carrier ∧ p(0, 0 + 1) ∈ M.carrier",
						ByArith(given[0]))
					rowSum := segmentClauses(b, b.TermAs[Fun[Nat, B]]("λj:num. p(0, j)"))
					row := b.Have(
						"the one row is its two entries",
						"module_sum(M.add, M.zero, 0 .. 0 + 1, λj:num. p(0, j)) = p(0, 0) + p(0, 0 + 1)",
						By(entries, corners, rowSum[0], rowSum[1].At(zero)))
					rowIn := b.Have(
						"and its sum lies in M",
						"∀i:num. i < 0 + 1 ⇒ module_sum(M.add, M.zero, 0 .. 0 + 1, λj:num. p(i, j)) ∈ M.carrier",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							bound := c.Assume()
							c.Show(
								"a finite sum of vectors is a vector",
								By(
									c.Have(
										"the row lies in M",
										"∀j:num. j ∈ 0 .. 0 + 1 ⇒ p(i, j) ∈ M.carrier",
										Simp(Fwd(num_segment.MembershipFromZero)),
										ByArith(bound, given[0])),
									num_segment.Finite.At(zero, one),
									module.ModuleSumIn.Read(moduleM).At(
										c.TermAs[Set[Nat]]("0 .. 0 + 1"), c.TermAs[Fun[Nat, B]]("λj:num. p(i, j)"))))
						}))
					rowsSum := belowClauses(
						b, b.TermAs[Fun[Nat, B]]("λi:num. module_sum(M.add, M.zero, 0 .. 0 + 1, λj:num. p(i, j))"))
					rows := b.Have(
						"the sum over i < 1 is the row at 0",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < 0 + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. 0 + 1, λj:num. p(i, j))) = "+
							"M.zero + module_sum(M.add, M.zero, 0 .. 0 + 1, λj:num. p(0, j))",
						By(rowIn, rowsSum[0], rowsSum[1].At(zero)))
					emptyRow := belowClauses(b, b.TermAs[Fun[Nat, B]]("λi:num. q(0, i)"))
					emptySum := segmentClauses(
						b, b.TermAs[Fun[Nat, B]]("λj:num. module_sum(M.add, M.zero, {i:num | i < 0}, λi:num. q(j, i))"))
					empty := b.Have(
						"the second rectangle has no entries",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. 0, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < 0}, λi:num. q(j, i))) = "+
							"M.zero",
						By(zeroIn, emptyRow[0], emptySum[0]))
					emptyIn := b.Have(
						"so its sum lies in M",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. 0, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < 0}, λi:num. q(j, i))) ∈ "+
							"M.carrier",
						By(empty, zeroIn))
					b.Show(
						"the corners are the two entries of the row",
						ByChase(Depth(0), moduleM, corners, rows, row, empty, emptyIn))
				})
			a.Step(
				"the new row and column of the first rectangle cancel the new row and column of the second",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					given := b.Conjuncts(
						b.Assume(),
						"the entries of p",
						"the entries of q",
						"the entries below",
						"the entries above",
						"the diagonal")
					onP, onQ, lower, upper, diagonal := given[0], given[1], given[2], given[3], given[4]
					k := b.TermAs[Nat]("k")
					next := b.TermAs[Nat]("k + 1")
					previous := b.Have(
						"on the smaller rectangles the sum is p(0, 0) + p(k, k + 1)",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))) + "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))) = "+
							"p(0, 0) + p(k, k + 1)",
						By(
							ih,
							b.Have(
								"the smaller first rectangle lies in M",
								"∀i j:num. i ≤ k ∧ j ≤ k + 1 ⇒ p(i, j) ∈ M.carrier",
								ByArith(onP)),
							b.Have(
								"the smaller second rectangle lies in M",
								"∀j i:num. j ≤ k ∧ i < k ⇒ q(j, i) ∈ M.carrier",
								ByArith(onQ)),
							b.Have(
								"its entries below the diagonal pair off",
								"∀i j:num. j < i ∧ i ≤ k ⇒ p(i, j) = -q(j, i - 1)",
								ByArith(lower)),
							b.Have(
								"its entries above the diagonals pair off",
								"∀i j:num. i + 1 < j ∧ j ≤ k + 1 ⇒ p(i, j) = -q(j - 1, i)",
								Derive(func(c *Argument) {
									i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
									inside := c.Assume()
									c.Show(
										"the pair is in the larger rectangle",
										By(
											c.Have(
												"so are its bounds",
												"i + 1 < j ∧ j ≤ k + 1 + 1",
												ByArith(inside)),
											upper.At(i, j)))
								})),
							b.Have(
								"its diagonals pair off",
								"∀i:num. i < k ⇒ p(i, i + 1) = -p(i + 1, i + 1)",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inside := c.Assume()
									c.Show(
										"the pair is in the larger rectangle",
										By(
											c.Have(
												"so is its bound",
												"i < k + 1",
												ByArith(inside)),
											diagonal.At(i)))
								}))))
					rowsIn := b.Have(
						"every row segment of the first rectangle lies in M",
						Statement{
							Binders: "∀i m:num.",
							Hypotheses: []string{
								"i ≤ k + 1",
								"m ≤ k + 1 + 1",
							},
							Conclusion: "module_sum(M.add, M.zero, 0 .. m, λj:num. p(i, j)) ∈ M.carrier",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							m := c.FixAs[Nat]("m")
							bounds := c.Assume()
							entries := c.Have(
								"its entries lie in M",
								"∀j:num. j ∈ 0 .. m ⇒ p(i, j) ∈ M.carrier",
								Simp(Fwd(num_segment.MembershipFromZero)),
								ByArith(bounds, onP))
							c.Show(
								"a finite sum of vectors is a vector",
								By(
									entries,
									num_segment.Finite.At(zero, m),
									module.ModuleSumIn.Read(moduleM).At(
										c.TermAs[Set[Nat]]("0 .. m"), c.TermAs[Fun[Nat, B]]("λj:num. p(i, j)"))))
						}))
					columnsIn := b.Have(
						"every row segment of the second rectangle lies in M",
						Statement{
							Binders: "∀j m:num.",
							Hypotheses: []string{
								"j ≤ k + 1",
								"m ≤ k + 1",
							},
							Conclusion: "module_sum(M.add, M.zero, {i:num | i < m}, λi:num. q(j, i)) ∈ M.carrier",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							m := c.FixAs[Nat]("m")
							bounds := c.Assume()
							entries := c.Have(
								"its entries lie in M",
								"∀i:num. i < m ⇒ q(j, i) ∈ M.carrier",
								ByArith(bounds, onQ))
							c.Show(
								"a finite sum of vectors is a vector",
								By(
									entries,
									num_segment.FiniteBelowStrict.At(m),
									module.ModuleSumIn.Read(moduleM).At(
										c.TermAs[Set[Nat]]("{i:num | i < m}"), c.TermAs[Fun[Nat, B]]("λi:num. q(j, i)"))))
						}))
					// The first rectangle: the new column k + 2 of its old rows,
					// and its new row k + 1.
					firstRows := b.Have(
						"each row of the larger first rectangle is its row "+
							"in the smaller one and its entry in the new column",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ≤ k + 1"},
							Conclusion: "module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j)) = " +
								"module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j)) + p(i, k + 1 + 1)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							row := c.Assume()
							rowSum := segmentClauses(c, c.TermAs[Fun[Nat, B]]("λj:num. p(i, j)"))
							c.Show(
								"split off the entry in the new column",
								By(
									c.Have(
										"the row lies in M",
										"∀j:num. j ≤ k + 1 + 1 ⇒ p(i, j) ∈ M.carrier",
										ByArith(row, onP)),
									rowSum[1].At(next)))
						}))
					rowsSum := belowClauses(
						b, b.TermAs[Fun[Nat, B]]("λi:num. module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j))"))
					peelRow := b.Have(
						"the larger first rectangle is its old rows and its new row",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1 + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j))) = "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j))) + "+
							"module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(k + 1, j))",
						By(
							b.Have(
								"its rows lie in M",
								"∀i:num. i < k + 1 + 1 ⇒ module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j)) ∈ M.carrier",
								ByArith(rowsIn)),
							rowsSum[1].At(next)))
					oldRows := b.Have(
						"its old rows are the smaller rectangle and the new column",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j))) = "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))) + "+
							"module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. p(i, k + 1 + 1))",
						CalcEq(
							Leg(
								b.TermAs[B]("module_sum(M.add, "+
									"    M.zero, "+
									"    {i:num | i < k + 1}, "+
									"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j)) + p(i, k + 1 + 1))"),
								"each old row splits",
								By(
									b.Have(
										"each old row splits",
										Statement{
											Binders:    "∀i:num.",
											Hypotheses: []string{"i < k + 1"},
											Conclusion: "module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(i, j)) = " +
												"module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j)) + p(i, k + 1 + 1)",
										},
										ByArith(firstRows)),
									finite_sum.ModuleSumCongruence)),
							FinalLeg(
								"a sum of sums is the sum of the two sums",
								By(
									num_segment.FiniteBelowStrict.At(next),
									b.Have(
										"the old rows and the new column lie in M",
										Statement{
											Binders: "∀i:num.",
											Hypotheses: []string{
												"i < k + 1",
											},
											Conclusion: "module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j)) ∈ M.carrier ∧ " +
												"p(i, k + 1 + 1) ∈ M.carrier",
										},
										ByArith(rowsIn, onP)),
									finite_sum.ModuleSumAdd.Read(module.AddMonoidOn.Read(moduleM)).At(
										b.TermAs[Set[Nat]]("{i:num | i < k + 1}"),
										b.TermAs[Fun[Nat, B]]("λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))"),
										b.TermAs[Fun[Nat, B]]("λi:num. p(i, k + 1 + 1)")))),
						))
					newRowSum := segmentClauses(b, b.TermAs[Fun[Nat, B]]("λj:num. p(k + 1, j)"))
					newRow := b.Have(
						"the new row is its entries below the diagonal, its diagonal entry and its last entry",
						"module_sum(M.add, M.zero, 0 .. k + 1 + 1, λj:num. p(k + 1, j)) = "+
							"(module_sum(M.add, M.zero, 0 .. k, λj:num. p(k + 1, j)) + p(k + 1, k + 1)) + p(k + 1, k + 1 + 1)",
						By(
							b.Have(
								"the new row lies in M",
								"∀j:num. j ≤ k + 1 + 1 ⇒ p(k + 1, j) ∈ M.carrier",
								ByArith(onP)),
							b.Have(
								"so does its part up to the diagonal",
								"∀j:num. j ≤ k + 1 ⇒ p(k + 1, j) ∈ M.carrier",
								ByArith(onP)),
							newRowSum[1].At(next),
							newRowSum[1].At(k)))
					// The second rectangle: its new row k + 1, and the new column k
					// of its old rows.
					columnsSum := segmentClauses(
						b, b.TermAs[Fun[Nat, B]]("λj:num. module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i))"))
					peelColumn := b.Have(
						"the larger second rectangle is its old rows and its new row",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k + 1, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i))) = "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i))) + "+
							"module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(k + 1, i))",
						By(
							b.Have(
								"its rows lie in M",
								"∀j:num. j ≤ k + 1 ⇒ module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i)) ∈ M.carrier",
								ByArith(columnsIn)),
							columnsSum[1].At(k)))
					secondRows := b.Have(
						"each old row of the second rectangle is its smaller row and its entry in the new column",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ 0 .. k"},
							Conclusion: "module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i)) = " +
								"module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i)) + q(j, k)",
						},
						Simp(Fwd(num_segment.MembershipFromZero)),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							row := c.Assume()
							rowSum := belowClauses(c, c.TermAs[Fun[Nat, B]]("λi:num. q(j, i)"))
							c.Show(
								"split off the entry in the new column",
								By(
									c.Have(
										"the row lies in M",
										"∀i:num. i < k + 1 ⇒ q(j, i) ∈ M.carrier",
										ByArith(row, onQ)),
									rowSum[1].At(k)))
						}))
					oldColumns := b.Have(
						"its old rows are the smaller rectangle and the new column",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(j, i))) = "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))) + "+
							"module_sum(M.add, M.zero, 0 .. k, λj:num. q(j, k))",
						CalcEq(
							Leg(
								b.TermAs[B]("module_sum(M.add, "+
									"    M.zero, "+
									"    0 .. k, "+
									"    λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i)) + q(j, k))"),
								"each old row splits",
								By(secondRows, finite_sum.ModuleSumCongruence)),
							FinalLeg(
								"a sum of sums is the sum of the two sums",
								By(
									num_segment.Finite.At(zero, k),
									b.Have(
										"the old rows and the new column lie in M",
										Statement{
											Binders: "∀j:num.",
											Hypotheses: []string{
												"j ∈ 0 .. k",
											},
											Conclusion: "module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i)) ∈ M.carrier ∧ " +
												"q(j, k) ∈ M.carrier",
										},
										Simp(Fwd(num_segment.MembershipFromZero)),
										ByArith(columnsIn, onQ)),
									finite_sum.ModuleSumAdd.Read(module.AddMonoidOn.Read(moduleM)).At(b.TermAs[Set[Nat]]("0 .. k"),
										b.TermAs[Fun[Nat, B]]("λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))"),
										b.TermAs[Fun[Nat, B]]("λj:num. q(j, k)")))),
						))
					// The new column of the first rectangle cancels the new row of
					// the second, and the new row of the first the new column of
					// the second.
					columnCancel := b.Have(
						"the new column of the first rectangle is minus the new row of the second",
						"module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. p(i, k + 1 + 1)) = "+
							"-module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(k + 1, i))",
						CalcEq(
							Leg(
								b.TermAs[B]("module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. -q(k + 1, i))"),
								"each entry pairs off",
								By(
									b.Have(
										"each entry of the new column pairs off",
										"∀i:num. i < k + 1 ⇒ p(i, k + 1 + 1) = -q(k + 1, i)",
										Derive(func(c *Argument) {
											i := c.FixAs[Nat]("i")
											inside := c.Assume()
											c.Show(
												"it lies above the second diagonal",
												By(
													c.Have(
														"its bounds",
														"i + 1 < k + 1 + 1 ∧ k + 1 + 1 ≤ k + 1 + 1 ∧ k + 1 + 1 - 1 = k + 1",
														ByArith(inside)),
													upper.At(i, c.TermAs[Nat]("k + 1 + 1"))))
										})),
									finite_sum.ModuleSumCongruence)),
							FinalLeg(
								"the sum of the negatives is the negative of the sum",
								By(
									num_segment.FiniteBelowStrict.At(next),
									b.Have(
										"the new row of the second rectangle lies in M",
										"∀i:num. i < k + 1 ⇒ q(k + 1, i) ∈ M.carrier",
										ByArith(onQ)),
									finite_sum.ModuleSumNeg.Read(module.AddAbelianGroupOn.Read(moduleM)).At(
										b.TermAs[Set[Nat]]("{i:num | i < k + 1}"),
										b.TermAs[Fun[Nat, B]]("λi:num. q(k + 1, i)")))),
						))
					newColumnIn := b.Have(
						"the new column of the second rectangle lies in M",
						"∀j:num. j ∈ 0 .. k ⇒ q(j, k) ∈ M.carrier",
						Simp(Fwd(num_segment.MembershipFromZero)),
						ByArith(onQ))
					rowCancel := b.Have(
						"the new row of the first rectangle below the diagonal is minus the new column of the second",
						"module_sum(M.add, M.zero, 0 .. k, λj:num. p(k + 1, j)) = "+
							"-module_sum(M.add, M.zero, 0 .. k, λj:num. q(j, k))",
						CalcEq(
							Leg(
								b.TermAs[B]("module_sum(M.add, M.zero, 0 .. k, λj:num. -q(j, k))"),
								"each entry pairs off",
								By(
									b.Have(
										"each entry of the new row pairs off",
										"∀j:num. j ∈ 0 .. k ⇒ p(k + 1, j) = -q(j, k)",
										Simp(Fwd(num_segment.MembershipFromZero)),
										Derive(func(c *Argument) {
											j := c.FixAs[Nat]("j")
											inside := c.Assume()
											c.Show(
												"it lies below the diagonal",
												By(
													c.Have(
														"its bounds",
														"j < k + 1 ∧ k + 1 ≤ k + 1 ∧ k + 1 - 1 = k",
														ByArith(inside)),
													lower.At(c.TermAs[Nat]("k + 1"), j)))
										})),
									finite_sum.ModuleSumCongruence)),
							FinalLeg(
								"the sum of the negatives is the negative of the sum",
								By(
									num_segment.Finite.At(zero, k),
									newColumnIn,
									finite_sum.ModuleSumNeg.Read(module.AddAbelianGroupOn.Read(moduleM)).At(
										b.TermAs[Set[Nat]]("0 .. k"), b.TermAs[Fun[Nat, B]]("λj:num. q(j, k)")))),
						))
					corners := b.Have(
						"the corner entries lie in M",
						"p(0, 0) ∈ M.carrier ∧ p(k + 1, k + 1) ∈ M.carrier ∧ p(k + 1, k + 1 + 1) ∈ M.carrier",
						ByArith(onP))
					pair := b.Have(
						"the old corner p(k, k + 1) pairs with the new diagonal entry",
						"p(k, k + 1) = -p(k + 1, k + 1)",
						By(
							b.Have(
								"k is below k + 1",
								"k < k + 1",
								ByArith()),
							diagonal.At(k)))
					smaller := b.Have(
						"the smaller rectangles sum to vectors of M",
						"module_sum(M.add, "+
							"    M.zero, "+
							"    {i:num | i < k + 1}, "+
							"    λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))) ∈ "+
							"M.carrier ∧ "+
							"module_sum(M.add, "+
							"    M.zero, "+
							"    0 .. k, "+
							"    λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))) ∈ "+
							"M.carrier",
						By(
							num_segment.FiniteBelowStrict.At(next),
							num_segment.Finite.At(zero, k),
							b.Have(
								"the rows of the smaller first rectangle lie in M",
								"∀i:num. i < k + 1 ⇒ module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j)) ∈ M.carrier",
								ByArith(rowsIn)),
							b.Have(
								"the rows of the smaller second rectangle lie in M",
								"∀j:num. j ∈ 0 .. k ⇒ module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i)) ∈ M.carrier",
								Simp(Fwd(num_segment.MembershipFromZero)),
								ByArith(columnsIn)),
							module.ModuleSumIn.Read(moduleM).At(b.TermAs[Set[Nat]]("{i:num | i < k + 1}"),
								b.TermAs[Fun[Nat, B]]("λi:num. module_sum(M.add, M.zero, 0 .. k + 1, λj:num. p(i, j))")),
							module.ModuleSumIn.Read(moduleM).At(b.TermAs[Set[Nat]]("0 .. k"),
								b.TermAs[Fun[Nat, B]]("λj:num. module_sum(M.add, M.zero, {i:num | i < k}, λi:num. q(j, i))"))))
					newEntries := b.Have(
						"the new row and column of the second rectangle sum to vectors of M",
						"module_sum(M.add, M.zero, {i:num | i < k + 1}, λi:num. q(k + 1, i)) ∈ M.carrier ∧ "+
							"module_sum(M.add, M.zero, 0 .. k, λj:num. q(j, k)) ∈ M.carrier",
						By(
							columnsIn.At(next, next),
							nat_order.LessEqRefl.At(next),
							num_segment.Finite.At(zero, k),
							newColumnIn,
							module.ModuleSumIn.Read(moduleM).At(
								b.TermAs[Set[Nat]]("0 .. k"), b.TermAs[Fun[Nat, B]]("λj:num. q(j, k)"))))
					b.Show(
						"what is left of the new rows and columns is p(k + 1, k + "+
							"1) + p(k + 1, k + 2), and p(k, k + 1) = −p(k + 1, k + 1)",
						ByChase(
							Depth(0),
							moduleM,
							previous,
							peelRow,
							oldRows,
							newRow,
							peelColumn,
							oldColumns,
							columnCancel,
							rowCancel,
							pair,
							corners,
							smaller,
							newEntries))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			Q *Expr[ComplexOps[A, B]],
			QPrime *Expr[ComplexOps[A, C]],
			δ *Expr[Fun3[Nat, Nat, B, B]],
			δPrime *Expr[Fun3[Nat, Nat, C, C]],
			f, g *Expr[Fun2[Nat, B, C]],
			h *Expr[Fun3[Nat, Nat, B, C]],
			cofaces, cofacesPrime, operators, ends, adjacent, lower, upper, differential, differentialPrime Fact,
		) {
			zero := a.TermAs[Nat]("0")
			ops := a.Have(
				"the module in each degree carries the complex's operations on its terms",
				"∀n:num. "+
					"    complex_module(Q, n).add = Q.add ∧ "+
					"    complex_module(Q, n).zero = Q.zero ∧ "+
					"    complex_module(Q, n).smul = Q.smul ∧ "+
					"    complex_module(Q, n).carrier = Q.terms(n) ∧ "+
					"    complex_module(Q', n).add = Q'.add ∧ "+
					"    complex_module(Q', n).zero = Q'.zero ∧ "+
					"    complex_module(Q', n).neg = Q'.neg ∧ "+
					"    complex_module(Q', n).smul = Q'.smul ∧ "+
					"    complex_module(Q', n).carrier = Q'.terms(n)",
				Simp(Fwd(chain_complex.ComplexModuleDef)),
				Basic())
			modules := a.Have(
				"the degrees the operators join are modules",
				"∀n:num. module_on(R, complex_module(Q, n + 1)) ∧ module_on(R, complex_module(Q', n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Show(
						"the source and the target of h(n, 0)",
						By(
							b.Have(
								"0 is an index",
								"0 ≤ n",
								ByArith()),
							operators.At(n, zero),
							module_homomorphism.HomSource,
							module_homomorphism.HomTarget))
				}))
			ring := a.Have(
				"the scalars form a commutative ring",
				"comm_ring_on(R)",
				By(modules.At(zero), module.RingOn))
			signs := comm_ring.AlternatingSignIn.Read(ring)
			sums := a.Have(
				"the alternating sum of the operators is linear in every degree",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        complex_module(Q, n + 1), "+
					"        complex_module(Q', n), "+
					"        λu:B. "+
					"            module_sum(Q'.add, "+
					"                Q'.zero, "+
					"                {i:num | i < n + 1}, "+
					"                λi:num. Q'.smul(alternating_sign(i), h(n, i, u))))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					next := b.TermAs[Nat]("n + 1")
					source := b.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1)")
					target := b.TermAs[ModuleOps[A, C]]("complex_module(Q', n)")
					scaled := b.Have(
						"each signed operator is linear",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < n + 1}"},
							Conclusion: "module_homomorphism(R, " +
								"    complex_module(Q, n + 1), " +
								"    complex_module(Q', n), " +
								"    λu:B. complex_module(Q', n).smul(alternating_sign(i), h(n, i, u)))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							inRange := c.Assume()
							c.Show(
								"a scalar multiple of a homomorphism",
								By(
									c.Have(
										"i is an index of degree n",
										"i ≤ n",
										ByArith(inRange)),
									operators.At(n, i),
									signs.At(i),
									module_homomorphism.HomScalarMultiple.At(R, source, target,
										c.TermAs[Fun[B, C]]("h(n, i)"), c.TermAs[A]("alternating_sign(i)"))))
						}))
					sum := b.Have(
						"so is their sum",
						"module_homomorphism(R, "+
							"    complex_module(Q, n + 1), "+
							"    complex_module(Q', n), "+
							"    λu:B. "+
							"        module_sum(complex_module(Q', n).add, "+
							"            complex_module(Q', n).zero, "+
							"            {i:num | i < n + 1}, "+
							"            λi:num. complex_module(Q', n).smul(alternating_sign(i), h(n, i, u))))",
						By(
							modules.At(n),
							scaled,
							num_segment.FiniteBelowStrict.At(next),
							module_homomorphism.HomFiniteSum.At(R, source, target, b.TermAs[Set[Nat]]("{i:num | i < n + 1}"),
								b.TermAs[Fun2[Nat, B, C]](
									"λi:num. λu:B. complex_module(Q', n).smul(alternating_sign(i), h(n, i, u))"))))
					b.Show(
						"the sum spelled with the operations of Q'",
						By(sum, ops.At(n), module_homomorphism.HomCongruence))
				}))
			a.Show(
				"the alternating sum of the operators is linear and satisfies both homotopy identities",
				Simp(Fwd(CochainHomotopyDef)),
				SplitConjAll(
					Case(
						"the homotopy is linear in every degree",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Do(Simp(Fwd(b.Have(
								"the homotopy at n + 1 is the sum of the operators h(n, i)",
								"n + 1 - 1 = n",
								ByArith()))))
							b.Show(
								"the alternating sum of the operators",
								By(sums.At(n)))
						})),
					Case(
						"in positive degree d'H + Hd is f − g",
						Derive(func(b *Argument) {
							n, u := b.FixAs[Nat]("n"), b.FixAs[B]("u")
							uIn := b.Assume()
							next, top := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("n + 1 + 1")
							b.Do(Simp(Fwd(b.Have(
								"the homotopy in degrees n + 1 and n + 2 is the sum of the operators of degrees n and n + 1",
								"n + 1 - 1 = n ∧ n + 2 - 1 = n + 1 ∧ n + 1 + 1 - 1 = n + 1 ∧ n + 2 = n + 1 + 1",
								ByArith()))))
							homotopyIn := b.Have(
								"the homotopy at u lies in degree n of Q'",
								"module_sum(Q'.add, "+
									"    Q'.zero, "+
									"    {i:num | i < n + 1}, "+
									"    λi:num. Q'.smul(alternating_sign(i), h(n, i, u))) ∈ "+
									"Q'.terms(n)",
								By(uIn, ops.At(n), ops.At(next), sums.At(n), module_homomorphism.HomIn))
							// d'H: each coface of H(u) is the signed sum of the
							// cofaces of the h(n, i, u).
							cofacesOfHomotopy := b.Have(
								"each signed coface of H(u) is the sum of the signed cofaces of the h(n, i, u)",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j ∈ 0 .. n + 1"},
									Conclusion: "Q'.smul(alternating_sign(j), " +
										"    δ'(n, " +
										"        j, " +
										"        module_sum(Q'.add, " +
										"            Q'.zero, " +
										"            {i:num | i < n + 1}, " +
										"            λi:num. Q'.smul(alternating_sign(i), h(n, i, u))))) = " +
										"module_sum(Q'.add, " +
										"    Q'.zero, " +
										"    {i:num | i < n + 1}, " +
										"    λi:num. Q'.smul(alternating_sign(j), Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))))",
								},
								Simp(Fwd(num_segment.MembershipFromZero)),
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									jRange := c.Assume()
									values := c.Have(
										"the h(n, i, u) lie in degree n of Q'",
										"∀i:num. i ∈ {i:num | i < n + 1} ⇒ h(n, i, u) ∈ complex_module(Q', n).carrier",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											inRange := d.Assume()
											d.Show(
												"an operator carries degree n + 1 of Q into degree n of Q'",
												By(
													d.Have(
														"i is an index of degree n",
														"i ≤ n",
														ByArith(inRange)),
													uIn,
													ops.At(next),
													operators.At(n, i),
													module_homomorphism.HomIn))
										}))
									c.Show(
										"δ'(n, j) is linear, and the sign passes into the sum",
										CalcEq(
											Leg(
												c.TermAs[C]("Q'.smul(alternating_sign(j), "+
													"    module_sum(Q'.add, "+
													"        Q'.zero, "+
													"        {i:num | i < n + 1}, "+
													"        λi:num. Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))))"),
												"δ'(n, j) carries the combination to the combination of the images",
												By(
													jRange,
													cofacesPrime.At(n, j),
													values,
													signs,
													num_segment.FiniteBelowStrict.At(next),
													ops.At(n),
													ops.At(next),
													module_homomorphism.HomCombination.At(R,
														c.TermAs[ModuleOps[A, C]]("complex_module(Q', n)"),
														c.TermAs[ModuleOps[A, C]]("complex_module(Q', n + 1)"),
														c.TermAs[Fun[C, C]]("δ'(n, j)"),
														c.TermAs[Set[Nat]]("{i:num | i < n + 1}"),
														c.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
														c.TermAs[Fun[Nat, C]]("λi:num. h(n, i, u)")))),
											FinalLeg(
												"a scalar passes through a finite sum",
												By(
													modules.At(next),
													ops.At(next),
													signs,
													num_segment.FiniteBelowStrict.At(next),
													c.Have(
														"the signed cofaces lie in degree n + 1 of Q'",
														Statement{
															Binders: "∀i:num.",
															Hypotheses: []string{
																"i ∈ {i:num | i < n + 1}",
															},
															Conclusion: "Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u))) ∈ " +
																"complex_module(Q', n + 1).carrier",
														},
														Derive(func(d *Argument) {
															i := d.FixAs[Nat]("i")
															inRange := d.Assume()
															d.Show(
																"a scalar multiple of a coface of a term",
																By(
																	inRange,
																	jRange,
																	values.At(i),
																	signs.At(i),
																	ops.At(n),
																	ops.At(next),
																	modules.At(next),
																	cofacesPrime.At(n, j),
																	module_homomorphism.HomIn,
																	module.SmulIn))
														})),
													module.ModuleSumSmul.At(R,
														c.TermAs[ModuleOps[A, C]]("complex_module(Q', n + 1)"),
														c.TermAs[Set[Nat]]("{i:num | i < n + 1}"),
														c.TermAs[A]("alternating_sign(j)"),
														c.TermAs[Fun[Nat, C]]("λi:num. Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))")))),
										))
								}))
							coboundaryOfHomotopy := b.Have(
								"d'H(u) is the double sum of the signed cofaces of the h(n, i, u)",
								"Q'.d(n, "+
									"    module_sum(Q'.add, "+
									"        Q'.zero, "+
									"        {i:num | i < n + 1}, "+
									"        λi:num. Q'.smul(alternating_sign(i), h(n, i, u)))) = "+
									"module_sum(Q'.add, "+
									"    Q'.zero, "+
									"    0 .. n + 1, "+
									"    λj:num. "+
									"        module_sum(Q'.add, "+
									"            Q'.zero, "+
									"            {i:num | i < n + 1}, "+
									"            λi:num. "+
									"                Q'.smul(alternating_sign(j), "+
									"                    Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u))))))",
								By(
									homotopyIn,
									differentialPrime.At(n, b.TermAs[C]("module_sum(Q'.add, "+
										"    Q'.zero, "+
										"    {i:num | i < n + 1}, "+
										"    λi:num. Q'.smul(alternating_sign(i), h(n, i, u)))")),
									cofacesOfHomotopy,
									finite_sum.ModuleSumCongruence.At(b.TermAs[Op[C]](
										"Q'.add"), b.TermAs[C]("Q'.zero"), b.TermAs[Set[Nat]]("0 .. n + 1"),
										b.TermAs[Fun[Nat, C]]("λj:num. "+
											"    Q'.smul(alternating_sign(j), "+
											"        δ'(n, "+
											"            j, "+
											"            module_sum(Q'.add, "+
											"                Q'.zero, "+
											"                {i:num | i < n + 1}, "+
											"                λi:num. Q'.smul(alternating_sign(i), h(n, i, u)))))"),
										b.TermAs[Fun[Nat, C]]("λj:num. "+
											"    module_sum(Q'.add, "+
											"        Q'.zero, "+
											"        {i:num | i < n + 1}, "+
											"        λi:num. "+
											"            Q'.smul(alternating_sign(j), Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))))"))))
							// Hd: each operator of the coboundary of u is the signed
							// sum of the operators of the cofaces of u.
							facesIn := b.Have(
								"the cofaces of u lie in degree n + 2 of Q",
								"∀j:num. j ∈ 0 .. n + 1 + 1 ⇒ δ(n + 1, j, u) ∈ complex_module(Q, n + 1 + 1).carrier",
								Simp(Fwd(num_segment.MembershipFromZero)),
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									jRange := c.Assume()
									c.Show(
										"a coface carries degree n + 1 into degree n + 2",
										By(jRange, uIn, ops.At(next), cofaces.At(next, j), module_homomorphism.HomIn))
								}))
							operatorsOfCoboundary := b.Have(
								"each signed operator of Q.d(n + 1, u) is the sum of the signed operators of the cofaces of u",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ {i:num | i < n + 1 + 1}"},
									Conclusion: "Q'.smul(alternating_sign(i), h(n + 1, i, Q.d(n + 1, u))) = " +
										"module_sum(Q'.add, " +
										"    Q'.zero, " +
										"    0 .. n + 1 + 1, " +
										"    λj:num. " +
										"        Q'.smul(alternating_sign(i), Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))))",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									iRange := c.Assume()
									index := c.Have(
										"i is an index of degree n + 1",
										"i ≤ n + 1",
										ByArith(iRange))
									c.Show(
										"expand Q.d(n + 1, u); h(n + 1, i) is linear, and the sign passes into the sum",
										CalcEq(
											Leg(
												c.TermAs[C]("Q'.smul(alternating_sign(i), "+
													"    h(n + 1, "+
													"        i, "+
													"        module_sum(Q.add, "+
													"            Q.zero, "+
													"            0 .. n + 1 + 1, "+
													"            λj:num. Q.smul(alternating_sign(j), δ(n + 1, j, u)))))"),
												"expand Q.d(n + 1, u)",
												By(uIn, differential.At(next, u))),
											Leg(
												c.TermAs[C]("Q'.smul(alternating_sign(i), "+
													"    module_sum(Q'.add, "+
													"        Q'.zero, "+
													"        0 .. n + 1 + 1, "+
													"        λj:num. Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))))"),
												"h(n + 1, i) carries the combination to the combination of the images",
												By(
													index,
													operators.At(next, i),
													facesIn,
													signs,
													num_segment.Finite.At(zero, top),
													ops.At(next),
													ops.At(top),
													module_homomorphism.HomCombination.At(R,
														c.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1 + 1)"),
														c.TermAs[ModuleOps[A, C]]("complex_module(Q', n + 1)"),
														c.TermAs[Fun[B, C]]("h(n + 1, i)"),
														c.TermAs[Set[Nat]]("0 .. n + 1 + 1"),
														c.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j)"),
														c.TermAs[Fun[Nat, B]]("λj:num. δ(n + 1, j, u)")))),
											FinalLeg(
												"a scalar passes through a finite sum",
												By(
													modules.At(next),
													ops.At(next),
													signs,
													num_segment.Finite.At(zero, top),
													c.Have(
														"the signed operators of the cofaces lie in degree n + 1 of Q'",
														Statement{
															Binders: "∀j:num.",
															Hypotheses: []string{
																"j ∈ 0 .. n + 1 + 1",
															},
															Conclusion: "Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u))) ∈ " +
																"complex_module(Q', n + 1).carrier",
														},
														Derive(func(d *Argument) {
															j := d.FixAs[Nat]("j")
															jRange := d.Assume()
															d.Show(
																"a scalar multiple of an operator of a coface",
																By(
																	jRange,
																	index,
																	facesIn.At(j),
																	signs.At(j),
																	ops.At(next),
																	ops.At(top),
																	modules.At(next),
																	operators.At(next, i),
																	module_homomorphism.HomIn,
																	module.SmulIn))
														})),
													module.ModuleSumSmul.At(R,
														c.TermAs[ModuleOps[A, C]]("complex_module(Q', n + 1)"),
														c.TermAs[Set[Nat]]("0 .. n + 1 + 1"),
														c.TermAs[A]("alternating_sign(i)"),
														c.TermAs[Fun[Nat, C]]("λj:num. Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))")))),
										))
								}))
							homotopyOfCoboundary := b.Have(
								"H(Q.d(n + 1, u)) is the double sum of the signed operators of the cofaces of u",
								"module_sum(Q'.add, "+
									"    Q'.zero, "+
									"    {i:num | i < n + 1 + 1}, "+
									"    λi:num. Q'.smul(alternating_sign(i), h(n + 1, i, Q.d(n + 1, u)))) = "+
									"module_sum(Q'.add, "+
									"    Q'.zero, "+
									"    {i:num | i < n + 1 + 1}, "+
									"    λi:num. "+
									"        module_sum(Q'.add, "+
									"            Q'.zero, "+
									"            0 .. n + 1 + 1, "+
									"            λj:num. "+
									"                Q'.smul(alternating_sign(i), "+
									"                    Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u))))))",
								By(
									operatorsOfCoboundary,
									finite_sum.ModuleSumCongruence.At(b.TermAs[Op[C]](
										"Q'.add"), b.TermAs[C]("Q'.zero"), b.TermAs[Set[Nat]]("{i:num | i < n + 1 + 1}"),
										b.TermAs[Fun[Nat, C]]("λi:num. Q'.smul(alternating_sign(i), h(n + 1, i, Q.d(n + 1, u)))"),
										b.TermAs[Fun[Nat, C]]("λi:num. "+
											"    module_sum(Q'.add, "+
											"        Q'.zero, "+
											"        0 .. n + 1 + 1, "+
											"        λj:num. "+
											"            Q'.smul(alternating_sign(i), "+
											"                Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))))"))))
							// The telescope, read in degree n + 1 of Q' at the entries
							// p(i, j) = (−1)ⁱ(−1)ʲ h(n + 1, i, δ(n + 1, j, u)) and
							// q(j, i) = (−1)ʲ(−1)ⁱ δ'(n, j, h(n, i, u)).
							degree := b.Have(
								"degree n + 1 of Q' is a module",
								"module_on(R, mk_module(Q'.add, Q'.zero, Q'.neg, Q'.smul, Q'.terms(n + 1)))",
								By(modules.At(next), chain_complex.ComplexModuleDef))
							firstValues := b.Have(
								"the composites h(n + 1, i) ∘ δ(n + 1, j) carry u into degree n + 1 of Q'",
								"∀i j:num. i ≤ n + 1 ∧ j ≤ n + 1 + 1 ⇒ h(n + 1, i, δ(n + 1, j, u)) ∈ Q'.terms(n + 1)",
								Derive(func(c *Argument) {
									i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
									bounds := c.Assume()
									c.Show(
										"a coface into degree n + 2, then an operator into degree n + 1",
										By(
											c.Have(
												"δ(n + 1, j, u) lies in degree n + 2 of Q",
												"δ(n + 1, j, u) ∈ Q.terms(n + 1 + 1)",
												By(bounds, uIn, ops.At(next), ops.At(top), cofaces.At(next, j), module_homomorphism.HomIn)),
											bounds,
											ops.At(next),
											ops.At(top),
											operators.At(next, i),
											module_homomorphism.HomIn))
								}))
							secondValues := b.Have(
								"the composites δ'(n, j) ∘ h(n, i) carry u into degree n + 1 of Q'",
								"∀j i:num. j ≤ n + 1 ∧ i < n + 1 ⇒ δ'(n, j, h(n, i, u)) ∈ Q'.terms(n + 1)",
								Derive(func(c *Argument) {
									j, i := c.FixAs[Nat]("j"), c.FixAs[Nat]("i")
									bounds := c.Assume()
									c.Show(
										"an operator into degree n, then a coface into degree n + 1",
										By(
											c.Have(
												"h(n, i, u) lies in degree n of Q'",
												"h(n, i, u) ∈ Q'.terms(n)",
												By(
													c.Have(
														"i is an index of degree n",
														"i ≤ n",
														ByArith(bounds)),
													uIn,
													ops.At(n),
													ops.At(next),
													operators.At(n, i),
													module_homomorphism.HomIn)),
											bounds,
											ops.At(n),
											ops.At(next),
											cofacesPrime.At(n, j),
											module_homomorphism.HomIn))
								}))
							firstEntries := b.Have(
								"the entries of the first rectangle lie in degree n + 1 of Q'",
								Statement{
									Binders: "∀i j:num.",
									Hypotheses: []string{
										"i ≤ n + 1",
										"j ≤ n + 1 + 1",
									},
									Conclusion: "Q'.smul(alternating_sign(i), " +
										"    Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))) ∈ " +
										"Q'.terms(n + 1)",
								},
								Derive(func(c *Argument) {
									i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
									bounds := c.Assume()
									c.Show(
										"a signed composite",
										ByChase(
											Depth(0),
											degree,
											signs.At(i),
											signs.At(j),
											c.Have(
												"the composite lies in degree n + 1",
												"h(n + 1, i, δ(n + 1, j, u)) ∈ Q'.terms(n + 1)",
												By(bounds, firstValues.At(i, j)))))
								}))
							secondEntries := b.Have(
								"the entries of the second rectangle lie in degree n + 1 of Q'",
								Statement{
									Binders: "∀j i:num.",
									Hypotheses: []string{
										"j ≤ n + 1",
										"i < n + 1",
									},
									Conclusion: "Q'.smul(alternating_sign(j), Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))) ∈ " +
										"Q'.terms(n + 1)",
								},
								Derive(func(c *Argument) {
									j, i := c.FixAs[Nat]("j"), c.FixAs[Nat]("i")
									bounds := c.Assume()
									c.Show(
										"a signed composite",
										ByChase(
											Depth(0),
											degree,
											signs.At(i),
											signs.At(j),
											c.Have(
												"the composite lies in degree n + 1",
												"δ'(n, j, h(n, i, u)) ∈ Q'.terms(n + 1)",
												By(bounds, secondValues.At(j, i)))))
								}))
							belowDiagonal := b.Have(
								"below the diagonal an entry of the first rectangle cancels one of the second",
								Statement{
									Binders: "∀i j:num.",
									Hypotheses: []string{
										"j < i",
										"i ≤ n + 1",
									},
									Conclusion: "Q'.smul(alternating_sign(i), " +
										"    Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))) = " +
										"Q'.neg(Q'.smul(alternating_sign(j), Q'.smul(alternating_sign(i - 1), δ'(n, j, h(n, i - 1, u)))))",
								},
								Derive(func(c *Argument) {
									i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
									bounds := c.Assume()
									previous := c.TermAs[Nat]("i - 1")
									c.Show(
										"h(n + 1, i) ∘ δ(n + 1, j) = δ'(n, j) ∘ h(n, i − 1), and the signs of i and i − 1 are opposite",
										ByChase(
											Depth(0),
											degree,
											signs.At(i),
											signs.At(j),
											signs.At(previous),
											c.Have(
												"the composites agree",
												"h(n + 1, i, δ(n + 1, j, u)) = δ'(n, j, h(n, i - 1, u))",
												By(uIn, bounds, lower.At(n, i, j, u))),
											c.Have(
												"the composite lies in degree n + 1",
												"δ'(n, j, h(n, i - 1, u)) ∈ Q'.terms(n + 1)",
												By(
													c.Have(
														"its bounds",
														"j ≤ n + 1 ∧ i - 1 < n + 1",
														ByArith(bounds)),
													secondValues.At(j, previous))),
											c.Have(
												"the signs of i and i − 1 are opposite",
												"alternating_sign(i) + alternating_sign(i - 1) = R.zero",
												By(
													c.Have(
														"i is a successor",
														"i - 1 + 1 = i",
														ByArith(bounds)),
													comm_ring.AlternatingSignSuc.Read(ring).At(previous)))))
								}))
							aboveDiagonals := b.Have(
								"above the two diagonals an entry of the first rectangle cancels one of the second",
								Statement{
									Binders: "∀i j:num.",
									Hypotheses: []string{
										"i + 1 < j",
										"j ≤ n + 1 + 1",
									},
									Conclusion: "Q'.smul(alternating_sign(i), " +
										"    Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u)))) = " +
										"Q'.neg(Q'.smul(alternating_sign(j - 1), Q'.smul(alternating_sign(i), δ'(n, j - 1, h(n, i, u)))))",
								},
								Derive(func(c *Argument) {
									i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
									bounds := c.Assume()
									previous := c.TermAs[Nat]("j - 1")
									c.Show(
										"h(n + 1, i) ∘ δ(n + 1, j) = δ'(n, j − 1) ∘ h(n, i), and the signs of j and j − 1 are opposite",
										ByChase(
											Depth(0),
											degree,
											signs.At(i),
											signs.At(j),
											signs.At(previous),
											c.Have(
												"the composites agree",
												"h(n + 1, i, δ(n + 1, j, u)) = δ'(n, j - 1, h(n, i, u))",
												By(
													uIn,
													c.Have(
														"its bounds",
														"i + 1 < j ∧ j ≤ n + 2",
														ByArith(bounds)),
													upper.At(n, i, j, u))),
											c.Have(
												"the composite lies in degree n + 1",
												"δ'(n, j - 1, h(n, i, u)) ∈ Q'.terms(n + 1)",
												By(
													c.Have(
														"its bounds",
														"j - 1 ≤ n + 1 ∧ i < n + 1",
														ByArith(bounds)),
													secondValues.At(previous, i))),
											c.Have(
												"the signs of j and j − 1 are opposite",
												"alternating_sign(j) + alternating_sign(j - 1) = R.zero",
												By(
													c.Have(
														"j is a successor",
														"j - 1 + 1 = j",
														ByArith(bounds)),
													comm_ring.AlternatingSignSuc.Read(ring).At(previous)))))
								}))
							diagonals := b.Have(
								"the two diagonals of the first rectangle cancel",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i < n + 1",
									},
									Conclusion: "Q'.smul(alternating_sign(i), " +
										"    Q'.smul(alternating_sign(i + 1), h(n + 1, i, δ(n + 1, i + 1, u)))) = " +
										"Q'.neg(Q'.smul(alternating_sign(i + 1), " +
										"        Q'.smul(alternating_sign(i + 1), h(n + 1, i + 1, δ(n + 1, i + 1, u)))))",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									bound := c.Assume()
									successor := c.TermAs[Nat]("i + 1")
									c.Show(
										"h(n + 1, i) ∘ δ(n + 1, i + 1) = h(n + 1, i + 1) ∘ δ(n "+
											"+ 1, i + 1), and the signs of i and i + 1 are opposite",
										ByChase(
											Depth(0),
											degree,
											signs.At(i),
											signs.At(successor),
											comm_ring.AlternatingSignSuc.Read(ring).At(i),
											c.Have(
												"the composites agree",
												"h(n + 1, i, δ(n + 1, i + 1, u)) = h(n + 1, i + 1, δ(n + 1, i + 1, u))",
												By(uIn, bound, adjacent.At(next, i, u))),
											c.Have(
												"the composite lies in degree n + 1",
												"h(n + 1, i + 1, δ(n + 1, i + 1, u)) ∈ Q'.terms(n + 1)",
												By(
													c.Have(
														"its bounds",
														"i + 1 ≤ n + 1 ∧ i + 1 ≤ n + 1 + 1",
														ByArith(bound)),
													firstValues.At(successor, successor)))))
								}))
							corners := b.Have(
								"the two corners are f(n + 1, u) and −g(n + 1, u)",
								"Q'.smul(alternating_sign(0), Q'.smul(alternating_sign(0), h(n + 1, 0, δ(n + 1, 0, u)))) = "+
									"f(n + 1, u) ∧ "+
									"Q'.smul(alternating_sign(n + 1), "+
									"    Q'.smul(alternating_sign(n + 1 + 1), h(n + 1, n + 1, δ(n + 1, n + 1 + 1, u)))) = "+
									"Q'.neg(g(n + 1, u))",
								ByChase(
									Depth(0),
									degree,
									signs.At(zero),
									signs.At(next),
									signs.At(top),
									b.Have(
										"the composites at the corners are f(n + 1, u) and g(n + 1, u)",
										"h(n + 1, 0, δ(n + 1, 0, u)) = f(n + 1, u) ∧ h(n + 1, n + 1, δ(n + 1, n + 1 + 1, u)) = g(n + 1, u)",
										By(uIn, ends.At(next, u))),
									b.Have(
										"they lie in degree n + 1",
										"h(n + 1, 0, δ(n + 1, 0, u)) ∈ Q'.terms(n + 1) ∧ "+
											"h(n + 1, n + 1, δ(n + 1, n + 1 + 1, u)) ∈ Q'.terms(n + 1)",
										By(
											b.Have(
												"the corners' bounds",
												"0 ≤ n + 1 ∧ 0 ≤ n + 1 + 1 ∧ n + 1 ≤ n + 1 ∧ n + 1 + 1 ≤ n + 1 + 1",
												ByArith()),
											firstValues.At(zero, zero),
											firstValues.At(next, top))),
									b.Have(
										"the sign of 0 is one",
										"alternating_sign(0) = R.one",
										Simp(Fwd(group.AlternatingSignDef)),
										Basic()),
									comm_ring.AlternatingSignSuc.Read(ring).At(next),
									comm_ring.AlternatingSignSquare.Read(ring).At(next)))
							telescoped := b.Have(
								"the two double sums telescope to the corners",
								"Q'.add(module_sum(Q'.add, "+
									"        Q'.zero, "+
									"        0 .. n + 1, "+
									"        λj:num. "+
									"            module_sum(Q'.add, "+
									"                Q'.zero, "+
									"                {i:num | i < n + 1}, "+
									"                λi:num. "+
									"                    Q'.smul(alternating_sign(j), "+
									"                        Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u)))))), "+
									"    module_sum(Q'.add, "+
									"        Q'.zero, "+
									"        {i:num | i < n + 1 + 1}, "+
									"        λi:num. "+
									"            module_sum(Q'.add, "+
									"                Q'.zero, "+
									"                0 .. n + 1 + 1, "+
									"                λj:num. "+
									"                    Q'.smul(alternating_sign(i), "+
									"                        Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u))))))) = "+
									"Q'.add(Q'.smul(alternating_sign(0), Q'.smul(alternating_sign(0), h(n + 1, 0, δ(n + 1, 0, u)))), "+
									"    Q'.smul(alternating_sign(n + 1), "+
									"        Q'.smul(alternating_sign(n + 1 + 1), h(n + 1, n + 1, δ(n + 1, n + 1 + 1, u)))))",
								By(
									degree,
									firstEntries,
									secondEntries,
									belowDiagonal,
									aboveDiagonals,
									diagonals,
									At(telescope, R,
										b.TermAs[ModuleOps[A, C]]("mk_module(Q'.add, Q'.zero, Q'.neg, Q'.smul, Q'.terms(n + 1))"),
										b.TermAs[Fun2[Nat, Nat, C]]("λi:num. λj:num. "+
											"    Q'.smul(alternating_sign(i), Q'.smul(alternating_sign(j), h(n + 1, i, δ(n + 1, j, u))))"),
										b.TermAs[Fun2[Nat, Nat, C]]("λj:num. λi:num. "+
											"    Q'.smul(alternating_sign(j), Q'.smul(alternating_sign(i), δ'(n, j, h(n, i, u))))"),
										next)))
							b.Show(
								"d'H(u) + H(Q.d(n + 1, u)) are the two double sums, which telescope to f(n + 1, u) − g(n + 1, u)",
								By(coboundaryOfHomotopy, homotopyOfCoboundary, telescoped, corners))
						})),
					Case(
						"in degree 0 Hd is f − g",
						Derive(func(b *Argument) {
							u := b.FixAs[B]("u")
							uIn := b.Assume()
							one := b.TermAs[Nat]("0 + 1")
							predecessor := b.Have(
								"the homotopy at 1 is built from the operators of degree 0",
								"1 - 1 = 0",
								ByArith())
							b.Do(Simp(
								Fwd(predecessor),
								Fwd(b.Have(
									"the only operator of degree 0 is h(0, 0)",
									"{i:num | i < 1} = 0 .. 0",
									By(predecessor, num_segment.BelowStrict.At(b.TermAs[Nat]("1")))))))
							indices := b.Have(
								"0 and 1 are indices of the cofaces of degree 0",
								"0 ≤ 0 + 1 ∧ 0 + 1 ≤ 0 + 1 ∧ 0 ≤ 0",
								ByArith())
							degreeOne := b.Have(
								"degree 1 of Q is a module",
								"module_on(R, mk_module(Q.add, Q.zero, Q.neg, Q.smul, Q.terms(0 + 1)))",
								By(indices, cofaces.At(zero, zero), module_homomorphism.HomTarget, chain_complex.ComplexModuleDef))
							degreeZero := b.Have(
								"degree 0 of Q' is a module",
								"module_on(R, mk_module(Q'.add, Q'.zero, Q'.neg, Q'.smul, Q'.terms(0)))",
								By(modules.At(zero), chain_complex.ComplexModuleDef))
							facesIn := b.Have(
								"the two cofaces of u lie in degree 1 of Q",
								"δ(0, 0, u) ∈ Q.terms(0 + 1) ∧ δ(0, 0 + 1, u) ∈ Q.terms(0 + 1)",
								By(
									b.Have(
										"the first coface lies in degree 1 of Q",
										"δ(0, 0, u) ∈ Q.terms(0 + 1)",
										By(indices, uIn, ops.At(zero), ops.At(one), cofaces.At(zero, zero), module_homomorphism.HomIn)),
									b.Have(
										"the second coface lies in degree 1 of Q",
										"δ(0, 0 + 1, u) ∈ Q.terms(0 + 1)",
										By(indices, uIn, ops.At(zero), ops.At(one), cofaces.At(zero, one), module_homomorphism.HomIn))))
							coboundarySum := b.Conjuncts(
								finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(degreeOne)).At(
									b.TermAs[Fun[Nat, B]]("λj:num. Q.smul(alternating_sign(j), δ(0, j, u))")),
								"a sum over 0 .. 0 is its one term",
								"a sum over 0 .. n + 1 adds its last term to the sum over 0 .. n")
							coboundary := b.Have(
								"Q.d(0, u) is the signed sum of the two cofaces",
								"Q.d(0, u) = "+
									"Q.add(Q.smul(alternating_sign(0), δ(0, 0, u)), Q.smul(alternating_sign(0 + 1), δ(0, 0 + 1, u)))",
								By(
									uIn,
									indices,
									differential.At(zero, u),
									coboundarySum[0],
									coboundarySum[1].At(zero),
									b.Have(
										"the signed cofaces lie in degree 1 of Q",
										"∀j:num. j ≤ 0 + 1 ⇒ Q.smul(alternating_sign(j), δ(0, j, u)) ∈ Q.terms(0 + 1)",
										Derive(func(c *Argument) {
											j := c.FixAs[Nat]("j")
											bound := c.Assume()
											c.Show(
												"a signed coface of u",
												ByChase(
													Depth(0),
													degreeOne,
													signs.At(j),
													c.Have(
														"the coface lies in degree 1",
														"δ(0, j, u) ∈ Q.terms(0 + 1)",
														By(uIn, bound, ops.At(zero), ops.At(one), cofaces.At(zero, j), module_homomorphism.HomIn))))
										}))))
							coboundaryIn := b.Have(
								"Q.d(0, u) lies in degree 1 of Q",
								"Q.d(0, u) ∈ Q.terms(0 + 1)",
								ByChase(Depth(0), degreeOne, coboundary, facesIn, signs.At(zero), signs.At(one)))
							homotopySum := b.Conjuncts(
								finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(degreeZero)).At(
									b.TermAs[Fun[Nat, C]]("λi:num. Q'.smul(alternating_sign(i), h(0, i, Q.d(0, u)))")),
								"a sum over 0 .. 0 is its one term",
								"a sum over 0 .. n + 1 adds its last term to the sum over 0 .. n")
							homotopy := b.Have(
								"H(Q.d(0, u)) is the one signed operator h(0, 0)",
								"module_sum(Q'.add, Q'.zero, 0 .. 0, λi:num. Q'.smul(alternating_sign(i), h(0, i, Q.d(0, u)))) = "+
									"Q'.smul(alternating_sign(0), h(0, 0, Q.d(0, u)))",
								By(
									homotopySum[0],
									b.Have(
										"the signed operator of Q.d(0, u) lies in degree 0 of Q'",
										"Q'.smul(alternating_sign(0), h(0, 0, Q.d(0, u))) ∈ Q'.terms(0)",
										ByChase(
											Depth(0),
											degreeZero,
											signs.At(zero),
											b.Have(
												"h(0, 0) carries Q.d(0, u) into degree 0",
												"h(0, 0, Q.d(0, u)) ∈ Q'.terms(0)",
												By(
													indices,
													coboundaryIn,
													ops.At(zero),
													ops.At(one),
													operators.At(zero, zero),
													module_homomorphism.HomIn))))))
							b.Show(
								"h(0, 0) carries δ(0, 0, u) − δ(0, 1, u) to f(0, u) − g(0, u)",
								ByChase(
									Depth(0),
									degreeOne,
									degreeZero,
									facesIn,
									coboundary,
									homotopy,
									b.Have(
										"the composites through the two cofaces are f(0, u) and g(0, u)",
										"h(0, 0, δ(0, 0, u)) = f(0, u) ∧ h(0, 0, δ(0, 0 + 1, u)) = g(0, u)",
										By(uIn, ends.At(zero, u))),
									b.Have(
										"h(0, 0) is linear",
										"module_homomorphism(R, complex_module(Q, 0 + 1), complex_module(Q', 0), h(0, 0))",
										By(indices, operators.At(zero, zero))),
									ops.At(zero),
									ops.At(one),
									b.Have(
										"the sign of 0 is one",
										"alternating_sign(0) = R.one",
										Simp(Fwd(group.AlternatingSignDef)),
										Basic()),
									comm_ring.AlternatingSignSuc.Read(ring).At(zero),
									signs.At(zero),
									signs.At(one)))
						})),
				))
		})
	}),
})}
