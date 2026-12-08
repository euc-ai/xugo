// abelian_sums.go — finite sums in an abelian group on a set, the fold of
// the group's commutative monoid (abelian_group.MonoidOn): the sum of the
// inverses is the inverse of the sum, and a double sum whose entries cancel
// in adjacent pairs is the identity, the alternating double sum among them.

package finite_sum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumNeg — induction on the finite index set: both empty sums are
// G.one, which is its own inverse; a new index x puts G.inv(F(x)) before
// the sum of the inverses over the indices before it, the inverse of their
// sum by the claim carried there, and G.inv(F(x)) * G.inv(rest) is
// G.inv(F(x) * rest), the group being abelian.
var ModuleSumNeg = moduleSumNegThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumNeg",
	Key:  "prop_f5d0b7078a3bcdca",
	Build: abelian_group.AbelianGroupOn.Law(Statement{
		Binders: "∀s:set(D). ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:D. x ∈ s ⇒ F(x) ∈ G.carrier",
		},
		Conclusion: "module_sum(G.mul, G.one, s, λx:D. G.inv(F(x))) = " +
			"G.inv(module_sum(G.mul, G.one, s, F))",
	},
		func(
			a *Argument,
			abelian abelian_group.AbelianGroupFact[on.G],
			s *Expr[Set[D]],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			monoid := abelian_group.MonoidOn.Read(abelian)
			inverses := a.TermAs[Fun[D, A]]("λx:D. G.inv(F(x))")
			a.Show(
				"the induction carries the equation to every finite index set on which F lies in G, s among them",
				ByInduction(finite_set.FiniteInductFreshOn, hypotheses,
					Case(
						"both empty sums are G.one, which is its own inverse",
						By(group.InvOneOn.Read(grp), ModuleSumEmpty)),
					Case(
						"one more index puts G.inv(F(x)) before the sum of "+
							"the inverses and F(x) under the inverse of the sum",
						Derive(func(b *Argument) {
							x := b.FixAs[D]()
							t := b.FixAs[Set[D]]()
							carried := b.Conjuncts(
								b.Assume(),
								"the sum of the inverses over t is the inverse of the sum",
								"x is a new index of t",
								"t is finite",
								"F(x) lies in G",
								"F lies in G on t")
							rest, notIn, finT, fxIn, onT := carried[0], carried[1], carried[2], carried[3], carried[4]
							restIn := b.Have(
								"the sum of F over t lies in G",
								"module_sum(G.mul, G.one, t, F) ∈ G.carrier",
								By(finT, onT, ModuleSumIn.Read(monoid).At(t, F)))
							u := b.MemberOf[on.G](F.Apply(x), fxIn)
							v := b.MemberOf[on.G](b.TermAs[A]("module_sum(G.mul, G.one, t, F)"), restIn)
							invFxIn := b.Have(
								"G is closed under inverses: G.inv(F(x)) lies in G",
								"G.inv(F(x)) ∈ G.carrier",
								By(group.InvIn.Read(grp).At(u)))
							peel := b.Have(
								"x is a new index: the sum of F over insert(x, t) is F(x) times the sum over t",
								"module_sum(G.mul, G.one, insert(x, t), F) = F(x) * module_sum(G.mul, G.one, t, F)",
								By(notIn, finT, fxIn, onT, ModuleSumInsert.Read(monoid).At(t, x, F)))
							peelInverses := b.Have(
								"and the sum of the inverses, members of G, is G.inv(F(x)) times their sum over t",
								"module_sum(G.mul, G.one, insert(x, t), λy:D. G.inv(F(y))) = "+
									"G.inv(F(x)) * module_sum(G.mul, G.one, t, λy:D. G.inv(F(y)))",
								By(
									group.InvIn.Read(grp),
									notIn,
									finT,
									invFxIn,
									onT,
									ModuleSumInsert.Read(monoid).At(t, x, inverses)))
							b.Show(
								"the sum of the inverses over insert(x, t) is the inverse of the sum",
								CalcEq(
									Leg(
										b.TermAs[A]("G.inv(F(x)) * module_sum(G.mul, G.one, t, λy:D. G.inv(F(y)))"),
										"x is a new index of the inverses",
										By(peelInverses)),
									Leg(
										b.TermAs[A]("G.inv(F(x)) * G.inv(module_sum(G.mul, G.one, t, F))"),
										"the claim carried to t",
										By(rest)),
									Leg(
										b.TermAs[A]("G.inv(F(x) * module_sum(G.mul, G.one, t, F))"),
										"the inverse of a product of two members of G is the product of their inverses",
										By(abelian_group.NegAddOn.Read(abelian).At(u, v))),
									FinalLeg(
										"which is the inverse of the sum of F over insert(x, t)",
										By(peel)),
								))
						}))))
		}),
})}

// ModuleSumAdjacentPairsCancel — a double sum over the rows 0 .. k + 1 and
// the columns 0 .. k is the identity when each entry on or above the
// diagonal is cancelled by the entry one row below its mirror image,
// L(i + 1, j) = G.inv(L(j, i)) for j ≤ i ≤ k. By induction on k: the new
// last row cancels the new last column.
var ModuleSumAdjacentPairsCancel = moduleSumAdjacentPairsCancelThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAdjacentPairsCancel",
	Key:  "prop_506fa7e02758a1bc",
	Build: abelian_group.AbelianGroupOn.Law(Statement{
		Binders: "∀L:(num → num → A). ∀k:num.",
		Hypotheses: []string{
			"∀j i:num. j ≤ k + 1 ∧ i ≤ k ⇒ L(j, i) ∈ G.carrier",
			"∀i j:num. j ≤ i ∧ i ≤ k ⇒ L(i + 1, j) = G.inv(L(j, i))",
		},
		Conclusion: "module_sum(G.mul, " +
			"    G.one, " +
			"    0 .. k + 1, " +
			"    λj:num. module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i))) = " +
			"G.one",
	},
		func(a *Argument, abelian abelian_group.AbelianGroupFact[on.G], L *Arrow2[Nat, Nat, A]) {
			grp := abelian_group.GroupOn.Read(abelian)
			monoid := abelian_group.MonoidOn.Read(abelian)
			a.Induct("k")
			a.Base(
				"with the one column 0, the entry L(0 + 1, 0) cancels L(0, 0)",
				func(b *Argument) {
					parts := b.Conjuncts(
						b.Assume(),
						"the entries lie in G",
						"the pair cancels")
					onRect, pair := parts[0], parts[1]
					zero := b.TermAs[Nat]("0")
					first := b.MemberOf[on.G](b.TermAs[A]("L(0, 0)"), b.Have(
						"L(0, 0) lies in G",
						"L(0, 0) ∈ G.carrier",
						ByArith(onRect)))
					column := b.Have(
						"the column lies in G",
						"∀j:num. j ≤ 0 + 1 ⇒ L(j, 0) ∈ G.carrier",
						ByArith(onRect))
					rows := b.Have(
						"each row is its one entry",
						"∀j:num. j ∈ 0 .. 0 + 1 ⇒ module_sum(G.mul, G.one, 0 .. 0, λi:num. L(j, i)) = L(j, 0)",
						Simp(Fwd(num_segment.MembershipFromZero)),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							row := c.Assume()
							c.Show(
								"a sum over 0 .. 0 is its term",
								By(
									column.At(j),
									row,
									ModuleSumSegmentClauses.Read(monoid).At(c.TermAs[Fun[Nat, A]]("λi:num. L(j, i)"))))
						}))
					b.Show(
						"the two rows cancel",
						CalcEq(
							Leg(
								b.TermAs[A]("module_sum(G.mul, G.one, 0 .. 0 + 1, λj:num. L(j, 0))"),
								"each row is its entry",
								By(rows, ModuleSumCongruence)),
							Leg(
								b.TermAs[A]("L(0, 0) * L(0 + 1, 0)"),
								"the sum over 0 .. 0 + 1 is its two terms",
								By(
									column,
									first,
									ModuleSumSegmentClauses.Read(monoid).At(b.TermAs[Fun[Nat, A]]("λj:num. L(j, 0)")))),
							Leg(
								b.TermAs[A]("L(0, 0) * G.inv(L(0, 0))"),
								"L(0 + 1, 0) is G.inv(L(0, 0))",
								By(Normalized, pair.At(zero, zero), nat_order.LessEqRefl.At(zero))),
							FinalLeg(
								"a member times its inverse is the identity",
								By(first, At(group.RightInverseOn.Read(grp), first))),
						))
				})
			a.Step(
				"the new last row cancels the new last column",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					parts := b.Conjuncts(
						b.Assume(),
						"the entries of the larger rectangle lie in G",
						"its adjacent pairs cancel")
					onRect, pairs := parts[0], parts[1]
					zero, top := b.TermAs[Nat]("0"), b.TermAs[Nat]("k + 1")
					rows := b.TermAs[Set[Nat]]("0 .. k + 1")
					smallerRect := b.Have(
						"the entries of the smaller rectangle lie in G",
						"∀j i:num. j ≤ k + 1 ∧ i ≤ k ⇒ L(j, i) ∈ G.carrier",
						Derive(func(c *Argument) {
							j, i := c.FixAs[Nat]("j"), c.FixAs[Nat]("i")
							inside := c.Assume()
							bounds := c.Have(
								"the entry is in the larger rectangle",
								"j ≤ k + 1 + 1 ∧ i ≤ k + 1",
								ByArith(inside))
							c.Show(
								"so it lies in G",
								By(bounds, onRect.At(j, i)))
						}))
					smallerPairs := b.Have(
						"and its adjacent pairs cancel",
						"∀i j:num. j ≤ i ∧ i ≤ k ⇒ L(i + 1, j) = G.inv(L(j, i))",
						Derive(func(c *Argument) {
							i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
							inside := c.Assume()
							bounds := c.Have(
								"the pair is in the larger rectangle",
								"j ≤ i ∧ i ≤ k + 1",
								ByArith(inside))
							c.Show(
								"so it cancels",
								By(bounds, pairs.At(i, j)))
						}))
					previous := b.Have(
						"the smaller rectangle sums to the identity",
						"module_sum(G.mul, "+
							"    G.one, "+
							"    0 .. k + 1, "+
							"    λj:num. module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i))) = "+
							"G.one",
						By(ih, smallerRect, smallerPairs))
					entries := b.Have(
						"every row segment of the larger rectangle lies in G",
						Statement{
							Binders: "∀j m:num.",
							Hypotheses: []string{
								"j ≤ k + 1 + 1",
								"m ≤ k + 1",
							},
							Conclusion: "module_sum(G.mul, G.one, 0 .. m, λi:num. L(j, i)) ∈ G.carrier",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							m := c.FixAs[Nat]("m")
							bounds := c.Assume()
							onRow := c.Have(
								"its entries lie in G",
								"∀i:num. i ∈ 0 .. m ⇒ L(j, i) ∈ G.carrier",
								Simp(Fwd(num_segment.MembershipFromZero)),
								ByArith(bounds, onRect))
							c.Show(
								"a finite sum of members of G is a member",
								By(
									onRow,
									num_segment.Finite.At(zero, m),
									ModuleSumIn.Read(monoid).At(
										c.TermAs[Set[Nat]]("0 .. m"), c.TermAs[Fun[Nat, A]]("λi:num. L(j, i)"))))
						}))
					fullRows := b.Have(
						"every row of the larger rectangle sums to a member of G",
						"∀j:num. j ≤ k + 1 + 1 ⇒ module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(j, i)) ∈ G.carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							row := c.Assume()
							c.Show(
								"a row segment to the last column",
								By(row, nat_order.LessEqRefl.At(top), entries.At(j, top)))
						}))
					newColumn := b.Have(
						"the new column lies in G",
						"∀j:num. j ≤ k + 1 ⇒ L(j, k + 1) ∈ G.carrier",
						ByArith(onRect))
					columnSum := b.MemberOf[on.G](
						b.TermAs[A]("module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1))"),
						b.Have(
							"and so does its sum",
							"module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1)) ∈ G.carrier",
							By(
								newColumn,
								num_segment.MembershipFromZero,
								num_segment.Finite.At(zero, top),
								ModuleSumIn.Read(monoid).At(rows, b.TermAs[Fun[Nat, A]]("λj:num. L(j, k + 1)")))))
					rowSplit := b.Have(
						"each upper row is its row in the smaller rectangle and its entry in the new column",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ≤ k + 1",
							},
							Conclusion: "module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(j, i)) = " +
								"module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i)) * L(j, k + 1)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							row := c.Assume()
							onRow := c.Have(
								"the row lies in G",
								"∀i:num. i ≤ k + 1 ⇒ L(j, i) ∈ G.carrier",
								ByArith(row, onRect))
							c.Show(
								"split off the entry in the last column",
								By(onRow, ModuleSumSegmentClauses.Read(monoid).At(c.TermAs[Fun[Nat, A]]("λi:num. L(j, i)"))))
						}))
					upperTerms := b.Have(
						"the upper rows of the smaller rectangle and the new column lie in G",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ 0 .. k + 1",
							},
							Conclusion: "module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i)) ∈ G.carrier ∧ " +
								"L(j, k + 1) ∈ G.carrier",
						},
						Simp(Fwd(num_segment.MembershipFromZero)),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							row := c.Assume()
							bounds := c.Have(
								"the row is in the larger rectangle, the smaller row inside the larger one",
								"j ≤ k + 1 + 1 ∧ k ≤ k + 1",
								ByArith(row))
							c.Show(
								"by the row segments and the new column",
								By(row, bounds, entries.At(j, c.TermAs[Nat]("k")), newColumn.At(j)))
						}))
					upperRows := b.Have(
						"the upper rows sum to the smaller rectangle times the new column",
						"module_sum(G.mul, "+
							"    G.one, "+
							"    0 .. k + 1, "+
							"    λj:num. module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(j, i))) = "+
							"module_sum(G.mul, "+
							"    G.one, "+
							"    0 .. k + 1, "+
							"    λj:num. module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i))) * "+
							"module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1))",
						CalcEq(
							Leg(
								b.TermAs[A](
									"module_sum(G.mul, "+
										"    G.one, "+
										"    0 .. k + 1, "+
										"    λj:num. module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i)) * L(j, k + 1))"),
								"split every upper row",
								By(rowSplit, num_segment.MembershipFromZero, ModuleSumCongruence)),
							FinalLeg(
								"and sum the two parts apart",
								By(
									upperTerms,
									num_segment.Finite.At(zero, top),
									ModuleSumAdd.Read(monoid).At(
										rows,
										b.TermAs[Fun[Nat, A]]("λj:num. module_sum(G.mul, G.one, 0 .. k, λi:num. L(j, i))"),
										b.TermAs[Fun[Nat, A]]("λj:num. L(j, k + 1)")))),
						))
					lastPairs := b.Have(
						"each entry of the new last row cancels its partner in the new column",
						"∀j:num. j ≤ k + 1 ⇒ L(k + 1 + 1, j) = G.inv(L(j, k + 1))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							row := c.Assume()
							c.Show(
								"the pair at (k + 1, j)",
								By(row, nat_order.LessEqRefl.At(top), pairs.At(top, j)))
						}))
					lastRow := b.Have(
						"so the new last row sums to the inverse of the new column",
						"module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(k + 1 + 1, i)) = "+
							"G.inv(module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1)))",
						CalcEq(
							Leg(
								b.TermAs[A]("module_sum(G.mul, G.one, 0 .. k + 1, λj:num. G.inv(L(j, k + 1)))"),
								"invert the column entry by entry",
								By(lastPairs, num_segment.MembershipFromZero, ModuleSumCongruence)),
							FinalLeg(
								"a sum of inverses is the inverse of the sum",
								By(
									newColumn,
									num_segment.MembershipFromZero,
									num_segment.Finite.At(zero, top),
									ModuleSumNeg.Read(abelian).At(rows, b.TermAs[Fun[Nat, A]]("λj:num. L(j, k + 1)")))),
						))
					b.Show(
						"the larger rectangle is the smaller one, the new column and its inverse",
						CalcEq(
							Leg(
								b.TermAs[A](
									"module_sum(G.mul, "+
										"    G.one, "+
										"    0 .. k + 1, "+
										"    λj:num. module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(j, i))) * "+
										"module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(k + 1 + 1, i))"),
								"split off the new last row",
								By(
									fullRows,
									ModuleSumSegmentClauses.Read(monoid).At(
										b.TermAs[Fun[Nat, A]]("λj:num. module_sum(G.mul, G.one, 0 .. k + 1, λi:num. L(j, i))")))),
							Leg(
								b.TermAs[A]("G.one * "+
									"module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1)) * "+
									"G.inv(module_sum(G.mul, G.one, 0 .. k + 1, λj:num. L(j, k + 1)))"),
								"the upper rows are the smaller rectangle and the new column, the last row its inverse",
								By(upperRows, previous, lastRow)),
							FinalLeg(
								"which cancel",
								By(
									columnSum,
									At(group.LeftIdentityOn.Read(grp), columnSum),
									At(group.RightInverseOn.Read(grp), columnSum))),
						))
				})
		}),
})}

// ModuleSumAlternatingPairsCancel — the alternating double sum of L over
// the rows 0 .. k + 1 and the columns 0 .. k, the entry at (j, i) negated
// j + i times, is the identity when the entry one row below each mirror
// image repeats it, L(i + 1, j) = L(j, i) for j ≤ i ≤ k: the repetition is
// negated once more, so the signed entries cancel in adjacent pairs
// (ModuleSumAdjacentPairsCancel).
var ModuleSumAlternatingPairsCancel = moduleSumAlternatingPairsCancelThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAlternatingPairsCancel",
	Key:  "prop_770c49512a236dc5",
	Build: abelian_group.AbelianGroupOn.Law(Statement{
		Binders: "∀L:(num → num → A). ∀k:num.",
		Hypotheses: []string{
			"∀j i:num. j ≤ k + 1 ∧ i ≤ k ⇒ L(j, i) ∈ G.carrier",
			"∀i j:num. j ≤ i ∧ i ≤ k ⇒ L(i + 1, j) = L(j, i)",
		},
		Conclusion: "module_sum(G.mul, " +
			"    G.one, " +
			"    0 .. k + 1, " +
			"    λj:num. " +
			"        module_sum(G.mul, G.one, 0 .. k, λi:num. alternating_sign(L(j, i), G.inv, j + i))) = " +
			"G.one",
	},
		func(
			a *Argument,
			abelian abelian_group.AbelianGroupFact[on.G],
			L *Arrow2[Nat, Nat, A],
			k *Expr[Nat],
			onRect, repeats Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			signed := a.Have(
				"the signed entries lie in G",
				"∀j i:num. j ≤ k + 1 ∧ i ≤ k ⇒ alternating_sign(L(j, i), G.inv, j + i) ∈ G.carrier",
				Derive(func(b *Argument) {
					j, i := b.FixAs[Nat]("j"), b.FixAs[Nat]("i")
					inside := b.Assume()
					b.Show(
						"an entry negated j + i times",
						By(inside, onRect.At(j, i), group.AlternatingSignIn.Read(grp)))
				}))
			opposite := a.Have(
				"the repetition one row below is negated once more",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"j ≤ i",
						"i ≤ k",
					},
					Conclusion: "alternating_sign(L(i + 1, j), G.inv, i + 1 + j) = " +
						"G.inv(alternating_sign(L(j, i), G.inv, j + i))",
				},
				Derive(func(b *Argument) {
					i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
					inside := b.Assume()
					step := b.Have(
						"i + 1 + j is one more than j + i",
						"i + 1 + j = suc(j + i)",
						ByArith())
					b.Show(
						"the repeated entry, negated once more",
						step.Rw(),
						Simp(Fwd(group.AlternatingSignDef)),
						By(Normalized, inside, repeats.At(i, j)))
				}))
			a.Show(
				"so the signed entries cancel in adjacent pairs",
				By(
					signed,
					opposite,
					ModuleSumAdjacentPairsCancel.Read(abelian).At(
						a.TermAs[Fun2[Nat, Nat, A]]("λj:num. λi:num. alternating_sign(L(j, i), G.inv, j + i)"),
						k)))
		}),
})}
