package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeDeficitBound sums the local deficit bounds in a binary tree.
// A far subtree doubles in size at each level and triples the query
// depth. Only one such subtree contributes at the root.
var TreeDeficitBound = treeDeficitBoundThm{family.Add(registry.ProofEntry{
	Name: "TreeDeficitBound",
	Key:  "prop_d180d6ad161005d8",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀n:num. " +
			"∀T F:(num → num → real → D → real). " +
			"∀A u:real. " +
			"∀R G:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"∀j:num. ∀v:real. j < 2 ^ n ∧ &0 ≤ v ⇒ ultra_below(U, T(n, j, v), λi:D. &0)",
			"∀d j:num. ∀v:real. " +
				"    d < n ∧ j < 2 ^ d ∧ &0 ≤ v ⇒ " +
				"    ultra_below(U, " +
				"        T(d, j, v), " +
				"        λi:D. F(d, j, v, i) + T(suc(d), 2 * j, &3 * v, i) + T(suc(d), 2 * j + 1, &3 * v, i))",
			"∀d j:num. ∀v:real. d < n ∧ j < 2 ^ d ∧ &0 ≤ v ⇒ ultra_below(U, F(d, j, v), λi:D. v * A)",
			"&0 ≤ u",
			"ultra_below(U, G, λi:D. u * A)",
			"n = 0 ⇒ R = G",
			"0 < n ⇒ ultra_below(U, R, λi:D. G(i) + T(0, 0, &3 * u, i))",
		},
		Conclusion: "ultra_below(U, R, λi:D. (&1 + &3 * «cost»(n)) * u * A)",
		Abbrev: Abbrev{
			{Name: "cost", Text: "λh:num. (&6 ^ h - &1) / &5"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			addBound := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀x y z:(D → real). ∀a b c:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"ultra_below(U, x, λi:D. y(i) + z(i))",
					"ultra_below(U, y, λi:D. a)",
					"ultra_below(U, z, λi:D. b)",
					"a + b = c",
				},
				Conclusion: "ultra_below(U, x, λi:D. c)",
			},
				Opening(Unfold(probe_limit.UltraBelowDef), func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					x, y, z *Arrow[D, Real],
					a, b, c *Expr[Real],
					filter, split, first, second, total Fact,
				) {
					arg.FixAs[Real]("e")
					positive := arg.Assume()
					third := arg.TermAs[Real]("e / &3")
					estimate := arg.Have(
						"Allow one third of the tolerance in each comparison",
						"∀i:D. x(i) < y(i) + z(i) + e / &3 ∧ y(i) < a + e / &3 ∧ z(i) < b + e / &3 ⇒ x(i) < c + e",
						ByArith(total))
					within := arg.Have(
						"The three large sets meet inside the desired comparison set",
						"{i:D | x(i) < y(i) + z(i) + e / &3} ∩ {i:D | y(i) < a + e / &3} ∩ {i:D | z(i) < b + e / &3} ⊆ "+
							"{i:D | x(i) < c + e}",
						BySets(estimate))
					arg.Show(
						"The filter contains the comparison set",
						ByArith(
							filter,
							positive,
							within,
							split.At(third),
							first.At(third),
							second.At(third),
							ultrafilter.UltraOnDef.At(U)))
				}))
			reflexive := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀x:(D → real).",
				Hypotheses: []string{
					"ultra_on(U)",
				},
				Conclusion: "ultra_below(U, x, x)",
			},
				Opening(Unfold(probe_limit.UltraBelowDef), func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					x *Arrow[D, Real],
					filter Fact,
				) {
					a.FixAs[Real]("e")
					positive := a.Assume()
					all := a.Have(
						"Each value lies below itself plus a positive tolerance",
						"∀i:D. x(i) < x(i) + e",
						ByArith(positive))
					a.Show(
						"The comparison set is the whole space",
						BySets(filter, all, ultrafilter.UltraOnDef.At(U)))
				}))
			subtree := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀n:num. " +
					"∀T F:(num → num → real → D → real). " +
					"∀A:real. " +
					"∀h d j:num. " +
					"∀v:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"∀j:num. ∀v:real. j < 2 ^ n ∧ &0 ≤ v ⇒ ultra_below(U, T(n, j, v), λi:D. &0)",
					"∀d j:num. ∀v:real. " +
						"    d < n ∧ j < 2 ^ d ∧ &0 ≤ v ⇒ " +
						"    ultra_below(U, " +
						"        T(d, j, v), " +
						"        λi:D. F(d, j, v, i) + T(suc(d), 2 * j, &3 * v, i) + T(suc(d), 2 * j + 1, &3 * v, i))",
					"∀d j:num. ∀v:real. d < n ∧ j < 2 ^ d ∧ &0 ≤ v ⇒ ultra_below(U, F(d, j, v), λi:D. v * A)",
					"d + h = n",
					"j < 2 ^ d",
					"&0 ≤ v",
				},
				Conclusion: "ultra_below(U, T(d, j, v), λi:D. «cost»(h) * v * A)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					n *Expr[Nat],
					T, F *Expr[Fun3[Nat, Nat, Real, Fun[D, Real]]],
					A *Expr[Real],
					filter, leaves, recursion, local Fact,
				) {
					a.Induct("h")
					a.Base(
						"A subtree of height zero is a leaf",
						func(b *Argument) {
							b.FixAs[Nat]("d")
							j := b.FixAs[Nat]("j")
							v := b.FixAs[Real]("v")
							node := b.Assume()
							zero := b.Have(
								"At the last level the geometric sum is empty",
								"d = n ∧ «cost»(0) * v * A = &0",
								ByArith(node, real_pow.PowExpZeroClause.At(b.TermAs[Real]("&6"))))
							b.Show(
								"The leaf has no deficit",
								By(leaves.At(j, v), zero, node))
						})
					a.Step(
						"Charge one gate and both subtrees at triple depth",
						func(b *Argument, shorter Fact) {
							d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
							v := b.FixAs[Real]("v")
							node := b.Assume()
							children := b.Have(
								"Both children lie on the next level and have height h",
								"d < n ∧ suc(d) + h = n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d) ∧ &0 ≤ &3 * v",
								ByArith(node, nat_arith.PowTwoSuc.At(d)))
							next, depth := b.TermAs[Nat]("suc(d)"), b.TermAs[Real]("&3 * v")
							partial := b.TermAs[Fun[D, Real]]("λi:D. F(d, j, v, i) + T(suc(d), 2 * j, &3 * v, i)")
							childCost := b.TermAs[Real]("«cost»(h) * (&3 * v) * A")
							subtotal := b.TermAs[Real]("v * A + «cost»(h) * (&3 * v) * A")
							left := b.Have(
								"Add the gate cost and the left subtree",
								"ultra_below(U, "+
									"    λi:D. F(d, j, v, i) + T(suc(d), 2 * j, &3 * v, i), "+
									"    λi:D. v * A + «cost»(h) * (&3 * v) * A)",
								By(
									filter,
									node,
									children,
									local.At(d, j, v),
									shorter.At(next, b.TermAs[Nat]("2 * j"), depth),
									At(reflexive, U, partial),
									At(
										addBound,
										U,
										partial,
										b.TermAs[Fun[D, Real]]("F(d, j, v)"),
										b.TermAs[Fun[D, Real]]("T(suc(d), 2 * j, &3 * v)"),
										b.TermAs[Real]("v * A"),
										childCost,
										subtotal)))
							total := b.Have(
								"The two children contribute six times the sum for height h",
								"v * A + «cost»(h) * (&3 * v) * A + «cost»(h) * (&3 * v) * A = «cost»(suc(h)) * v * A",
								ByArith(real_pow.PowExpSucClause.At(b.TermAs[Real]("&6"), b.TermAs[Nat]("h"))))
							b.Show(
								"The right subtree completes the bound at the parent",
								By(
									filter,
									total,
									node,
									children,
									left,
									recursion.At(d, j, v),
									shorter.At(next, b.TermAs[Nat]("2 * j + 1"), depth),
									At(
										addBound,
										U,
										b.TermAs[Fun[D, Real]]("T(d, j, v)"),
										partial,
										b.TermAs[Fun[D, Real]]("T(suc(d), 2 * j + 1, &3 * v)"),
										subtotal,
										childCost,
										b.TermAs[Real]("«cost»(suc(h)) * v * A"))))
						})
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				n *Expr[Nat],
				T, F *Expr[Fun3[Nat, Nat, Real, Fun[D, Real]]],
				A, u *Expr[Real],
				R, G *Arrow[D, Real],
				filter, leaves, recursion, local, depth, gate, fresh, root Fact,
			) {
				a.Cases(a.TermAs[Bool]("n = 0"))
				a.When(
					"Both inputs of the root are fresh",
					func(b *Argument, zero Fact) {
						single := b.Have(
							"Only the root gate contributes",
							"(&1 + &3 * «cost»(n)) * u * A = u * A",
							ByArith(zero, real_pow.PowExpZeroClause.At(b.TermAs[Real]("&6"))))
						b.Show(
							"The fresh gate estimate applies directly",
							By(zero, single, fresh, gate))
					})
				a.Otherwise(
					"The far child has a subtree of height n",
					func(b *Argument, positive Fact) {
						start := b.Have(
							"Begin at the unique far node at level zero",
							"0 + n = n ∧ 0 < 2 ^ 0 ∧ &0 ≤ &3 * u",
							ByArith(depth))
						zero := b.TermAs[Nat]("0")
						far := b.Have(
							"The far child is queried at triple depth",
							"ultra_below(U, T(0, 0, &3 * u), λi:D. «cost»(n) * (&3 * u) * A)",
							By(
								filter,
								local,
								recursion,
								leaves,
								start,
								At(subtree, U, n, T, F, A, n, zero, zero, b.TermAs[Real]("&3 * u"))))
						total := b.Have(
							"At positive height add the root charge to the far child's bound",
							"0 < n ∧ u * A + «cost»(n) * (&3 * u) * A = (&1 + &3 * «cost»(n)) * u * A",
							ByArith(positive))
						b.Show(
							"The near child is a leaf and contributes nothing",
							By(
								filter,
								root,
								total,
								gate,
								far,
								At(
									addBound,
									U,
									R,
									G,
									b.TermAs[Fun[D, Real]]("T(0, 0, &3 * u)"),
									b.TermAs[Real]("u * A"),
									b.TermAs[Real]("«cost»(n) * (&3 * u) * A"),
									b.TermAs[Real]("(&1 + &3 * «cost»(n)) * u * A"))))
					})
			})
		}),
})}
