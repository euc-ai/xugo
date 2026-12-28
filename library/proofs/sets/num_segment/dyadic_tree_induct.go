// dyadic_tree_induct.go — induction over the dyadic positions (h, d, j),
// h + d = n and j < 2^d, of a binary tree of depth n, against a set A of
// indices up to 2^n: each leaf carries the indicator of its index in A, each
// node the sum of its children's orders, and the root the count of A without 0.

package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DyadicTreeInduct — propagate a property P(h, d, j, u) of a node's height
// h, depth d, position j and order u from the leaves of a binary tree of
// depth n to its root. A leaf at position j has order one when j + 1 ∈ A
// and zero otherwise, and the orders of the two children add at every
// inner node, so long as their sum stays within card(A). The root's order
// is the count of A without 0, and restoring the indicator of 0 recovers
// card(A).
var DyadicTreeInduct = dyadicTreeInductThm{family.Add(registry.ProofEntry{
	Name: "DyadicTreeInduct",
	Key:  "prop_2697451a3590aaaa",
	Build: family.Sections(Statement{
		Binders: "∀A:set(num). ∀n:num. ∀P:(num → num → num → num → bool).",
		Hypotheses: []string{
			"∀j:num. j < 2 ^ n ⇒ P(0, n, j, COND(j + 1 ∈ A, 1, 0))",
			"∀h d j u v:num. " +
				"    suc(h) + d = n ∧ " +
				"    j < 2 ^ d ∧ " +
				"    u + v ≤ card(A) ∧ " +
				"    P(h, suc(d), 2 * j, u) ∧ " +
				"    P(h, suc(d), 2 * j + 1, v) ⇒ " +
				"    P(suc(h), d, j, u + v)",
			"∀i:num. i ∈ A ⇒ i ≤ 2 ^ n",
		},
		Conclusion: "P(n, 0, 0, card(delete(A, 0))) ∧ card(A) = COND(0 ∈ A, 1, 0) + card(delete(A, 0))",
		Abbrev: Abbrev{
			{Name: "part", Text: "λa b:num. {i:num | i ∈ A ∧ a < i ∧ i ≤ b}"},
			{Name: "marks", Text: "λk t:num. card(«part»(t * 2 ^ k, (t + 1) * 2 ^ k))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			split := ctx.Lemma(Statement{
				Binders:    "∀A:set(num). ∀l m h:num.",
				Hypotheses: []string{"finite(A)", "l ≤ m", "m ≤ h"},
				Conclusion: "card(«part»(l, h)) = card(«part»(l, m)) + card(«part»(m, h))",
			}, func(a *Argument, A *Expr[Set[Nat]], l, m, h *Expr[Nat], finite, left, right Fact) {
				sides := a.Have(
					"each index lies on just one side of the cut",
					"∀i:num. (l < i ∧ i ≤ h ⇔ l < i ∧ i ≤ m ∨ (m < i ∧ i ≤ h)) ∧ ¬(i ≤ m ∧ m < i)",
					ByArith(left, right))
				partition := a.Have(
					"the same cut partitions the marked indices",
					"«part»(l, h) = «part»(l, m) ∪ «part»(m, h) ∧ «part»(l, m) ∩ «part»(m, h) = ∅",
					BySets(sides))
				finiteParts := a.Have(
					"both parts are subsets of the finite set of marks",
					"finite(«part»(l, m)) ∧ finite(«part»(m, h))",
					BySets(finite, finite_set.FiniteSubset))
				a.Show(
					"count the disjoint union",
					By(
						finiteParts,
						partition,
						cardinality.CardUnion.At(a.TermAs[Set[Nat]]("«part»(l, m)"), a.TermAs[Set[Nat]]("«part»(m, h)"))))
			})
			unit := ctx.Lemma("∀A:set(num). ∀j:num. card(«part»(j, j + 1)) = COND(j + 1 ∈ A, 1, 0)",
				func(a *Argument, A *Expr[Set[Nat]], j *Expr[Nat]) {
					point := a.Have(
						"a unit interval contains only its right endpoint",
						"∀i:num. j < i ∧ i ≤ j + 1 ⇔ i = j + 1",
						ByArith())
					marked := a.Have(
						"retain the endpoint exactly when marked",
						"(j + 1 ∈ A ⇒ «part»(j, j + 1) = {j + 1}) ∧ (j + 1 ∉ A ⇒ «part»(j, j + 1) = ∅)",
						BySets(point))
					a.Show(
						"count the singleton or the empty set",
						By(marked, cardinality.CardClauses, cardinality.CardSing.At(a.TermAs[Nat]("j + 1"))))
				})
			subtree := ctx.Lemma(Statement{
				Binders: "∀A:set(num). ∀n:num. ∀P:(num → num → num → num → bool).",
				Hypotheses: []string{
					"finite(A)",
					"∀q:num. q < 2 ^ n ⇒ P(0, n, q, COND(q + 1 ∈ A, 1, 0))",
					"∀k e q u v:num. " +
						"    suc(k) + e = n ∧ " +
						"    q < 2 ^ e ∧ " +
						"    u + v ≤ card(A) ∧ " +
						"    P(k, suc(e), 2 * q, u) ∧ " +
						"    P(k, suc(e), 2 * q + 1, v) ⇒ " +
						"    P(suc(k), e, q, u + v)",
				},
				Conclusion: "∀h d j:num. h + d = n ∧ j < 2 ^ d ⇒ P(h, d, j, «marks»(h, j))",
			}, func(
				a *Argument,
				A *Expr[Set[Nat]],
				n *Expr[Nat],
				P *Expr[Fun3[Nat, Nat, Nat, Fun[Nat, Bool]]],
				finite, leaf, gate Fact,
			) {
				a.Induct("h")
				a.Base(
					"each far leaf is the right endpoint of a unit interval",
					func(b *Argument) {
						b.FixAs[Nat]("d")
						j := b.FixAs[Nat]("j")
						node := b.Assume()
						b.Show(
							"at depth n read the mark on leaf j + 1",
							Simp(Fwd(nat_arith.NatPow)),
							ByArith(node, leaf.At(j), At(unit, A, j)))
					})
				a.Step(
					"the two halves below the node are precisely the two child intervals",
					func(b *Argument, children Fact) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						node := b.Assume()
						sum := b.Have(
							"split the marked interval at its midpoint",
							"«marks»(suc(h), j) = «marks»(h, 2 * j) + «marks»(h, 2 * j + 1)",
							Simp(Fwd(nat_arith.NatPow)),
							ByArith(
								finite,
								At(split, A,
									b.TermAs[Nat]("2 * j * 2 ^ h"),
									b.TermAs[Nat]("(2 * j + 1) * 2 ^ h"),
									b.TermAs[Nat]("(2 * j + 1 + 1) * 2 ^ h"))))
						bound := b.Have(
							"the subtree contains at most all the marks",
							"«marks»(suc(h), j) ≤ card(A)",
							BySets(finite, cardinality.CardSubset))
						below := b.TermAs[Nat]("suc(d)")
						b.Show(
							"the next level is twice as wide, so both child positions are available to the gate",
							ByArith(
								bound,
								sum,
								node,
								children.At(below, b.TermAs[Nat]("2 * j")),
								children.At(below, b.TermAs[Nat]("2 * j + 1")),
								gate.At(
									b.TermAs[Nat]("h"),
									d,
									j,
									b.TermAs[Nat]("«marks»(h, 2 * j)"),
									b.TermAs[Nat]("«marks»(h, 2 * j + 1)")),
								nat_arith.PowTwoSuc.At(d)))
					})
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				A *Expr[Set[Nat]],
				n *Expr[Nat],
				P *Expr[Fun3[Nat, Nat, Nat, Fun[Nat, Bool]]],
				leaf, gate, rangeBound Fact,
			) {
				zero := a.TermAs[Nat]("0")
				bounded := a.Have(
					"All marks lie among the leaf indices",
					"A ⊆ {i:num | i ≤ 2 ^ n}",
					BySets(rangeBound))
				finite := a.Have(
					"The leaf interval is finite",
					"finite(A)",
					By(
						bounded,
						FiniteBelow.At(a.TermAs[Nat]("2 ^ n")),
						finite_set.FiniteSubset.At(A, a.TermAs[Set[Nat]]("{i:num | i ≤ 2 ^ n}"))))
				far := a.Have(
					"the far root has height n and depth zero",
					"P(n, 0, 0, «marks»(n, 0))",
					ByArith(finite, gate, leaf, At(subtree, A, n, P, n, zero, zero), nat_arith.PowTwoNonzero.At(zero)))
				interval := a.Have(
					"its leaf indices run from one through the size of the far side",
					"∀i:num. 0 * 2 ^ n < i ∧ i ≤ (0 + 1) * 2 ^ n ⇔ i ≠ 0 ∧ i ≤ 2 ^ n",
					ByArith())
				remaining := a.Have(
					"only the near leaf is excluded",
					"«part»(0 * 2 ^ n, (0 + 1) * 2 ^ n) = delete(A, 0)",
					BySets(interval, rangeBound))
				marked := a.Have(
					"A mark at the near leaf makes the total positive",
					"0 ∈ A ⇒ 0 < card(A)",
					Derive(func(b *Argument) {
						contains := b.Assume()
						inhabited := b.Have(
							"The near leaf witnesses nonemptiness",
							"A ≠ ∅",
							BySets(contains))
						b.Show(
							"A nonempty finite set has positive size",
							ByArith(finite, inhabited, cardinality.CardEqZero.At(A)))
					}))
				a.Show(
					"restore the contribution of the near leaf",
					ByArith(finite, marked, remaining, far, cardinality.CardDelete.At(A, zero)))
			})
		}),
})}
