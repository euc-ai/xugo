// Recursion along the least element of a finite set of numbers.

package cardinality

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// LeastRecursion — a function on sets of numbers may be defined by recursion along the
// least element: given its value c at the empty set and a step h, some F takes c at ∅
// and, on a finite set I with least element j, the step h at I, j and F(I ∖ {j}).
// Peeling the least element off lowers the number of elements by one, so F is built by
// primitive recursion on that number: G(k) is F on the sets of k elements, and F(I)
// reads G at card(I).
var LeastRecursion = leastRecursionThm{family.Add(registry.ProofEntry{
	Name: "LeastRecursion",
	Key:  "prop_29942a09a1a40f8b",
	Build: family.Theorem(Statement{
		Binders: "∀c:B. ∀h:(set(num) → num → B → B).",
		Conclusion: "∃F:(set(num) → B). " +
			"    F(∅) = c ∧ " +
			"    (∀I:set(num). ∀j:num. " +
			"        finite(I) ∧ j ∈ I ∧ (∀i:num. i ∈ I ⇒ j ≤ i) ⇒ F(I) = h(I, j, F(I ∖ {j})))",
	}, func(a *Argument, c *Expr[B], h *Expr[Fun3[Set[Nat], Nat, B, B]]) {
		_, leastDef := a.LetAs[Fun[Set[Nat], Nat]](
			"least", "λI:set(num). εj:num. j ∈ I ∧ (∀i:num. i ∈ I ⇒ j ≤ i)")
		picks := a.Have(
			"least(I) is the least element of I wherever I has one",
			"∀I:set(num). ∀j:num. j ∈ I ∧ (∀i:num. i ∈ I ⇒ j ≤ i) ⇒ least(I) = j",
			Simp(Fwd(leastDef)),
			By(nat_order.LeastChoice))
		_, stages := a.Obtain(
			"primitive recursion on the number of elements: c at no "+
				"elements, and the step at the least element of k + 1 of them",
			"∃G:(num → set(num) → B). ∀k:num. ∀I:set(num). "+
				"    G(0, I) = c ∧ G(suc(k), I) = h(I, least(I), G(k, I ∖ {least(I)}))",
			By(At(nat_arith.PrimRecursion,
				a.Term("λH:(set(num) → B). λk:num. λI:set(num). h(I, least(I), H(I ∖ {least(I)}))"),
				a.Term("λI:set(num). c"))),
			Named("G"))
		empty := a.Have(
			"the empty set has no elements, so G gives c there",
			"G(card⟨A:num⟩(∅), ∅) = c",
			By(stages.At(a.TermAs[Nat]("0"), a.TermAs[Set[Nat]]("∅")), CardClauses))
		peel := a.Have(
			"on a finite set the stage at its number of elements peels off the least element",
			Statement{
				Binders:    "∀I:set(num). ∀j:num.",
				Hypotheses: []string{"finite(I) ∧ j ∈ I ∧ (∀i:num. i ∈ I ⇒ j ≤ i)"},
				Conclusion: "G(card(I), I) = h(I, j, G(card(I ∖ {j}), I ∖ {j}))",
			},
			Derive(func(d *Argument) {
				I := d.FixAs[Set[Nat]]("I")
				j := d.FixAs[Nat]("j")
				parts := d.Conjuncts(
					d.Assume(),
					"I is finite",
					"j lies in I",
					"no element of I lies below j")
				counted := d.Have(
					"I has one element more than I ∖ {j}, and j is the least one",
					"card(I) = suc(card(I ∖ {j})) ∧ least(I) = j",
					ByArith(
						d.Have(
							"removing j is deleting it",
							"I ∖ {j} = delete(I, j)",
							BySets()),
						At(CountsOneMore, I, j),
						picks.At(I, j),
						parts[0],
						parts[1],
						parts[2]))
				d.Show(
					"the stage at card(I) is the step at the least element",
					By(Normalized, counted, stages.At(d.TermAs[Nat]("card(I ∖ {j})"), I)))
			}))
		a.Take(a.Term("λI:set(num). G(card(I), I)"))
		a.Show(
			"reading the stage at the number of elements solves the recursion",
			By(empty, peel))
	}),
})}
