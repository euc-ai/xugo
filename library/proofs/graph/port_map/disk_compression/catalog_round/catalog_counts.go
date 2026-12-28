package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// TableStatesCount — a table that vanishes wherever one of its four ports carries a label from 2^h
// on has at most 2^(4h) states: a state is a labelling of the four ports, 0 elsewhere, at which the
// table does not vanish, so each of its four labels lies below 2^h, and the words of length 4 over
// 2^h letters number (2^h)^4 (WordCount).
var TableStatesCount = tableStatesCountThm{family.Add(registry.ProofEntry{
	Name: "TableStatesCount",
	Key:  "prop_f55c56eedd6ec5da",
	Build: family.Theorem(Statement{
		Binders: "∀f:((num → num) → int). ∀h:num.",
		Hypotheses: []string{
			"∀y:(num → num). ∀p:num. p < 4 ∧ 2 ^ h ≤ y(p) ⇒ f(y) = 0",
		},
		Conclusion: "finite(«states»(f)) ∧ card(«states»(f)) ≤ 2 ^ (4 * h)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "words", Text: "indexed_functions({i:num | i < 4}, λi:num. 0, λi:num. {j:num | j < 2 ^ h})"},
		},
	}, func(a *Argument, f *Arrow[Fun[Nat, Nat], Int], h *Expr[Nat], vanishing Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		letters := a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}")
		four := a.TermAs[Nat]("4")
		alphabet := a.TermAs[Nat]("2 ^ h")
		counted := a.Have(
			"the words of length 4 over the labels below 2^h number (2^h)^4",
			"finite(«words») ∧ card(«words») = (2 ^ h) ^ 4",
			By(
				indexed_functions.WordCount.At(ports, letters, a.TermAs[Nat]("0")),
				num_segment.FiniteBelowStrict.At(four),
				num_segment.CardBelowStrict.At(four),
				num_segment.FiniteBelowStrict.At(alphabet),
				num_segment.CardBelowStrict.At(alphabet)))
		below := a.Have(
			"where the table does not vanish, every port label is below 2^h",
			"∀y:(num → num). ∀i:num. f(y) ≠ 0 ∧ i < 4 ⇒ y(i) < 2 ^ h",
			ByArith(vanishing))
		among := a.Have(
			"so a state is such a word",
			"«states»(f) ⊆ «words»",
			BySets(
				below,
				indexed_functions.IndexedFunctionsDef.At(
					ports,
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {j:num | j < 2 ^ h}"))))
		a.Show(
			"and (2^h)^4 is 2^(4h)",
			ByArith(
				among,
				counted,
				cardinality.BoundedCountOfSubset.At(
					a.TermAs[Set[Fun[Nat, Nat]]]("«states»(f)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("«words»"),
					a.TermAs[Nat]("2 ^ (4 * h)")),
				nat_arith.PowPow.At(a.TermAs[Nat]("2"), h, four),
				nat_order.PowTwoMonotone.At(a.TermAs[Nat]("h * 4"), a.TermAs[Nat]("4 * h"))))
	}),
})}
