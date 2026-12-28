package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PositionListing — the positions (i, j) with i below a and j below m(i) are
// listed by the numbers below their count, with an inverse giving each
// position's place: the rows and each row's columns are finite, so the
// positions are, and FiniteListing lists them.
var PositionListing = positionListingThm{family.Add(registry.ProofEntry{
	Name: "PositionListing",
	Key:  "prop_6bf7d2e7d4077db3",
	Build: family.Theorem(Statement{
		Binders: "∀a:num. ∀m:(num → num).",
		Conclusion: "∃d:(num → prod(num, num)). ∃w:(prod(num, num) → num). " +
			"    (∀j:num. j < card(«positions») ⇒ d(j) ∈ «positions» ∧ w(d(j)) = j) ∧ " +
			"    (∀p:prod(num, num). p ∈ «positions» ⇒ w(p) < card(«positions») ∧ d(w(p)) = p)",
		Abbrev: Abbrev{
			{Name: "positions", Text: "{p:prod(num, num) | fst(p) < a ∧ snd(p) < m(fst(p))}"},
			{Name: "rows", Text: "{l:num | l < a}"},
			{Name: "columns", Text: "λl:num. {j:num | j < m(l)}"},
			{Name: "pairs", Text: "{(l, j):prod(num, num) | l:num, j:num | l ∈ «rows» ∧ j ∈ «columns»(l)}"},
		},
	}, func(arg *Argument, a *Expr[Nat], m *Arrow[Nat, Nat]) {
		finitePairs := arg.Have(
			"There are finitely many rows and each has finitely many columns",
			"finite(«pairs»)",
			By(
				FiniteBelowStrict,
				finite_set.FiniteProductDependent.At(
					arg.TermAs[Fun2[Nat, Nat, Prod[Nat, Nat]]]("λl j:num. (l, j)"),
					arg.TermAs[Set[Nat]]("«rows»"),
					arg.TermAs[Fun2[Nat, Nat, Bool]]("«columns»"))))
		positions := arg.TermAs[Set[Prod[Nat, Nat]]]("«positions»")
		finitePositions := arg.Have(
			"Each position is the pair of its row and column",
			"finite(«positions»)",
			BySets(
				finitePairs,
				pairs.PairEta,
				finite_set.FiniteSubset.At(positions, arg.TermAs[Set[Prod[Nat, Nat]]]("«pairs»"))))
		arg.Show(
			"List the positions and recover the index of each one",
			By(finitePositions, FiniteListing.At(positions)))
	}),
})}
