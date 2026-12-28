package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafLabels describes the label set of a coordinate reading. Fix
// the prescribed letter at j and choose a letter at every other variable.
// Thus the set is unchanged when further variables are adjoined.
var WindowLeafLabels = windowLeafLabelsThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafLabels",
	Key:  "prop_93573761ee56a1cb",
	Build: family.Theorem(Statement{
		Binders:    "∀T:window_test. ∀j:num.",
		Hypotheses: []string{"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅", "j < T.arity"},
		Conclusion: "{number_label(y(j)) | y | y ∈ «assign»} = image(number_label, T.alphabet(j))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{i:num | i < T.arity}"},
			{Name: "assign", Text: "indexed_functions(«indices», λi:num. 0, T.alphabet)"},
		},
	}, func(a *Argument, T *Expr[WindowTest], j *Expr[Nat], nonempty, active Fact) {
		indices := a.TermAs[Set[Nat]]("«indices»")
		zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabets := a.TermAs[Fun2[Nat, Nat, Bool]]("T.alphabet")
		valid := a.Have(
			"Each assignment reads a letter in its alphabet",
			"∀y:(num → num). y ∈ «assign» ⇒ y(j) ∈ T.alphabet(j)",
			BySets(active, indexed_functions.IndexedFunctionsDef.At(indices, zero, alphabets)))
		covers := a.Have(
			"Every letter occurs at this variable",
			"∀c:num. c ∈ T.alphabet(j) ⇒ ∃y:(num → num). y ∈ «assign» ∧ y(j) = c",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				letter := b.Assume()
				possible := b.Have(
					"Prescribe c only at j",
					"∀i:num. i ∈ «indices» ⇒ ∃u:num. u ∈ T.alphabet(i) ∧ (i = j ⇒ u = c)",
					BySets(nonempty, letter))
				_, selected := b.ObtainAs[Fun[Nat, Nat]](
					"Choose all letters at once",
					"∃y:(num → num). y ∈ «assign» ∧ (∀i:num. i ∈ «indices» ⇒ (i = j ⇒ y(i) = c))",
					By(
						possible,
						indexed_functions.IndexedChoice.At(
							indices, zero, alphabets, b.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. i = j ⇒ u = c"))))
				b.Show(
					"Read the chosen assignment at j",
					BySets(active, selected))
			}))
		a.Show(
			"Take the number label of each letter",
			BySets(valid, covers))
	}),
})}
