// indexed_choice.go — choosing an indexed function: a value of X(i) with
// property P at every index of J gives one point of the indexed product
// with P at every index.

package indexed_functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedChoice — when every index i of J has a value in X(i) with P(i, ·),
// some point of the indexed product has P at every index of J: choose the
// values, and set the choice to z off J.
var IndexedChoice = indexedChoiceThm{family.Add(registry.ProofEntry{
	Name: "IndexedChoice",
	Key:  "prop_8a7942b6ad8abc81",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(A). ∀z:(A → B). ∀X P:(A → B → bool).",
		Hypotheses: []string{"∀i:A. i ∈ J ⇒ ∃u:B. u ∈ X(i) ∧ P(i, u)"},
		Conclusion: "∃f:(A → B). f ∈ indexed_functions(J, z, X) ∧ (∀i:A. i ∈ J ⇒ P(i, f(i)))",
	}, func(a *Argument, J *Expr[Set[A]], z *Arrow[A, B], X, P *Arrow2[A, B, Bool], choices Fact) {
		v, chosen := a.ObtainAs[Fun[A, B]](
			"choose at each index of J a value of X(i) satisfying P",
			"∃v:(A → B). ∀i:A. i ∈ J ⇒ v(i) ∈ X(i) ∧ P(i, v(i))",
			BySets(choices))
		a.Take(a.TermAs[Fun[A, B]]("override_on(J, v, z)"))
		a.Show(
			"the choice, set to z off J, is an indexed function satisfying P on J",
			SplitConj(
				Case(
					"it lies in the indexed product",
					By(chosen, OverrideIndexedFunctions.At(J, v, z, X))),
				Case(
					"it keeps the chosen values on J",
					Derive(func(b *Argument) {
						i := b.FixAs[A]("i")
						inJ := b.Assume()
						keeps := b.Have(
							"on J the override is the choice",
							"override_on(J, v, z, i) = v(i)",
							By(inJ, functions.OverrideOnDef.At(J, v, z)))
						b.Show(
							"so P holds at the chosen value",
							By(Normalized, chosen.At(i), inJ, keeps))
					}))))
	}),
})}
