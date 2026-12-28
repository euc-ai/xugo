package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitRange identifies the values of a digit read from a window.
// Every letter at the chosen coordinate extends to a full assignment.
var WindowDigitRange = windowDigitRangeThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitRange",
	Key:  "prop_bef57256e1ab07d4",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T:window_test. ∀l:num. ∀f:(num → num).",
		Hypotheses: []string{"∀j:num. j < T.arity ⇒ T.alphabet(j) ≠ ∅", "l < T.arity"},
		Conclusion: "image(λx:(num → num). f(x(l)), cone_assignments(window_test_body(K, T))) = " +
			"image(f, T.alphabet(l))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{i:num | i < T.arity}"},
			{Name: "assign", Text: "indexed_functions(«indices», λi:num. 0, T.alphabet)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T *Expr[WindowTest],
		l *Expr[Nat],
		f *Arrow[Nat, Nat],
		nonempty, active Fact,
	) {
		indices := a.TermAs[Set[Nat]]("«indices»")
		zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabets := a.TermAs[Fun2[Nat, Nat, Bool]]("T.alphabet")
		covers := a.Have(
			"Each letter at l occurs in a full assignment",
			"∀c:num. c ∈ T.alphabet(l) ⇒ ∃y:(num → num). y ∈ «assign» ∧ y(l) = c",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				letter := b.Assume()
				possible := b.Have(
					"Prescribe c at l and allow any letter elsewhere",
					"∀i:num. i ∈ «indices» ⇒ ∃u:num. u ∈ T.alphabet(i) ∧ (i = l ⇒ u = c)",
					BySets(nonempty, letter))
				_, selected := b.ObtainAs[Fun[Nat, Nat]](
					"Choose a letter at every active coordinate",
					"∃y:(num → num). y ∈ «assign» ∧ (∀i:num. i ∈ «indices» ⇒ (i = l ⇒ y(i) = c))",
					By(
						possible,
						indexed_functions.IndexedChoice.At(
							indices, zero, alphabets, b.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. i = l ⇒ u = c"))))
				b.Show(
					"The assignment takes the prescribed letter at l",
					BySets(active, selected))
			}))
		a.Show(
			"Applying f to the letters read at l gives exactly the image of the alphabet",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
			BySets(covers, active, indexed_functions.IndexedFunctionsDef.At(indices, zero, alphabets)))
	}),
})}
