// nonempty_images.go — the images of finite inhabited sets: the values of
// a function on one, or of a function of two arguments on pairs from two,
// are finitely many and at least one.

package finite_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteImageNonempty — an image of a finite inhabited set is finite and
// inhabited.
var FiniteImageNonempty = finiteImageNonemptyThm{family.Add(registry.ProofEntry{
	Name: "FiniteImageNonempty",
	Key:  "prop_d75dfe1656c25157",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀F:(A → B).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "finite(image(F, S)) ∧ image(F, S) ≠ ∅",
	}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, B], source Fact) {
		a.Show(
			"an image of a finite inhabited set is finite and inhabited",
			SplitConj(
				Case(
					"finiteness passes to the image",
					By(source, FiniteImage.At(F, S))),
				Case(
					"a point of S gives a value in the image",
					BySets(source))))
	}),
})}

// FinitePairImageNonempty — the values of a function of two arguments on
// the pairs from two finite inhabited sets are finitely many and at least
// one.
var FinitePairImageNonempty = finitePairImageNonemptyThm{family.Add(registry.ProofEntry{
	Name: "FinitePairImageNonempty",
	Key:  "prop_ee3dcb245acffb6c",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀F:(A → B → C).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"finite(T)",
			"T ≠ ∅",
		},
		Conclusion: "finite({F(i, j):C | i:A, j:B | i ∈ S ∧ j ∈ T}) ∧ " +
			"{F(i, j):C | i:A, j:B | i ∈ S ∧ j ∈ T} ≠ ∅",
	}, func(a *Argument, S *Expr[Set[A]], T *Expr[Set[B]], F *Arrow2[A, B, C], sources Fact) {
		a.Show(
			"the values of F on pairs from two finite inhabited sets are finite and inhabited",
			SplitConj(
				Case(
					"finitely many pairs give finitely many values",
					By(sources, FiniteProductDependent.At(F, S, a.TermAs[Fun2[A, B, Bool]]("λi:A. T")))),
				Case(
					"a point of S and a point of T give a value",
					BySets(sources))))
	}),
})}
