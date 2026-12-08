// tuple_entries.go — the first entries of a chain read off its operations:
// the one-tuple reads its entry at 0, the prefix of length 0 is the empty
// chain, and cutting a tuple short twice is cutting it once, at the shorter
// length. The entry law reads one position, where TupleSingleDef reads them
// all: as a rewrite it leaves every other spelling of the one-tuple alone.

package carrier

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// SingleEntry — the one-tuple of x reads x at 0.
var SingleEntry = singleEntryThm{family.Add(registry.ProofEntry{
	Name: "SingleEntry",
	Key:  "prop_d349662d77c4a76b",
	Build: family.Theorem(
		"∀x:A. tuple_single(x, 0) = x",
		func(a *Argument, x *Expr[A]) {
			a.Show(
				"position 0 is the one-tuple's entry",
				Simp(Fwd(TupleSingleDef)),
				Basic())
		}),
})}

// TakeZero — the prefix of length 0 of a tuple is the empty chain, junk
// everywhere.
var TakeZero = takeZeroThm{family.Add(registry.ProofEntry{
	Name: "TakeZero",
	Key:  "prop_ddd50aa0976713d5",
	Build: family.Theorem(
		"∀t:(num → A). tuple_take(0, t) = (λj:num. junk)",
		func(a *Argument, t *Arrow[Nat, A]) {
			a.Show(
				"no position lies below 0",
				Funext(),
				Simp(Fwd(TupleTakeDef)),
				ByArith())
		}),
})}

// TakeTake — the prefix of length i of the prefix of length j ≥ i of a tuple
// is its prefix of length i.
var TakeTake = takeTakeThm{family.Add(registry.ProofEntry{
	Name: "TakeTake",
	Key:  "prop_6c3bb30499d0aee6",
	Build: family.Theorem(Statement{
		Binders:    "∀i j:num. ∀t:(num → A).",
		Hypotheses: []string{"i ≤ j"},
		Conclusion: "tuple_take(i, tuple_take(j, t)) = tuple_take(i, t)",
	}, func(a *Argument, i, j *Expr[Nat], t *Arrow[Nat, A], order Fact) {
		a.Show(
			"a position below i lies below j, where the inner prefix reads t",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleTakeDef)),
			CondRewrite(),
			ByArith(order))
	}),
})}
