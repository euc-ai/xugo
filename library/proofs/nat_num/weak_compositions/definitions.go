// definitions.go — the chapter's definitional layer: the weak compositions of a
// number into a given number of parts, and the mean of a function at the first
// part of a uniformly chosen one.

package weak_compositions

import (
	"github.com/euc-ai/xugo/library/registry"
)

// WeakCompositionsDef — the weak compositions of D into n parts: the
// exponent vectors on the first n indices with the sum D.
var WeakCompositionsDef = weakCompositionsDefThm{family.Define(registry.DefEntry{
	Name:  "WeakCompositionsDef",
	Key:   "prop_5709e32a374bd313",
	Const: "weak_compositions",
	Type:  "num → num → set(num → num)",
	Equations: []string{
		"∀n D:num. " +
			"    weak_compositions(n, D) = " +
			"    {k:num → num | (∀l:num. n ≤ l ⇒ k(l) = 0) ∧ nat_sum({l:num | l < n}, k) = D}",
	},
	Reading: "They are the monomials of total degree D in n variables. " +
		"For n ≥ 1 there are binomial(D + n − 1, n − 1) of them, and with no " +
		"part there is one composition of zero and none of a positive number.",
})}

// CompositionMeanDef — the mean of the function h at the first part of a
// weak composition of D into n parts, every composition equally likely.
var CompositionMeanDef = compositionMeanDefThm{family.Define(registry.DefEntry{
	Name:  "CompositionMeanDef",
	Key:   "prop_35a80d41f91b6397",
	Const: "composition_mean",
	Type:  "num → num → (num → real) → real",
	Equations: []string{
		"∀n D:num. ∀h:(num → real). " +
			"    composition_mean(n, D, h) = " +
			"    real_sum(weak_compositions(n, D), λk:(num → num). h(k(0))) / &card(weak_compositions(n, D))",
	},
	Deps: []registry.EntryLike{WeakCompositionsDef},
	Reading: "The parts are exchangeable, so the mean over the " +
		"compositions of the sum of h over all the n parts is n times this number.",
})}
