package balanced_monoid

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var BalancedMonoid = balancedMonoidThm{family.Add(registry.ProofEntry{
	Name: "BalancedMonoid",
	Key:  "prop_31bb0dd302371524",
	Reading: "The nonnegative integer vectors of nonnegative total weight " +
		"for a finite rational weight list form a finitely generated monoid.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀w:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ rational(w(i))",
		},
		Conclusion: "∃G:set(num → num). " +
			"    finite(G) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. n ≤ i ⇒ x(i) = 0) ⇒ " +
			"        (&0 ≤ Σ_{i<n} w(i) * &x(i) ⇔ " +
			"            ∃k:((num → num) → num). ∀i:num. i < n ⇒ x(i) = Σ_{g∈G} k(g) * g(i)))",
	},
		"P22 · §4 · Schanuel/TensorHeight/FiniteGeneration. Clear denominators. Allocate positive weight "+
			"to negative demands to generate the real cone by nonnegative coordinate rays and balanced rays "+
			"with one positive and one negative coordinate. Choose integral generators and subtract the "+
			"integer parts of their coefficients. The remaining lattice points occupy a finite box."),
})}
