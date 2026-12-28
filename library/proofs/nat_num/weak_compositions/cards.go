package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var CompositionFirstPartTail = compositionFirstPartTailThm{family.Add(registry.ProofEntry{
	Name: "CompositionFirstPartTail",
	Key:  "prop_bd6d266bd541040c",
	Reading: "The weak compositions of m into n ≥ 1 parts number binomial(m + n − 1, n − 1), " +
		"and those whose first part is at least h ≤ m number binomial(m − h + n − 1, n − 1). So " +
		"the first part of a composition chosen uniformly is at least h with probability at most " +
		"(m / (m + n − 1))^h: a geometric tail, uniform in the number of parts and the total.",
	Build: family.Card(Statement{
		Binders: "∀n m h:num.",
		Hypotheses: []string{
			"0 < n",
			"h ≤ m",
		},
		Conclusion: "card(weak_compositions(n, m)) = binomial(m + n - 1, n - 1) ∧ " +
			"card({k:num → num | k ∈ weak_compositions(n, m) ∧ h ≤ k(0)}) = binomial(m - h + n - 1, n - 1) ∧ " +
			"binomial(m - h + n - 1, n - 1) * (m + n - 1) ^ h ≤ binomial(m + n - 1, n - 1) * m ^ h",
	},
		"A weak composition of m into n parts is a row of m stars and n − 1 bars. Subtracting h from "+
			"the first part is a bijection from the compositions of m with first part at least h onto "+
			"the compositions of m − h. The quotient of the two binomial coefficients is the product, "+
			"over j < h, of (m − j) / (m + n − 1 − j), and each factor is at most m / (m + n − 1)."),
})}
