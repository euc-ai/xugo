package finite_probability

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteHoeffding = finiteHoeffdingThm{family.Add(registry.ProofEntry{
	Name: "FiniteHoeffding",
	Key:  "prop_6279700a1ec21f70",
	Reading: "For finitely many tests with nonpositive mean losses bounded " +
		"in absolute value by Mᵢ, a single selection keeps every total loss " +
		"below log(number of tests)/λ + λΣMᵢ² whenever λ > 0 and λMᵢ ≤ 1.",
	Deps: []registry.EntryLike{
		real_convex.ExpConvex,
	},
	Build: family.Card(Statement{
		Binders: "∀I:set(I). " +
			"∀X:(I → set(A)). " +
			"∀p:(I → A → real). " +
			"∀T:set(B). " +
			"∀M:(I → real). " +
			"∀L:(B → I → A → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"finite(I)",
			"∀i:I. i ∈ I ⇒ finite(X(i)) ∧ (∀x:A. x ∈ X(i) ⇒ &0 ≤ p(i, x)) ∧ Σ_{x∈X(i)} p(i, x) = &1",
			"finite(T)",
			"T ≠ ∅",
			"&0 < r",
			"∀i:I. ∀b:B. " +
				"    i ∈ I ∧ b ∈ T ⇒ " +
				"    r * M(i) ≤ &1 ∧ (∀x:A. x ∈ X(i) ⇒ |L(b, i, x)| ≤ M(i)) ∧ Σ_{x∈X(i)} p(i, x) * L(b, i, x) ≤ &0",
		},
		Conclusion: "∃a:(I → A). " +
			"    (∀i:I. i ∈ I ⇒ a(i) ∈ X(i)) ∧ " +
			"    (∀b:B. b ∈ T ⇒ Σ_{i∈I} L(b, i, a(i)) ≤ log(&card(T)) / r + r * Σ_{i∈I} M(i) ^ 2)",
	},
		"Apply the exponential moment bound and the union bound to the nonempty test set. Equivalently, "+
			"choose each coordinate below its conditional mean potential, using exp(x) ≤ 1+x+x² for ∣x∣ ≤ 1."),
})}
