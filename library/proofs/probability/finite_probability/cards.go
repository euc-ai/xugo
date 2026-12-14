package finite_probability

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteProductL2 = finiteProductL2Thm{family.Add(registry.ProofEntry{
	Name: "FiniteProductL2",
	Key:  "prop_fbc0e1889a342dd6",
	Reading: "Finite product probabilities have total mass one and factor " +
		"expectations for distinct coordinates. Complex tables satisfy the " +
		"weighted L² triangle inequality and a second-moment tail bound.",
	Deps: []registry.EntryLike{
		finite_sum.ModuleSumSwap,
		euclidean.CauchySchwarz,
	},
	Build: family.Card(Statement{
		Binders: "∀I:set(I). " +
			"∀X:(I → set(A)). " +
			"∀p:(I → A → real). " +
			"∀a:(I → A). " +
			"∀Y:set(I → A). " +
			"∀w:((I → A) → real). " +
			"∀f g:((I → A) → complex). " +
			"∀r:real.",
		Hypotheses: []string{
			"finite(I)",
			"∀i:I. i ∈ I ⇒ finite(X(i)) ∧ (∀x:A. x ∈ X(i) ⇒ &0 ≤ p(i, x)) ∧ Σ_{x∈X(i)} p(i, x) = &1",
			"Y = indexed_functions(I, a, X)",
			"w = λy:(I → A). real_product(I, λi:I. p(i, y(i)))",
			"&0 < r",
		},
		Conclusion: "Σ_{y∈Y} w(y) = &1 ∧ " +
			"(∀i j:I. ∀u v:(A → real). " +
			"    i ∈ I ∧ j ∈ I ∧ i ≠ j ⇒ " +
			"    Σ_{y∈Y} w(y) * u(y(i)) * v(y(j)) = " +
			"    (Σ_{x∈X(i)} p(i, x) * u(x)) * Σ_{x∈X(j)} p(j, x) * v(x)) ∧ " +
			"real_sqrt(Σ_{y∈Y} w(y) * |f(y) + g(y)| ^ 2) ≤ " +
			"real_sqrt(Σ_{y∈Y} w(y) * |f(y)| ^ 2) + real_sqrt(Σ_{y∈Y} w(y) * |g(y)| ^ 2) ∧ " +
			"r ^ 2 * (Σ_{y∈{x:I → A | x ∈ Y ∧ r ≤ |f(x)|}} w(y)) ≤ Σ_{y∈Y} w(y) * |f(y)| ^ 2",
	},
		"P32 · §4 · Schanuel/TensorHeight/Weights. Exchange the finite sums one "+
			"coordinate at a time. Expand each squared modulus and bound the conjugate "+
			"cross terms using absolute values and real Cauchy–Schwarz. Bound each "+
			"exceptional indicator by the squared modulus divided by the squared threshold."),
})}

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
		"P09 · §3 · Primes/Round/Choice. Apply the exponential moment bound and the "+
			"union bound to the nonempty test set. Equivalently, choose each coordinate "+
			"below its conditional mean potential, using exp(x) ≤ 1+x+x² for ∣x∣ ≤ 1."),
})}
