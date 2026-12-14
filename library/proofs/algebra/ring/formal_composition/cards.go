package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteVariableSeries = finiteVariableSeriesThm{family.Add(registry.ProofEntry{
	Name: "FiniteVariableSeries",
	Key:  "prop_2bb70bbd3e4a167b",
	Reading: "Formal series in finitely many variables over a commutative ring admit coefficient " +
		"convolution, variable extension, truncation and substitution by series with zero constant term.",
	Deps: []registry.EntryLike{
		polynomial_algebra.PolynomialAlgebraMulDef,
		polynomial_algebra.PolynomialAlgebraMulAssoc,
		polynomial_algebra.PolynomialAlgebraMulComm,
		polynomial_algebra.PolynomialAlgebraMulDistrib,
		polynomial_algebra.PolynomialAlgebraRingRestrictVariables,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀I J:set(num). ∀x:(num → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"finite(J)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ formal_series_ring(R, J).carrier ∧ x(i, λk:num. 0) = R.zero",
		},
		Conclusion: "comm_ring_on(formal_series_ring(R, I)) ∧ " +
			"(I ⊆ J ⇒ " +
			"    ring_homomorphism(formal_series_ring(R, I), " +
			"        formal_series_ring(R, J), " +
			"        λp:((num → num) → A). p)) ∧ " +
			"ring_homomorphism(formal_series_ring(R, I), " +
			"    formal_series_ring(R, J), " +
			"    λp:((num → num) → A). formal_compose(R, I, J, p, x)) ∧ " +
			"(∀i:num. i ∈ I ⇒ formal_compose(R, I, J, polynomial_algebra_var(R, i), x) = x(i)) ∧ " +
			"(∀d:num. ∀p:((num → num) → A). " +
			"    p ∈ formal_series_ring(R, I).carrier ⇒ " +
			"    formal_truncation(R, I, d, p) ∈ polynomial_algebra(R, I) ∧ " +
			"    formal_truncation(R, J, d, formal_compose(R, I, J, p, x)) = " +
			"    formal_truncation(R, J, d, formal_compose(R, I, J, formal_truncation(R, I, d, p), x)))",
	},
		"R32 · Lemma 7.2 · Pressure/Sector/Comparison. Index coefficients by natural "+
			"multi-indices and set terms outside the variable set to zero. Only finitely many splits "+
			"contribute at each index. Use convolution associativity and distributivity and retain "+
			"the single contributing split for the unit. Evaluate substitutions in polynomial "+
			"truncations by total degree, verify compatibility and read back individual coefficients."),
})}

var FormalExpLog = formalExpLogThm{family.Add(registry.ProofEntry{
	Name: "FormalExpLog",
	Key:  "prop_23426f8840c298f0",
	Reading: "Over rational formal series the exponential obeys the addition " +
		"formula, and exp(X)−1 and log(1+X) are inverse under composition in both orders.",
	Deps: []registry.EntryLike{
		FiniteVariableSeries,
		formal_series.FormalExpCoefficients,
	},
	Build: family.Card(
		"∀n:num. ∀x y:real. "+
			"    formal_lagrange_term(series_exp_tail, series_log_tail, n) = COND(n = 1, &1, &0) ∧ "+
			"    formal_lagrange_term(series_log_tail, series_exp_tail, n) = COND(n = 1, &1, &0) ∧ "+
			"    (x + y) ^ n / &factorial(n) = "+
			"    real_sum({j:num | j ≤ n}, "+
			"        λj:num. x ^ j * y ^ (n - j) / (&factorial(j) * &factorial(n - j))) ∧ "+
			"    formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
			"        {0}, "+
			"        {0}, "+
			"        rational_series_lift(series_exp_tail), "+
			"        λj:num. rational_series_lift(series_log_tail)) = "+
			"    polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0) ∧ "+
			"    formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
			"        {0}, "+
			"        {0}, "+
			"        rational_series_lift(series_log_tail), "+
			"        λj:num. rational_series_lift(series_exp_tail)) = "+
			"    polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0)",
		"H49 · §3 · Arith/CFT/LocalIndex. Compose zero-constant series degree by "+
			"degree. Identify factorial and alternating coefficients, then apply the "+
			"binomial formula, the formal chain rule and comparison of constants."),
})}
