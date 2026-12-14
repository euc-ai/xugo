package prime_tauberian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/complex/tauberian"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/registry"
)

var WeightedSeries = weightedSeriesThm{family.Add(registry.ProofEntry{
	Name: "WeightedSeries",
	Key:  "prop_7a7a70c746804132",
	Reading: "For 0 ≤ a(p) ≤ B, if the prime series with coefficients a(p) log " +
		"p extends across Re s ≥ 1 after subtraction of r/(s−1), then S(n) ≤ 5Bn " +
		"and the series with coefficients S(n)/n − r extends there holomorphically.",
	Deps: []registry.EntryLike{
		prime_distribution.PsiLinearBound,
		dirichlet_series.DirichletPartialSummation,
		riemann_zeta.ZetaContinuation,
		dirichlet_series.DirichletSeriesLocalMajorant,
	},
	Build: family.Card(Statement{
		Binders: "∀a:(num → real). ∀B r:real.",
		Hypotheses: []string{
			"&0 ≤ B",
			"∀p:num. nat_prime(p) ⇒ &0 ≤ a(p) ∧ a(p) ≤ B",
			"tauberian_extension(λp:num. COND(nat_prime(p), a(p) * log(&p), &0), r)",
		},
		Conclusion: "(∀n:num. tauberian_sum(a, &n) ≤ &5 * B * &n) ∧ " +
			"tauberian_extension(tauberian_center(a, r), &0)",
	},
		"H30 · §12 · Arith/Prime/Tauberian. Exchange the sums and isolate the prime series divided by "+
			"s. The discrepancy between each tail sum and its integral converges locally uniformly on Re "+
			"s > 0. Subtract rζ(s) to cancel the pole and use the Chebyshev bound for the coefficients."),
})}

var CenteredBlocks = centeredBlocksThm{family.Add(registry.ProofEntry{
	Name: "CenteredBlocks",
	Key:  "prop_8649caaa75e606cd",
	Reading: "Under the weighted prime-series hypotheses, the " +
		"sum of (S(n)/n − r)/n converges and S(n)/n tends to r.",
	Deps: []registry.EntryLike{
		WeightedSeries,
		tauberian.NewmanTauberian,
	},
	Build: family.Card(Statement{
		Binders: "∀a:(num → real). ∀B r:real.",
		Hypotheses: []string{
			"&0 ≤ B",
			"∀p:num. nat_prime(p) ⇒ &0 ≤ a(p) ∧ a(p) ≤ B",
			"tauberian_extension(λp:num. COND(nat_prime(p), a(p) * log(&p), &0), r)",
		},
		Conclusion: "(∃l:real. real_sums(λn:num. tauberian_center(a, r, suc(n)) / &suc(n), l)) ∧ " +
			"(λn:num. tauberian_sum(a, &n) / &n) ⟶ r",
	},
		"H31 · §12 · Arith/Prime/Tauberian. Apply Newman’s theorem to the bounded centered "+
			"coefficients. Monotonicity bounds the centered sums on [n,λn] and [n/λ,n]. Let n grow "+
			"before letting λ decrease to one. For r = 0 the first block and nonnegativity suffice."),
})}

var PrimeTauberian = primeTauberianThm{family.Add(registry.ProofEntry{
	Name: "PrimeTauberian",
	Key:  "prop_43bee54d642bf46",
	Reading: "For bounded nonnegative prime weights with the specified analytic continuation, " +
		"the logarithmically weighted sum satisfies S(x) = rx + o(x) for real cutoffs.",
	Deps: []registry.EntryLike{
		WeightedSeries,
		CenteredBlocks,
		prime_distribution.PsiLinearBound,
		tauberian.NewmanTauberian,
	},
	Build: family.Card(Statement{
		Binders: "∀a:(num → real). ∀B r ε:real.",
		Hypotheses: []string{
			"&0 ≤ B",
			"∀p:num. nat_prime(p) ⇒ &0 ≤ a(p) ∧ a(p) ≤ B",
			"tauberian_extension(λp:num. COND(nat_prime(p), a(p) * log(&p), &0), r)",
			"&0 < ε",
		},
		Conclusion: "∃M:real. ∀x:real. M < x ⇒ |tauberian_sum(a, x) - r * x| < ε * x",
	},
		"H19 · §12 · Arith/Prime/Tauberian. Check the p^(1−s) normalization of the "+
			"Frobenius series. Apply the centered series argument and the two monotone "+
			"block estimates at integer cutoffs, then replace x by its integer part."),
})}
