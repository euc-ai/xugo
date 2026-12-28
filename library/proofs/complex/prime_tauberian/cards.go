package prime_tauberian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/complex/tauberian"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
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
		"Exchange the sums and isolate the prime series divided by s. The discrepancy "+
			"between each tail sum and its integral converges locally uniformly on Re s > 0. "+
			"Subtract rζ(s) to cancel the pole and use the Chebyshev bound for the coefficients."),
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
		"Apply Newman’s theorem to the bounded centered coefficients. Monotonicity "+
			"bounds the centered sums on [n,λn] and [n/λ,n]. Let n grow before letting "+
			"λ decrease to one. For r = 0 the first block and nonnegativity suffice."),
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
		"Check the p^(1−s) normalization of the Frobenius series. Apply the centered series argument "+
			"and the two monotone block estimates at integer cutoffs, then replace x by its integer part."),
})}

var TauberianBandDensity = tauberianBandDensityThm{family.Add(registry.ProofEntry{
	Name: "TauberianBandDensity",
	Key:  "prop_f0d29a7518db74dd",
	Reading: "A prime weight w whose sum of w(p)·log p over the primes p ≤ x is r·x + o(x) " +
		"has the density r on bands. Nothing is asked of the sign or the size of w, or of r: " +
		"on a band the passage is a summation by parts over finitely many primes, and the " +
		"limit bounds its three error terms. The weight is read at the primes alone on both " +
		"sides. That the limit is taken along the real x is load-bearing, the error of the sum " +
		"being bounded at every real point of the band. On a band with no prime the sum is 0 " +
		"and the claim reads ∣r∣·log(B/A) ≤ δ·(2 + log(B/A)), which is why the 2 cannot be " +
		"dropped: the three error terms are δ, δ and δ·log(B/A), with nothing to spare.",
	Deps: []registry.EntryLike{
		real_function_limits.RealLimitAtPosInfinityDef,
		real_sum.SummationByParts,
		real_integral.NewtonLeibniz,
		real_integral.IntegralAdditive,
		real_integral.HasIntegralBound,
		real_integral.HasIntegralLessEq,
		real_exp_log.LogDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀w:(num → real). ∀r:real.",
		Hypotheses: []string{
			"(λx:real. tauberian_sum(w, x) / x) ⟶ r (at +∞)",
		},
		Conclusion: "prime_band_density(w, r)",
	},
		"Let Θ(y) be the sum of w(p)·log p over the primes p ≤ y and E(y) = Θ(y) − r·y. Given δ, take "+
			"M at least 1 and beyond the point past which Θ(y)/y is within δ of r, so that ∣E(y)∣ ≤ δ·y "+
			"for y ≥ M. On a band with M ≤ A < B, summation by parts over the finitely many primes of the "+
			"band writes the band sum as Θ(B)/B − Θ(A)/A plus the integral of Θ(y)/y² over [A, B], which "+
			"is taken piece by piece, as the finite sum of the integrals over the intervals between "+
			"consecutive primes: Θ is constant on each and the integrand is not continuous on [A, B]. "+
			"With Θ(y) = r·y + E(y) this is r·log(B/A) + E(B)/B − E(A)/A plus the sum over the pieces of "+
			"the integrals of E(y)/y², and the three error terms are at most δ, δ and δ·log(B/A) in "+
			"absolute value. The last comes from comparing ±E(y)/y² with δ/y on each piece, whose "+
			"integral is δ times the increase of the logarithm, and not from a constant bound."),
})}
