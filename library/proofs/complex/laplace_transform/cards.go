package laplace_transform

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

var LaplacePositivity = laplacePositivityThm{family.Add(registry.ProofEntry{
	Name: "LaplacePositivity",
	Key:  "prop_43b84b7a19858dff",
	Reading: "Let R be nonnegative on x ≥ 0, let g be holomorphic on an open set that contains " +
		"every real point above u, and let the Laplace integral of R converge and equal g at the real " +
		"points above some σ₀. Then the integral converges at every z with Re z > u, is holomorphic " +
		"there, and equals g at every real point above u. Nonnegativity carries the statement: the " +
		"continuation is asked along the real axis alone, and g may have singularities off it. That R " +
		"is measurable on the half-line is part of the integrability hypothesis, and for u ≥ σ₀ the " +
		"statement adds the complex points and the holomorphy alone. The open set need not be " +
		"connected, the identity theorem running along the ray of the real points above u, which is " +
		"connected; and for R ≡ 0 the statement says that g vanishes on that ray.",
	Deps: []registry.EntryLike{
		cauchy_integral.PowerSeriesExpansion,
		cauchy_integral.IdentityTheorem,
		nonneg_integral.MonotoneConvergence,
		holomorphic_integral.HolomorphicIntegral,
		complex_measure_integral.ComplexIntegrableDominated,
		real_sup_inf.HasInfExists,
	},
	Build: family.Card(Statement{
		Binders: "∀R:(real → real). ∀u σ₀:real. ∀U:set(complex). ∀g:(complex → complex).",
		Hypotheses: []string{
			"∀x:real. &0 ≤ x ⇒ &0 ≤ R(x)",
			"U ∈ complex_topology",
			"∀σ:real. u < σ ⇒ complex_of_real(σ) ∈ U",
			"holomorphic_on(U, g)",
			"∀σ:real. " +
				"    σ₀ < σ ⇒ " +
				"    laplace_integrable(R, complex_of_real(σ)) ∧ " +
				"    laplace_transform(R, complex_of_real(σ)) = g(complex_of_real(σ))",
		},
		Conclusion: "(∀z:complex. u < re(z) ⇒ laplace_integrable(R, z)) ∧ " +
			"holomorphic_on({z:complex | u < re(z)}, laplace_transform(R)) ∧ " +
			"(∀σ:real. u < σ ⇒ laplace_transform(R, complex_of_real(σ)) = g(complex_of_real(σ)))",
	},
		"Landau's theorem for the Laplace integral of a nonnegative function. Convergence at a real "+
			"point passes to every point of larger real part, and to the right of a real point of "+
			"convergence the integral is holomorphic, by domination and differentiation under the "+
			"integral, and equal to g at the real points there that lie above u, by the identity "+
			"theorem carried leftwards along the real axis. If the integral converges at every real "+
			"point, that is the conclusion. Otherwise the real points of convergence are bounded below "+
			"and have an infimum c, and the same holds to the right of c. If c were above u, g would be "+
			"holomorphic on a disc of some radius ρ about c. At s = c + ρ/4 the Taylor coefficients of "+
			"g are (−1)^j/j! times the moments of R(x)·exp(−s·x), which are nonnegative, so the Taylor "+
			"series of g at s − ρ/2 is the monotone limit of the integrals of R(x)·exp(−s·x) times the "+
			"partial sums of exp(ρ·x/2): the integral converges at c − ρ/4, against the choice of c."),
})}
