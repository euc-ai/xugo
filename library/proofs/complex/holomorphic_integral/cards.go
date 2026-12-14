package holomorphic_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var HolomorphicIntegral = holomorphicIntegralThm{family.Add(registry.ProofEntry{
	Name: "HolomorphicIntegral",
	Key:  "prop_519869b9e3ed079a",
	Reading: "A measurable family holomorphic off a common null set integrates to a " +
		"holomorphic function if both integrand and derivative have a common integrable " +
		"bound on each small closed disk. Differentiation passes through the integral.",
	Deps: []registry.EntryLike{
		cauchy_integral.SegmentIntegralBound,
		cauchy_integral.SegmentIntegralPrimitive,
		cauchy_integral.HolomorphicDerivative,
		complex_measure_integral.ComplexDominatedConvergenceAE,
		complex_measure_integral.ComplexIntegralLinear,
	},
	Build: family.Card(Statement{
		Binders: "∀X:set(A). " +
			"∀S:set(set(A)). " +
			"∀m:(set(A) → extended_nonneg_real). " +
			"∀U:set(complex). " +
			"∀F D:(complex → A → complex). " +
			"∀N:set(A).",
		Hypotheses: []string{
			"measure_on(X, S, m)",
			"U ∈ complex_topology",
			"N ∈ S",
			"m(N) = extended_of_real(&0)",
			"∀z:complex. z ∈ U ⇒ complex_measurable(X, S, F(z)) ∧ complex_measurable(X, S, D(z))",
			"∀x:A. ∀z:complex. x ∈ X ∖ N ∧ z ∈ U ⇒ complex_derivative_at(λs:complex. F(s, x), z, D(z, x))",
			"∀z:complex. " +
				"    z ∈ U ⇒ " +
				"    ∃r:real. ∃g:(A → real). " +
				"        &0 < r ∧ " +
				"        real_integrable(X, S, m, g) ∧ " +
				"        (∀s:complex. ∀x:A. |s - z| ≤ r ∧ x ∈ X ∖ N ⇒ |F(s, x)| + |D(s, x)| ≤ g(x))",
		},
		Conclusion: "holomorphic_on(U, λs:complex. complex_measure_integral(X, S, m, F(s))) ∧ " +
			"(∀s:complex. " +
			"    s ∈ U ⇒ " +
			"    complex_integrable(X, S, m, F(s)) ∧ " +
			"    complex_integrable(X, S, m, D(s)) ∧ " +
			"    complex_derivative_at(λz:complex. complex_measure_integral(X, S, m, F(z)), " +
			"        s, " +
			"        complex_measure_integral(X, S, m, D(s))))",
	},
		"P29 · §3 · Arith/Thesis/Continuation. Use a segment inside a smaller disk to bound "+
			"difference quotients. Along any nonzero sequence tending to zero their limit is "+
			"measurable. Apply complex dominated convergence. Check the extra logarithmic "+
			"factor separately for Mellin kernels. Counting measure gives the series case."),
})}
