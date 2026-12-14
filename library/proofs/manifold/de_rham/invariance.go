// Smoothly homotopic maps induce the same map on each de Rham cohomology module.

package de_rham

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var HomotopyInvariance = homotopyInvarianceThm{family.Add(registry.ProofEntry{
	Name: "HomotopyInvariance",
	Key:  "prop_79fdb3b31968704e",
	Reading: "The homotopy is smooth on the product with an open time set containing " +
		"[0,1]. Endpoint equations are only on the base carrier, and equality of induced " +
		"maps is only claimed on actual cohomology classes; no compactness assumption is " +
		"needed. Endpoint composition and carrier congruence give smoothness of f and g, " +
		"while CohomologyMapHom puts the class pulled back along H in the cylinder carrier.",
	Deps: []registry.EntryLike{
		Complex,
		EndpointSmooth,
		EndpointCochainHomotopy,
		PullbackCochain,
		PullbackDef,
		CohomologyModuleDef,
		differential_form.PullbackCompose,
		differential_form.PullbackCoordinate,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothMapCongruence,
		vec_smooth.PartialDerivativeLocal,
		cochain_complex.HomotopicSameCohomologyMap,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀J:set(num → real). " +
			"∀H:(prod(A, num → real) → B). " +
			"∀f g:(A → B). " +
			"∀s:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"J ∈ euclidean_topology(1)",
			"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
			"smooth_manifold_map(«cylinder manifold»(M, J), N, H)",
			"∀x:A. x ∈ ⋃M.topology ⇒ H((x, «time point»(&0))) = f(x) ∧ H((x, «time point»(&1))) = g(x)",
			"s ∈ de_rham_cohomology_module(N, k).carrier",
		},
		Conclusion: "de_rham_pullback(M, N, k, f)(s) = de_rham_pullback(M, N, k, g)(s)",
	},
		"The two endpoint pullbacks agree on the cylinder cohomology by EndpointCochainHomotopy and "+
			"HomotopicSameCohomologyMap. Apply them to the pullback of s along H and use contravariant "+
			"composition (CohomologyMapCompose and differential_form.PullbackCompose). Smoothness of "+
			"the canonical endpoint maps and carrier agreement with f and g give their smoothness and "+
			"identify their induced maps by CohomologyMapCongruence and PullbackCoordinate."),
})}
