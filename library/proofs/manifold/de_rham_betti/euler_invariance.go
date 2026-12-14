// Cohomology isomorphisms make the Euler characteristic invariant under atlas changes and smooth homotopy equivalence.

package de_rham_betti

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var EulerCohomologyIsomorphic = eulerCohomologyIsomorphicThm{family.Add(registry.ProofEntry{
	Name: "EulerCohomologyIsomorphic",
	Key:  "prop_7355a9212c1dd303",
	Reading: "The manifold dimensions can differ, so the two defining sums need a common " +
		"bound before comparison. All high-degree terms vanish on the corresponding manifold. " +
		"The finiteness hypothesis makes both sides ordinary Euler characteristics; without " +
		"it the equation would rest on the one value module_dim takes off finite bases.",
	Deps: []registry.EntryLike{BettiIsomorphic, EulerFiniteRange, real_sum.Congruence},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B).",
		Hypotheses: []string{
			"∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(M, q))",
			"∀k:num. " +
				"    module_isomorphic(real_ring, " +
				"        de_rham_cohomology_module(M, k), " +
				"        de_rham_cohomology_module(N, k))",
		},
		Conclusion: "(∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(N, q))) ∧ " +
			"de_rham_euler(M) = de_rham_euler(N)",
	},
		"BettiIsomorphic transfers finiteness and equality in every degree. Extend both Euler "+
			"sums to the common bound M.dim + N.dim by EulerFiniteRange and compare termwise."),
})}

var EulerDiffeomorphism = eulerDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "EulerDiffeomorphism",
	Key:  "prop_4294d1db44e5bddf",
	Reading: "No orientation is required. Finite cohomology on the source makes " +
		"both sides ordinary Euler characteristics, the pullback isomorphisms " +
		"carrying it to the target; compactness is one way to supply that hypothesis.",
	Deps: []registry.EntryLike{
		EulerCohomologyIsomorphic,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		differential_form.PullbackCompose,
		differential_form.PullbackIdentity,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.DiffeomorphismInverse,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_diffeomorphism(M, N, f)",
			"∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(M, q))",
		},
		Conclusion: "de_rham_euler(M) = de_rham_euler(N)",
	},
		"Pullback by f and its carrier inverse are mutually inverse on each cohomology "+
			"carrier, by PullbackCochain, CohomologyMapCompose, CohomologyMapIdentity and "+
			"CohomologyMapCongruence. Apply EulerCohomologyIsomorphic to these isomorphisms."),
})}

var EulerHomotopyEquivalence = eulerHomotopyEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "EulerHomotopyEquivalence",
	Key:  "prop_b7ce3e5327f725a3",
	Reading: "Both composites are homotopic to their respective identities; a one-sided " +
		"retraction alone is insufficient. The homotopies are smooth on an open time " +
		"neighbourhood of the full unit interval, and the two manifold dimensions may differ.",
	Deps: []registry.EntryLike{
		EulerCohomologyIsomorphic,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.HomotopyInvariance,
		differential_form.PullbackCompose,
		differential_form.PullbackIdentity,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀g:(B → A). " +
			"∀J:set(num → real). " +
			"∀H:(prod(A, num → real) → A). " +
			"∀K:(prod(B, num → real) → B).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_manifold_map(N, M, g)",
			"∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(M, q))",
			"J ∈ euclidean_topology(1)",
			"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
			"smooth_manifold_map(«cylinder manifold»(M, J), M, H)",
			"smooth_manifold_map(«cylinder manifold»(N, J), N, K)",
			"∀x:A. x ∈ ⋃M.topology ⇒ H((x, «time point»(&0))) = g(f(x)) ∧ H((x, «time point»(&1))) = x",
			"∀y:B. y ∈ ⋃N.topology ⇒ K((y, «time point»(&0))) = f(g(y)) ∧ K((y, «time point»(&1))) = y",
		},
		Conclusion: "de_rham_euler(M) = de_rham_euler(N)",
	},
		"Apply HomotopyInvariance to both supplied homotopies. Contravariant "+
			"composition (PullbackCochain, CohomologyMapCompose, CohomologyMapIdentity) "+
			"makes f* and g* inverse on every cohomology carrier. EulerCohomologyIsomorphic "+
			"then transfers finite dimensionality and compares the Euler sums."),
})}
