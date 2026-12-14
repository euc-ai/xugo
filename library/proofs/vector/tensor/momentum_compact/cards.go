package momentum_compact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

var MomentumClosure = momentumClosureThm{family.Add(registry.ProofEntry{
	Name: "MomentumClosure",
	Key:  "prop_28dc240a2e30bbc2",
	Reading: "The compactification by all linear coordinates admits closed addition and affine " +
		"cuts. Common one-sided bounds add, and a finite sum coordinate forces ordinary addition of " +
		"finite coordinates under these bounds. Each point at infinity has a unique limiting direction.",
	Deps: []registry.EntryLike{
		ultrafilter.CompactLimit,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀P Q Z:((num → real) → real). ∀u:(num → real). ∀a b:real.",
		Hypotheses: []string{
			"momentum(P)",
			"momentum(Q)",
			"momentum(Z)",
			"momentum_sum(P, Q, Z)",
		},
		Conclusion: "compact_in(indexed_product_topology(𝕌, " +
			"        λx:(num → real). real_of_num(0), " +
			"        λx:(num → real). real_topology), " +
			"    {p:(num → real) → real | momentum(p)}) ∧ " +
			"(momentum_bound(a) ≤ P(u) ∧ momentum_bound(b) ≤ Q(u) ⇒ " +
			"    momentum_bound(a + b) ≤ Z(u) ∧ " +
			"    (Z(u) < &1 ⇒ " +
			"        ∃s t:real. " +
			"            P(u) = momentum_bound(s) ∧ " +
			"            Q(u) = momentum_bound(t) ∧ " +
			"            Z(u) = momentum_bound(s + t))) ∧ " +
			"(P(u) ≤ momentum_bound(a) ∧ Q(u) ≤ momentum_bound(b) ⇒ Z(u) ≤ momentum_bound(a + b)) ∧ " +
			"((∃w:(num → real). |P(w)| = &1) ⇒ " +
			"    ∃v:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), v) ∧ " +
			"        ‖v‖_2 = &1 ∧ " +
			"        (∀y:(num → real). &0 < dot⟨2⟩(real_add, real_mul, v, y) ⇒ P(y) = &1))",
	},
		"P04 · §20.5.1 · Activation/Transfer/Momentum. Close the addition graph in "+
			"the triple product. Pass bounds to limits along nets, avoiding cancellation "+
			"of opposite infinities. Separate distinct candidate directions by a linear "+
			"form of opposite strict signs. A polytope with positive support in the "+
			"limiting direction has infinite support there by the finite vertex formula."),
})}

var CompactProfiles = compactProfilesThm{family.Add(registry.ProofEntry{
	Name: "CompactProfiles",
	Key:  "prop_a94b4db23dd95419",
	Reading: "Every finite piecewise-linear profile extends uniquely and continuously " +
		"to compactified momentum space in bounded coordinates for the extended reals.",
	Deps: []registry.EntryLike{
		pl_profiles.LatticeProfile,
		pl_profiles.ProfileConvolution,
		MomentumClosure,
	},
	Build: family.Card(Statement{
		Binders: "∀f:((num → real) → real).",
		Hypotheses: []string{
			"pl_profile(f)",
		},
		Conclusion: "∃g:(((num → real) → real) → real). " +
			"    continuous_map(subtopology(indexed_product_topology(𝕌, " +
			"                λx:(num → real). real_of_num(0), " +
			"                λx:(num → real). real_topology), " +
			"            {P:(num → real) → real | momentum(P)}), " +
			"        real_topology, " +
			"        g) ∧ " +
			"    (∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"        g(λu:(num → real). momentum_bound(dot⟨2⟩(real_add, real_mul, x, u))) = " +
			"        momentum_bound(f(x))) ∧ " +
			"    (∀P:((num → real) → real). momentum(P) ⇒ |g(P)| ≤ &1) ∧ " +
			"    (∀h:(((num → real) → real) → real). " +
			"        continuous_map(subtopology(indexed_product_topology(𝕌, " +
			"                    λx:(num → real). real_of_num(0), " +
			"                    λx:(num → real). real_topology), " +
			"                {P:(num → real) → real | momentum(P)}), " +
			"            real_topology, " +
			"            h) ∧ " +
			"        (∀x:(num → real). " +
			"            vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"            h(λu:(num → real). momentum_bound(dot⟨2⟩(real_add, real_mul, x, u))) = " +
			"            momentum_bound(f(x))) ⇒ " +
			"        ∀P:((num → real) → real). momentum(P) ⇒ g(P) = h(P))",
	},
		"G27 · §10 · Activation/Transfer/Momentum. Extend each linear coordinate with its finite "+
			"intercept, then apply finite maxima and minima. Density transfers weak inequalities and "+
			"continuity opens strict superlevel sets. Normalize a convolution on the plane before extending "+
			"it. Use the addition relation and approximating nets at infinity to avoid indeterminate sums."),
})}
