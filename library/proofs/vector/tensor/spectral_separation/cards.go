package spectral_separation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

var LogLatticeSeparation = logLatticeSeparationThm{family.Add(registry.ProofEntry{
	Name: "LogLatticeSeparation",
	Key:  "prop_dfc0f73455309951",
	Reading: "On a compact Hausdorff spectrum with continuous positive point-separating coordinates, " +
		"normalized logarithmic differences approximate every real continuous function uniformly.",
	Deps: []registry.EntryLike{
		compact.CompactFip,
		real_valued.Urysohn,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀C:set(A → real). ∀f:(A → real). ∀e:real.",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"hausdorff(T)",
			"(λx:A. real_of_num(1)) ∈ C",
			"∀g:(A → real). g ∈ C ⇒ continuous_map(T, real_topology, g) ∧ (∀x:A. x ∈ ⋃T ⇒ &0 < g(x))",
			"∀g h:(A → real). g ∈ C ∧ h ∈ C ⇒ (λx:A. g(x) + h(x)) ∈ C ∧ (λx:A. g(x) * h(x)) ∈ C",
			"∀x y:A. x ∈ ⋃T ∧ y ∈ ⋃T ∧ x ≠ y ⇒ ∃g:(A → real). g ∈ C ∧ g(x) ≠ g(y)",
			"continuous_map(T, real_topology, f)",
			"&0 < e",
		},
		Conclusion: "∃m:num. ∃g h:(A → real). " +
			"    0 < m ∧ g ∈ C ∧ h ∈ C ∧ (∀x:A. x ∈ ⋃T ⇒ |f(x) - (log(g(x)) - log(h(x))) / &m| < e)",
	},
		"P23 · §4 · TensorRate/LogApprox. Use products and powers for rational combinations "+
			"and integer diagonals for dense constants. After clearing denominators, large-power "+
			"direct sums approximate maxima to log(2)/k. Negation gives minima. Interpolate at "+
			"two points, then take two finite subcovers for the lattice approximation."),
})}
