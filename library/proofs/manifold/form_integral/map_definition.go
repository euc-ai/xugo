// Oriented diffeomorphisms have positive coordinate Jacobians on chart preimages.

package form_integral

import (
	_ "github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/registry"
)

var OrientedDiffeomorphismDef = orientedDiffeomorphismDefThm{family.Define(registry.DefEntry{
	Name:  "OrientedDiffeomorphismDef",
	Key:   "prop_7e37b14457ec0d62",
	Const: "oriented_diffeomorphism",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → bool",
	Deps:  []registry.EntryLike{OrientedManifoldOn, PositiveChartDef},
	Reading: "Source and target have equal dimension. The forward map is a homeomorphism " +
		"and both it and its carrier inverse are smooth. Positivity is checked on open " +
		"chart-preimage domains; an entire source chart need not map into one target chart. The " +
		"inverse has arbitrary values off the target carrier, which the predicate does not use.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). " +
			"    oriented_diffeomorphism(M, N, f) ⇔ " +
			"    M.dim = N.dim ∧ " +
			"    oriented_manifold_on(M) ∧ " +
			"    oriented_manifold_on(N) ∧ " +
			"    smooth_manifold_map(M, N, f) ∧ " +
			"    homeomorphic_map(M.topology, N.topology, f) ∧ " +
			"    smooth_manifold_map(N, M, inverse_on(⋃M.topology, f)) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). " +
			"        positive_manifold_chart(M, c) ∧ positive_manifold_chart(N, d) ⇒ " +
			"        (∀y:(num → real). " +
			"            y ∈ «map domain»(c, d, f) ⇒ " +
			"            &0 < vec_jacobian_determinant⟨M.dim⟩(«coordinate map»(c, d, f), y)))",
	},
})}
