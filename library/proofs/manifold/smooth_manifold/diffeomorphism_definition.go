// A smooth diffeomorphism has a smooth inverse on its target carrier.

package smooth_manifold

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiffeomorphismDef = diffeomorphismDefThm{family.Define(registry.DefEntry{
	Name:  "DiffeomorphismDef",
	Key:   "prop_24c35cabb155d3db",
	Const: "smooth_manifold_diffeomorphism",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → bool",
	Reading: "Source and target have equal dimension. The inverse is " +
		"the total inverse_on function, whose values are specified only on " +
		"the target carrier; no orientation is part of this predicate.",
	Deps: []registry.EntryLike{
		SmoothMapDef,
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). " +
			"    smooth_manifold_diffeomorphism(M, N, f) ⇔ " +
			"    M.dim = N.dim ∧ " +
			"    smooth_manifold_map(M, N, f) ∧ " +
			"    homeomorphic_map(M.topology, N.topology, f) ∧ " +
			"    smooth_manifold_map(N, M, inverse_on(⋃M.topology, f))",
	},
})}
