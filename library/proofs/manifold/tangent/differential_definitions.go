// The differential chooses one source chart at the base point and
// evaluates every active target component by the coordinate Jacobian;
// into Euclidean space it is read in the global identity chart.

package tangent

import (
	"github.com/euc-ai/xugo/library/registry"
)

// DifferentialDef — the fiber differential as a normalized target family.
var DifferentialDef = differentialDefThm{family.Define(registry.DefEntry{
	Name:  "DifferentialDef",
	Key:   "prop_3c47ed096c032917",
	Const: "manifold_differential",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"(A → B) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"prod(set(B), B → num → real) → " +
		"num → " +
		"real",
	Reading: "The epsilon source chart contains x whenever the source is a " +
		"manifold and x lies in its carrier. Target components are zero on " +
		"incompatible charts and charts missing f(x); DifferentialCoordinate supplies " +
		"the formula for any active source chart, so consumers need not use the choice.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"∀d:prod(set(B), B → num → real). " +
			"    manifold_differential(M, N, f, x, v, d) = " +
			"    COND(compatible_chart(N, d) ∧ f(x) ∈ fst(d), " +
			"        matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, N.dim⟩( " +
			"                «coordinate map»(«source chart»(M, x), d, f), snd(«source chart»(M, x))(x)), " +
			"            v(«source chart»(M, x))), " +
			"        λi:num. &0)",
	},
})}

// TangentMapDef — the map on paired total spaces induced by a base map.
var TangentMapDef = tangentMapDefThm{family.Define(registry.DefEntry{
	Name:  "TangentMapDef",
	Key:   "prop_64bd153e0b435fb2",
	Const: "tangent_map",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"(A → B) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"prod(B, prod(set(B), B → num → real) → num → real)",
	Deps: []registry.EntryLike{DifferentialDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"    tangent_map(M, N, f, p) = (f(fst(p)), manifold_differential(M, N, f, fst(p), snd(p)))",
	},
})}

// EuclideanDifferentialDef — the differential of a map into ℝᴺ as an N-vector.
var EuclideanDifferentialDef = euclideanDifferentialDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanDifferentialDef",
	Key:   "prop_daf0943d22120a9e",
	Const: "manifold_euclidean_differential",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"num → " +
		"real",
	Reading: "Evaluate the Euclidean-target tangent family in its global " +
		"identity chart. On genuine tangent vectors of a smooth map this is a " +
		"normalized N-vector; no tangent-family representative is chosen.",
	Deps: []registry.EntryLike{DifferentialDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"    manifold_euclidean_differential(M, N, i)(x, v) = " +
			"    manifold_differential(M, " +
			"        euclidean_manifold(N), " +
			"        i, " +
			"        x, " +
			"        v, " +
			"        ({y:num → real | vec⟨N⟩(y)}, identity_map))",
	},
})}
