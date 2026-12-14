// A chart identifies a tangent-disk fiber and its diagonal map with Euclidean coordinates.

package manifold_diagonal

import (
	"github.com/euc-ai/xugo/library/registry"
)

var embeddedTangentFiberDiskDef = embeddedTangentFiberDiskDefThm{family.Define(registry.DefEntry{
	Name:  "embeddedTangentFiberDiskDef",
	Key:   "prop_52e8c31fd5bc612f",
	Const: "embedded_tangent_fiber_disk",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"prod(set(A), A → num → real) → " +
		"A → " +
		"real → " +
		"set(num → real)",
	Reading: "This is the coordinate preimage of the actual tangent disk " +
		"at x. The Euclidean vector guard excludes arbitrary tails. Geometry " +
		"laws require an active chart; nonpositive radii give empty disks.",
	Deps: []registry.EntryLike{EmbeddedTangentDiskDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀δ:real. " +
			"    embedded_tangent_fiber_disk(M, N, i, c, x, δ) = " +
			"    {u:num → real | " +
			"        vec⟨M.dim⟩(u) ∧ (x, tangent_from_chart(M, c, x, u)) ∈ embedded_tangent_disk(M, N, i, δ)}",
	},
})}

var diagonalFiberMapDef = diagonalFiberMapDefThm{family.Define(registry.DefEntry{
	Name:  "diagonalFiberMapDef",
	Key:   "prop_7a2aab886e6012fa",
	Const: "diagonal_fiber_map",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"((num → real) → A) → " +
		"prod(set(A), A → num → real) → " +
		"A → " +
		"(num → real) → " +
		"A",
	Reading: "The map reconstructs the tangent vector with coordinate u at x " +
		"and takes the second diagonal-map component. Its values away from normalized " +
		"coordinate vectors are not used by its geometric or integration laws.",
	Deps: []registry.EntryLike{diagonalMapDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀r:((num → real) → A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀u:(num → real). " +
			"    diagonal_fiber_map(M, N, i, r, c, x)(u) = " +
			"    snd(diagonal_neighbourhood_map(M, N, i, r)((x, tangent_from_chart(M, c, x, u))))",
	},
})}
