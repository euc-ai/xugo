// Tangent disks measured by the embedding differential, the retraction-based diagonal map,
// and fiber scaling inside the tangent disk bundle.

package manifold_diagonal

import (
	"github.com/euc-ai/xugo/library/registry"
)

var EmbeddedTangentDiskDef = embeddedTangentDiskDefThm{family.Define(registry.DefEntry{
	Name:  "EmbeddedTangentDiskDef",
	Key:   "prop_9a6e501a6aa4b4ed",
	Const: "embedded_tangent_disk",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"real → " +
		"set(prod(A, prod(set(A), A → num → real) → num → real))",
	Reading: "The radius measures the Euclidean length of the image tangent " +
		"vector. The set includes the tangent-bundle carrier guard; arbitrary host " +
		"chart families are excluded. A nonpositive radius gives the empty disk.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real). ∀δ:real. " +
			"    embedded_tangent_disk(M, N, i, δ) = " +
			"    {p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"        p ∈ tangent_bundle(M) ∧ ‖manifold_euclidean_differential(M, N, i)(fst(p), snd(p))‖_N < δ}",
	},
})}

var diagonalMapDef = diagonalMapDefThm{family.Define(registry.DefEntry{
	Name:  "diagonalMapDef",
	Key:   "prop_4a180580057b8c65",
	Const: "diagonal_neighbourhood_map",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"((num → real) → A) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"prod(A, A)",
	Reading: "The first projection is literally the tangent base point. The " +
		"second evaluates the supplied retraction at the ambient affine tangent step; " +
		"smoothness is claimed only where that step stays in the retraction domain.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀r:((num → real) → A). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"    diagonal_neighbourhood_map(M, N, i, r)(p) = " +
			"    (fst(p), " +
			"        r(λj:num. i(fst(p), j) + manifold_euclidean_differential(M, N, i)(fst(p), snd(p))(j)))",
	},
})}

var diagonalHomotopyDef = diagonalHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "diagonalHomotopyDef",
	Key:   "prop_a5955e189a4f1879",
	Const: "diagonal_disk_homotopy",
	Type: "(real → real) → " +
		"prod(prod(A, prod(set(A), A → num → real) → num → real), num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real)",
	Reading: "Scale the fiber tangent vector by θ(t(0)) while keeping the base point fixed. " +
		"When θ takes values in [0, 1], every point of an embedded tangent disk D_δ remains in " +
		"D_δ for all real time parameters t, avoiding any ambient strip containment requirement.",
	Deps: []registry.EntryLike{},
	Equations: []string{
		"∀θ:(real → real). ∀z:prod(prod(A, prod(set(A), A → num → real) → num → real), num → real). " +
			"    diagonal_disk_homotopy(θ, z) = " +
			"    (fst(fst(z)), λc:prod(set(A), A → num → real). λj:num. θ(snd(z)(0)) * snd(fst(z))(c, j))",
	},
})}
