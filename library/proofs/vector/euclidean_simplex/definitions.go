// definitions.go — the standard n-simplex of ℝⁿ⁺¹, the points with n + 1
// nonnegative coordinates summing to 1, and the affine maps between the
// standard simplices that the faces and the degeneracies of a simplicial
// set are read through; and the affine coordinates that read the reduced
// simplex of ℝᵏ in the standard simplex Δᵏ.

package euclidean_simplex

import (
	"github.com/euc-ai/xugo/library/registry"
)

// EuclideanSimplexDef — `euclidean_simplex(n)`: the standard n-simplex Δⁿ,
// the (n + 1)-vectors with nonnegative coordinates summing to 1. Δ⁰ is the
// one point e₀, Δ¹ the segment from e₀ to e₁.
var EuclideanSimplexDef = euclideanSimplexDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanSimplexDef",
	Key:   "prop_c594c32c911f7915",
	Const: "euclidean_simplex",
	Type:  "num → set(num → real)",
	Equations: []string{
		"∀n:num. " +
			"    euclidean_simplex(n) = " +
			"    {t:(num → real) | vec⟨n + 1⟩(t) ∧ (∀i:num. i ≤ n ⇒ &0 ≤ t(i)) ∧ Σ_{i<n + 1} t(i) = &1}",
	},
})}

// EuclideanCofaceDef — `euclidean_coface(i)`: a zero coordinate inserted
// at i, the coordinates from i on moved up one place. For i ≤ n + 1 it
// carries Δⁿ onto the face of Δⁿ⁺¹ opposite the vertex eᵢ; past n + 1 it
// is the identity on Δⁿ.
var EuclideanCofaceDef = euclideanCofaceDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanCofaceDef",
	Key:   "prop_241709352337b9ac",
	Const: "euclidean_coface",
	Type:  "num → (num → real) → num → real",
	Equations: []string{
		"∀i:num. " +
			"    euclidean_coface(i) = λt:(num → real). λj:num. COND(j < i, t(j), COND(j = i, &0, t(j - 1)))",
	},
})}

// EuclideanCodegeneracyDef — `euclidean_codegeneracy(i)`: coordinates i
// and i + 1 added into one, the coordinates past them moved down one
// place. For i ≤ n it carries Δⁿ⁺¹ into Δⁿ, collapsing the edge from eᵢ to
// eᵢ₊₁.
var EuclideanCodegeneracyDef = euclideanCodegeneracyDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanCodegeneracyDef",
	Key:   "prop_dfcd9e785f7f01cf",
	Const: "euclidean_codegeneracy",
	Type:  "num → (num → real) → num → real",
	Equations: []string{
		"∀i:num. " +
			"    euclidean_codegeneracy(i) = " +
			"    λt:(num → real). λj:num. COND(j < i, t(j), COND(j = i, t(i) + t(i + 1), t(j + 1)))",
	},
})}

// AffineCoordinatesDef — `simplex_affine_coordinates(k, x)`: the
// barycentric coordinates in ℝᵏ⁺¹ of a point x of ℝᵏ, 1 − Σ x followed by
// the coordinates of x, through which the reduced k-simplex is read in the
// standard simplex Δᵏ.
var AffineCoordinatesDef = affineCoordinatesDefThm{family.Define(registry.DefEntry{
	Name:  "AffineCoordinatesDef",
	Key:   "prop_bd2fc2158f8e4e99",
	Const: "simplex_affine_coordinates",
	Type:  "num → (num → real) → num → real",
	Reading: "These coordinates map the reduced k-simplex to " +
		"barycentric coordinates in R^(k + 1). The tangent columns are e_(j + " +
		"1)−e_0, so the boundary is the alternating sum of the ordered faces.",
	Equations: []string{
		"∀k:num. ∀x:(num → real). ∀i:num. " +
			"    simplex_affine_coordinates(k, x, i) = " +
			"    COND(i = 0, &1 - real_sum({j:num | j < k}, λj:num. x(j)), COND(i ≤ k, x(i - 1), &0))",
	},
})}
