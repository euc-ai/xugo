// The diagonal map restricts to a fiber diffeomorphism with identity derivative at zero.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalFiberMapZero = diagonalFiberMapZeroThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFiberMapZero",
	Key:  "prop_629b1be146b9cca1",
	Reading: "Only the retraction equation at x is read. The chart need not be compatible or " +
		"contain x: the chart reconstruction of the zero vector is the zero tangent either way.",
	Deps: []registry.EntryLike{
		diagonalFiberMapDef,
		tangent.TangentFromChartDef,
		DiagonalMapZeroSection,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀r:((num → real) → A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A.",
		Hypotheses: []string{"r(i(x)) = x"},
		Conclusion: "diagonal_fiber_map(M, N, i, r, c, x)((λj:num. &0)) = x",
	},
		"TangentFromChartDef reconstructs the zero tangent from the zero coordinate "+
			"vector in either branch of its guard. DiagonalMapZeroSection sends its "+
			"total-space pair to (x,x), so diagonalFiberMapDef gives the result."),
})}

var DiagonalFiberMapZeroJacobian = diagonalFiberMapZeroJacobianThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFiberMapZeroJacobian",
	Key:  "prop_9420c3393d190a78",
	Reading: "The output chart is the same chart used to identify the tangent fiber. The " +
		"Jacobian claim is local near zero; it does not assume every ambient step lies in U " +
		"or every image point lies in c. The empty matrix has determinant one at M.dim=0.",
	Deps: []registry.EntryLike{
		diagonalFiberMapDef,
		DiagonalFiberMapZero,
		tangent.EuclideanDifferentialCoordinate,
		tangent.TangentFromChart,
		tangent.DifferentialCompose,
		tangent.DifferentialIdentity,
		vec_smooth.JacobianChain,
		vec_smooth.PartialDerivativeLocal,
		determinant.DeterminantIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀z:A. z ∈ ⋃M.topology ⇒ r(i(z)) = z",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
		},
		Conclusion: "vec_jacobian_matrix⟨M.dim, M.dim⟩(snd(c) ∘ diagonal_fiber_map(M, N, i, r, c, x), " +
			"    (λj:num. &0)) = " +
			"matrix_identity(real_ring, M.dim) ∧ " +
			"vec_jacobian_determinant⟨M.dim⟩(snd(c) ∘ diagonal_fiber_map(M, N, i, r, c, x), (λj:num. &0)) = &1",
	},
		"Near zero the ambient tangent step remains in U and the retracted point remains in c. "+
			"EuclideanDifferentialCoordinate identifies the affine step derivative with di at x; "+
			"differentiating the retraction identity r after i gives the identity in chart c. The chain rule "+
			"therefore gives the identity coordinate matrix, and DeterminantIdentity gives determinant one."),
})}

var DiagonalFiberDiffeomorphism = diagonalFiberDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFiberDiffeomorphism",
	Key:  "prop_aff93dae0dad78dc",
	Reading: "The supplied disk diffeomorphism fixes the precise δ and W; no compactness is needed " +
		"after those data are supplied. Its first-coordinate identity is essential for restricting its " +
		"inverse to the same fiber. Both open submanifolds are the actual ambient restrictions.",
	Deps: []registry.EntryLike{
		diagonalFiberMapDef,
		embeddedTangentFiberDiskDef,
		TangentFiberInclusionSmooth,
		tangent.TangentFromChart,
		tangent.TangentChartReconstruct,
		DiagonalFiberMapZero,
		tangent.TangentChartInverse,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.SmoothMapRestrict,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.SmoothMapConstant,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀δ:real. " +
			"∀W:set(prod(A, A)). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀z:A. z ∈ ⋃M.topology ⇒ r(i(z)) = z",
			"&0 < δ",
			"W ∈ product_manifold(M, M).topology",
			"smooth_manifold_diffeomorphism(«disk manifold»(M, N, i, δ), " +
				"    «diagonal target manifold»(M, W), " +
				"    diagonal_neighbourhood_map(M, N, i, r))",
			"compatible_chart(M, c)",
			"x ∈ fst(c)",
		},
		Conclusion: "«diagonal slice»(M, x, W) ∈ M.topology ∧ " +
			"x ∈ «diagonal slice»(M, x, W) ∧ " +
			"image(diagonal_fiber_map(M, N, i, r, c, x), embedded_tangent_fiber_disk(M, N, i, c, x, δ)) = " +
			"«diagonal slice»(M, x, W) ∧ " +
			"smooth_manifold_diffeomorphism( " +
			"    euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"    open_submanifold(M, «diagonal slice»(M, x, W)), " +
			"    diagonal_fiber_map(M, N, i, r, c, x))",
	},
		"The first component of the diagonal map is the base point, so its bijection restricts "+
			"to a bijection between the coordinate fiber disk and the slice W at x. "+
			"TangentFiberInclusionSmooth and the forward diagonal map give smoothness; the inverse "+
			"on the slice is y↦snd(inverse_on(D,Φ,(x,y)))(c), smooth in lifted tangent coordinates. "+
			"The slice is open by the product topology, and DiagonalFiberMapZero supplies x in it."),
})}
