package smooth_projection_bundle

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_matrix"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothNormalizedInverse — a normalized inverse of a smooth map between smooth Hermitian
// projections on an open set of ℝ^d has smooth entries.
var SmoothNormalizedInverse = smoothNormalizedInverseThm{family.Add(registry.ProofEntry{
	Name: "SmoothNormalizedInverse",
	Key:  "prop_4769e7bbb9f90c1d",
	Deps: []registry.EntryLike{
		vec_smooth.SmoothMatrixInverse,
		complex_matrix.RealifiedDeterminant,
		complex_matrix.HermitianPositiveInverse,
		projection_bundle.InverseDef,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothSum,
	},
	Build: family.Card(Statement{
		Binders: "∀d:num. " +
			"∀U:set(num → real). " +
			"∀E F:projection_bundle_ops(num → real). " +
			"∀M V:((num → real) → num → num → complex). " +
			"∀k l:num.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(d)",
			"∀i j:num. " +
				"    i < E.size ∧ j < E.size ⇒ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). re(E.projection(x, i, j))) ∧ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). im(E.projection(x, i, j)))",
			"∀i j:num. " +
				"    i < F.size ∧ j < F.size ⇒ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). re(F.projection(x, i, j))) ∧ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). im(F.projection(x, i, j)))",
			"∀i j:num. " +
				"    i < F.size ∧ j < E.size ⇒ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). re(M(x, i, j))) ∧ " +
				"    vec_smooth_on⟨d⟩(U, λx:(num → real). im(M(x, i, j)))",
			"∀x:(num → real). ∀i j:num. " +
				"    x ∈ U ∧ i < E.size ∧ j < E.size ⇒ " +
				"    E.projection(x, i, j) = complex_conj(E.projection(x, j, i)) ∧ " +
				"    module_sum(complex_add, " +
				"        complex_of_real(&0), " +
				"        {c:num | c < E.size}, " +
				"        λc:num. E.projection(x, i, c) * E.projection(x, c, j)) = " +
				"    E.projection(x, i, j)",
			"∀x:(num → real). ∀i j:num. " +
				"    x ∈ U ∧ i < F.size ∧ j < F.size ⇒ " +
				"    F.projection(x, i, j) = complex_conj(F.projection(x, j, i)) ∧ " +
				"    module_sum(complex_add, " +
				"        complex_of_real(&0), " +
				"        {c:num | c < F.size}, " +
				"        λc:num. F.projection(x, i, c) * F.projection(x, c, j)) = " +
				"    F.projection(x, i, j)",
			"∀x:(num → real). ∀i j:num. " +
				"    x ∈ U ∧ i < F.size ∧ j < E.size ⇒ " +
				"    module_sum(complex_add, " +
				"        complex_of_real(&0), " +
				"        {a:num | a < F.size}, " +
				"        λa:num. " +
				"            F.projection(x, i, a) * " +
				"            module_sum(complex_add, " +
				"                complex_of_real(&0), " +
				"                {b:num | b < E.size}, " +
				"                λb:num. M(x, a, b) * E.projection(x, b, j))) = " +
				"    M(x, i, j)",
			"∀x:(num → real). ∀i j:num. " +
				"    x ∈ U ∧ i < E.size ∧ j < F.size ⇒ " +
				"    module_sum(complex_add, " +
				"        complex_of_real(&0), " +
				"        {a:num | a < E.size}, " +
				"        λa:num. " +
				"            E.projection(x, i, a) * " +
				"            module_sum(complex_add, " +
				"                complex_of_real(&0), " +
				"                {b:num | b < F.size}, " +
				"                λb:num. V(x, a, b) * F.projection(x, b, j))) = " +
				"    V(x, i, j)",
			"projection_inverse_on(U, E, F, M, V)",
			"k < E.size",
			"l < F.size",
		},
		Conclusion: "vec_smooth_on⟨d⟩(U, λx:(num → real). re(V(x, k, l))) ∧ " +
			"vec_smooth_on⟨d⟩(U, λx:(num → real). im(V(x, k, l)))",
	},
		"Write A = M*M + I_{E.size} − E.projection. Since FM = M and F is Hermitian, AV = "+
			"M*F = M*; and A is strictly positive definite Hermitian at each point (for any "+
			"nonzero v ∈ ℂ^(E.size), v*Av = ‖Mv‖² + ‖(I − E)v‖² > 0, since Mv = 0 and v = Ev "+
			"would force v = VMv = 0). By complex_matrix.HermitianPositiveInverse, det(A) ≠ 0 "+
			"and V = A⁻¹M*. The realified 2·E.size × 2·E.size matrix of A has smooth entries "+
			"and determinant |det A|² ≠ 0 (complex_matrix.RealifiedDeterminant), so "+
			"SmoothMatrixInverse makes the real and imaginary parts of A⁻¹ smooth, and V's "+
			"entries are finite sums of products of them with M's (SmoothMul, SmoothSum)."),
	Reading: "The clause VM = E.projection of projection_inverse_on, with E.projection a Hermitian " +
		"projection, is what makes M*M + I − E.projection strictly positive definite; F's smoothness " +
		"is never used. Smoothness is local on the open U, so V's values off U do not matter.",
})}

// SmoothBundleContinuous — a smooth projection bundle is a continuous projection bundle.
var SmoothBundleContinuous = smoothBundleContinuousThm{family.Add(registry.ProofEntry{
	Name: "SmoothBundleContinuous",
	Key:  "prop_37eac8e7cec0aa4",
	Deps: []registry.EntryLike{
		SmoothProjectionDef,
		smooth_manifold.SmoothManifoldTopology,
		smooth_manifold.FunctionContinuous,
		projection_bundle.ProjectionDef,
		complex_topology.ContinuousIffParts,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A).",
		Hypotheses: []string{"smooth_projection_bundle(M, E)"},
		Conclusion: "continuous_projection_bundle(M.topology, E)",
	},
		"The manifold gives is_topology(M.topology) (SmoothManifoldTopology), and the vanishing "+
			"and Hermitian idempotent clauses of ProjectionDef are those of SmoothProjectionDef. "+
			"FunctionContinuous makes the real and imaginary parts of each entry continuous, so "+
			"each entry is continuous into complex_topology (complex_topology.ContinuousIffParts)."),
	Reading: "Every clause of continuous_projection_bundle is a clause of smooth_projection_bundle " +
		"except continuity, and is_topology(M.topology) comes from the manifold.",
})}
