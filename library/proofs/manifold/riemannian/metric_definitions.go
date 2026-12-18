// Riemannian metrics are normalized compatible families of positive definite coordinate matrices.

package riemannian

import (
	_ "github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var MetricDef = metricDefThm{family.Define(registry.DefEntry{
	Name:  "MetricDef",
	Key:   "prop_599cbf91110028e3",
	Const: "riemannian_metric_on",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"bool",
	Reading: "Every matrix is padded; incompatible charts and points outside the " +
		"coordinate image carry the zero matrix. Positive definiteness is tested on nonzero " +
		"padded vectors only at points in the image. Compatibility is covariant: the source " +
		"matrix is Jacobian-transpose times the target matrix times Jacobian. Dimension " +
		"zero has the unique empty matrix, and the empty manifold has the zero family.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"    riemannian_metric_on(M, g) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀y:(num → real). matrix⟨M.dim, M.dim⟩(g(c, y))) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀y:(num → real). " +
			"        ¬(compatible_chart(M, c) ∧ y ∈ «chart image»(c)) ⇒ g(c, y) = «zero real matrix») ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"        compatible_chart(M, c) ⇒ " +
			"        (∀i j:num. " +
			"            i < M.dim ∧ j < M.dim ⇒ " +
			"            vec_smooth_on⟨M.dim⟩(«chart image»(c), λy:(num → real). g(c, y, i, j))) ∧ " +
			"        (∀y:(num → real). " +
			"            y ∈ «chart image»(c) ⇒ " +
			"            transpose(g(c, y)) = g(c, y) ∧ " +
			"            (∀v:(num → real). " +
			"                vec⟨M.dim⟩(v) ∧ v ≠ (λi:num. &0) ⇒ " +
			"                &0 < ⟪v, matrix_act⟨M.dim⟩(g(c, y), v)⟫_(M.dim)))) ∧ " +
			"    (∀c d:prod(set(A), A → num → real). ∀y:(num → real). " +
			"        compatible_chart(M, c) ∧ compatible_chart(M, d) ∧ y ∈ «overlap»(c, d) ⇒ " +
			"        g(c, y) = " +
			"        matrix_product(real_ring, " +
			"            M.dim, " +
			"            transpose(vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), y)), " +
			"            matrix_product(real_ring, " +
			"                M.dim, " +
			"                g(d, «transition»(c, d, y)), " +
			"                vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), y))))",
	},
})}

var PairingDef = pairingDefThm{family.Define(registry.DefEntry{
	Name:  "PairingDef",
	Key:   "prop_b82d8b07cc587e6a",
	Const: "riemannian_pairing",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"real",
	Deps: []registry.EntryLike{MetricDef},
	Reading: "A compatible chart through the base point is chosen only on valid tangent " +
		"inputs for a Riemannian metric. PairingChart removes this choice from every " +
		"calculation. Invalid inputs, including points outside the manifold carrier, give zero.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀x:A. " +
			"∀v w:(prod(set(A), A → num → real) → num → real). " +
			"    riemannian_pairing(M, g, x, v, w) = " +
			"    COND(riemannian_metric_on(M, g) ∧ tangent_vector_on(M, x, v) ∧ tangent_vector_on(M, x, w), " +
			"        ⟪v(«source chart»(M, x)), " +
			"            matrix_act⟨M.dim⟩(g(«source chart»(M, x), snd(«source chart»(M, x))(x)), " +
			"                w(«source chart»(M, x)))⟫_(M.dim), " +
			"        &0)",
	},
})}

var InducedMetricDef = inducedMetricDefThm{family.Define(registry.DefEntry{
	Name:  "InducedMetricDef",
	Key:   "prop_acb8ab7f3254f1c8",
	Const: "riemannian_induced_metric",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(A → num → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real)",
	Reading: "This is the Euclidean Gram matrix of the coordinate differential, " +
		"normalized on all compatible charts. Immersion supplies positive definiteness; the " +
		"definition of a general Riemannian metric does not require an immersion or an embedding.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀f:(A → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀i j:num. " +
			"    riemannian_induced_metric(M, N, f, c, y, i, j) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c) ∧ i < M.dim ∧ j < M.dim, " +
			"        Σ_{a<N} vec_jacobian_matrix⟨M.dim, N⟩(f ∘ inverse_on(fst(c), snd(c)), y)(a, i) * " +
			"        vec_jacobian_matrix⟨M.dim, N⟩(f ∘ inverse_on(fst(c), snd(c)), y)(a, j), " +
			"        &0)",
	},
})}
