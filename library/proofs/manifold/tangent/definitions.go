// A tangent vector is a compatible family of chart components at a
// fixed base point, zero on every chart that is not active there.

package tangent

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/vector/matrix"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// TangentVectorDef — chart components with Jacobian compatibility.
var TangentVectorDef = tangentVectorDefThm{family.Define(registry.DefEntry{
	Name:  "TangentVectorDef",
	Key:   "prop_fc322a40ec80a993",
	Const: "tangent_vector_on",
	Type:  "manifold_ops(A) → A → (prod(set(A), A → num → real) → num → real) → bool",
	Reading: "The base point must lie in the manifold carrier. Each component is a padded " +
		"M.dim-vector; incompatible charts and compatible charts not containing the point have zero " +
		"component. Normalization makes equality literal equality of functions on all chart pairs.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀x:A. ∀v:(prod(set(A), A → num → real) → num → real). " +
			"    tangent_vector_on(M, x, v) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    x ∈ ⋃M.topology ∧ " +
			"    (∀c:prod(set(A), A → num → real). vec⟨M.dim⟩(v(c))) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ¬«active»(M, x, c) ⇒ v(c) = (λi:num. &0)) ∧ " +
			"    (∀c d:prod(set(A), A → num → real). " +
			"        «active»(M, x, c) ∧ «active»(M, x, d) ⇒ " +
			"        v(d) = " +
			"        matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), snd(c)(x)), " +
			"            v(c)))",
	},
})}

// TangentFromChartDef — propagate a vector from one chart using the
// transition Jacobians, with zero components on inactive charts.
var TangentFromChartDef = tangentFromChartDefThm{family.Define(registry.DefEntry{
	Name:  "TangentFromChartDef",
	Key:   "prop_d8c1431a86a289d3",
	Const: "tangent_from_chart",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"A → " +
		"(num → real) → " +
		"prod(set(A), A → num → real) → " +
		"num → " +
		"real",
	Reading: "The constructor is zero unless its source chart and the output chart both contain " +
		"x and are compatible, and u is a padded M.dim-vector. Its fiber laws require a manifold and " +
		"an active source chart; no chosen inverse is used away from a chart image in those laws.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀u:(num → real). " +
			"∀d:prod(set(A), A → num → real). " +
			"    tangent_from_chart(M, c, x, u, d) = " +
			"    COND(«active»(M, x, c) ∧ «active»(M, x, d) ∧ vec⟨M.dim⟩(u), " +
			"        matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), snd(c)(x)), u), " +
			"        λi:num. &0)",
	},
})}

// TangentModuleDef — the fiber inside the module of all chart families.
var TangentModuleDef = tangentModuleDefThm{family.Define(registry.DefEntry{
	Name:  "TangentModuleDef",
	Key:   "prop_6f8b27ee15f5f71a",
	Const: "tangent_module",
	Type:  "manifold_ops(A) → A → module_ops(real, prod(set(A), A → num → real) → num → real)",
	Deps:  []registry.EntryLike{TangentVectorDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀x:A. " +
			"    tangent_module(M, x) = " +
			"    restrict_module( " +
			"        function_module(«Euclidean module»(M.dim), 𝕌⟨A:prod(set(A), A → num → real)⟩), " +
			"        {v:(prod(set(A), A → num → real) → num → real) | tangent_vector_on(M, x, v)})",
	},
})}

// TangentBundleDef — a point of TM retains both its base and its vector.
var TangentBundleDef = tangentBundleDefThm{family.Define(registry.DefEntry{
	Name:  "TangentBundleDef",
	Key:   "prop_1e60b43dcaa70a62",
	Const: "tangent_bundle",
	Type:  "manifold_ops(A) → set(prod(A, prod(set(A), A → num → real) → num → real))",
	Deps:  []registry.EntryLike{TangentVectorDef},
	Reading: "Zero tangent vectors at different base points are the same " +
		"component function, but the corresponding pairs in the total space " +
		"are distinct. No points lie over points outside the manifold carrier.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    tangent_bundle(M) = " +
			"    {p:prod(A, prod(set(A), A → num → real) → num → real) | tangent_vector_on(M, fst(p), snd(p))}",
	},
})}
