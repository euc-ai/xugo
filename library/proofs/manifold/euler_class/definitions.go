package euler_class

import (
	"github.com/euc-ai/xugo/library/registry"
)

var EulerClassDef = eulerClassDefThm{family.Define(registry.DefEntry{
	Name:  "EulerClassDef",
	Key:   "prop_edd2360d59640e74",
	Const: "tangent_euler_class",
	Type: "manifold_ops(A) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{},
	Reading: "On an oriented manifold the chosen metric supplies a representative. " +
		"Every metric gives the same real cohomology class in degree M.dim.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    tangent_euler_class(M) = " +
			"    de_rham_class(M, " +
			"        M.dim, " +
			"        riemannian_euler_form(M, " +
			"            εg:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"                riemannian_metric_on(M, g)))",
	},
})}

var EulerNumberDef = eulerNumberDefThm{family.Define(registry.DefEntry{
	Name:  "EulerNumberDef",
	Key:   "prop_586d6e19d5181d09",
	Const: "tangent_euler_number",
	Type:  "manifold_ops(A) → real",
	Deps:  []registry.EntryLike{EulerClassDef},
	Reading: "On a compact oriented manifold every representative has compact " +
		"support and Stokes makes its integral independent of the choice in the coset.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    tangent_euler_number(M) = induced_map(manifold_form_integral(M), tangent_euler_class(M))",
	},
})}
