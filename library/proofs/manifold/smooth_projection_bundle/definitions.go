package smooth_projection_bundle

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SmoothProjectionDef = smoothProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothProjectionDef",
	Key:   "prop_c3e41a4eeef8a50d",
	Const: "smooth_projection_bundle",
	Type:  "manifold_ops(A) → projection_bundle_ops(A) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). " +
			"    smooth_projection_bundle(M, E) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀i j:num. " +
			"        i < E.size ∧ j < E.size ⇒ " +
			"        smooth_manifold_function(M, λx:A. re(E.projection(x, i, j))) ∧ " +
			"        smooth_manifold_function(M, λx:A. im(E.projection(x, i, j)))) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∉ ⋃M.topology ∨ E.size ≤ i ∨ E.size ≤ j ⇒ " +
			"        E.projection(x, i, j) = complex_of_real(&0)) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ ⋃M.topology ∧ i < E.size ∧ j < E.size ⇒ " +
			"        E.projection(x, i, j) = complex_conj(E.projection(x, j, i)) ∧ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < E.size}, " +
			"            λl:num. E.projection(x, i, l) * E.projection(x, l, j)) = " +
			"        E.projection(x, i, j))",
	},
})}

var SmoothBundleMapDef = smoothBundleMapDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothBundleMapDef",
	Key:   "prop_4723e460e5380bf8",
	Const: "smooth_projection_map",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(A → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀B:(A → num → num → complex). " +
			"    smooth_projection_map(M, E, F, B) ⇔ " +
			"    (∀i j:num. " +
			"        i < F.size ∧ j < E.size ⇒ " +
			"        smooth_manifold_function(M, λx:A. re(B(x, i, j))) ∧ " +
			"        smooth_manifold_function(M, λx:A. im(B(x, i, j)))) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∉ ⋃M.topology ∨ F.size ≤ i ∨ E.size ≤ j ⇒ B(x, i, j) = complex_of_real(&0)) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ ⋃M.topology ∧ i < F.size ∧ j < E.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {a:num | a < F.size}, " +
			"            λa:num. " +
			"                F.projection(x, i, a) * " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {b:num | b < E.size}, " +
			"                    λb:num. B(x, a, b) * E.projection(x, b, j))) = " +
			"        B(x, i, j))",
	},
})}
