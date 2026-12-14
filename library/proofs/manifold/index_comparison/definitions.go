package index_comparison

import (
	"github.com/euc-ai/xugo/library/registry"
)

var tangentOpenPushDef = tangentOpenPushDefThm{family.Define(registry.DefEntry{
	Name:  "tangentOpenPushDef",
	Key:   "prop_fc8a88a02a22c880",
	Const: "tangent_open_push",
	Type: "manifold_ops(A) → " +
		"manifold_ops(B) → " +
		"(A → B) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"set(relative_triple(prod(B, prod(set(B), B → num → real) → num → real)))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    tangent_open_push(M, N, f, a) = " +
			"    kc_open_extension(tangent_manifold(N).topology, " +
			"        image(tangent_map(M, N, f), tangent_bundle(M)), " +
			"        kc_pullback(subtopology(tangent_manifold(N).topology, " +
			"                image(tangent_map(M, N, f), tangent_bundle(M))), " +
			"            inverse_on(tangent_bundle(M), tangent_map(M, N, f)), " +
			"            a))",
	},
})}

var tangentAnalyticDef = tangentAnalyticDefThm{family.Define(registry.DefEntry{
	Name:  "tangentAnalyticDef",
	Key:   "prop_531fee5531483de0",
	Const: "tangent_analytic_index",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    tangent_analytic_index(M, a) = " +
			"    εz:int. ∃g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"        riemannian_metric_on(M, g) ∧ " +
			"        z = " +
			"        analytic_index(M, " +
			"            kc_pullback(cotangent_manifold(M).topology, " +
			"                inverse_on(tangent_bundle(M), cotangent_metric_flat(M, g)), " +
			"                a))",
	},
})}

var euclideanCoordinatesDef = euclideanCoordinatesDefThm{family.Define(registry.DefEntry{
	Name:  "euclideanCoordinatesDef",
	Key:   "prop_cb4dce0a1e91c546",
	Const: "euclidean_tangent_coordinates",
	Type: "num → " +
		"prod((num → real), prod(set((num → real)), (num → real) → num → real) → num → real) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀n:num. " +
			"∀p:prod((num → real), prod(set((num → real)), (num → real) → num → real) → num → real). " +
			"∀i:num. " +
			"    euclidean_tangent_coordinates(n, p, i) = " +
			"    COND(i < n, " +
			"        complex_of_real(fst(p)(i)) + " +
			"        complex_i * " +
			"        complex_of_real(snd(p)(({x:(num → real) | vec⟨n⟩(&0, x)}, λx:(num → real). x), i)), " +
			"        complex_of_real(&0))",
	},
})}

var ambientClassDef = ambientClassDefThm{family.Define(registry.DefEntry{
	Name:  "ambientClassDef",
	Key:   "prop_7a648bc16e8dc827",
	Deps:  []registry.EntryLike{tangentOpenPushDef, euclideanCoordinatesDef},
	Const: "torus_ambient_class",
	Type: "num → " +
		"set(relative_triple(num → complex)) → " +
		"set(relative_triple(prod((num → complex), " +
		"            prod(set((num → complex)), (num → complex) → num → real) → num → real)))",
	Equations: []string{
		"∀n:num. ∀a:set(relative_triple(num → complex)). " +
			"    torus_ambient_class(n, a) = " +
			"    tangent_open_push(euclidean_manifold(n), " +
			"        torus_manifold(n), " +
			"        torus_euclidean_map(n), " +
			"        kc_pullback(tangent_manifold(euclidean_manifold(n)).topology, " +
			"            euclidean_tangent_coordinates(n), " +
			"            a))",
	},
})}

var AmbientIndexDef = ambientIndexDefThm{family.Define(registry.DefEntry{
	Name:  "AmbientIndexDef",
	Key:   "prop_43e31d9fc12cce40",
	Deps:  []registry.EntryLike{tangentAnalyticDef, ambientClassDef},
	Const: "euclidean_analytic_index",
	Type:  "num → set(relative_triple(num → complex)) → int",
	Equations: []string{
		"∀n:num. ∀a:set(relative_triple(num → complex)). " +
			"    euclidean_analytic_index(n, a) = " +
			"    tangent_analytic_index(torus_manifold(n), torus_ambient_class(n, a))",
	},
})}
