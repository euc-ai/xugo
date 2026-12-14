package k_pushforward

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TubularDef = tubularDefThm{family.Define(registry.DefEntry{
	Name:  "TubularDef",
	Key:   "prop_56e277f0b731f5cd",
	Const: "k_tubular_presentation",
	Type: "set(set(A)) → " +
		"set(set(B)) → " +
		"projection_bundle_ops(A) → " +
		"(A → B) → " +
		"(prod(A, num → complex) → B) → " +
		"bool",
	Equations: []string{
		"∀T:set(set(A)). " +
			"∀S:set(set(B)). " +
			"∀P:projection_bundle_ops(A). " +
			"∀j:(A → B). " +
			"∀h:(prod(A, num → complex) → B). " +
			"    k_tubular_presentation(T, S, P, j, h) ⇔ " +
			"    continuous_projection_bundle(T, P) ∧ " +
			"    image(h, projection_total_space(T, P)) ∈ S ∧ " +
			"    homeomorphic_map(projection_total_topology(T, P), " +
			"        subtopology(S, image(h, projection_total_space(T, P))), " +
			"        h) ∧ " +
			"    (∀x:A. x ∈ ⋃T ⇒ h((x, λi:num. complex_of_real(&0))) = j(x))",
	},
})}

var PushforwardDef = pushforwardDefThm{family.Define(registry.DefEntry{
	Name:  "PushforwardDef",
	Key:   "prop_70a78e328410a3f7",
	Const: "kc_tubular_pushforward",
	Type: "set(set(A)) → " +
		"set(set(B)) → " +
		"projection_bundle_ops(A) → " +
		"(prod(A, num → complex) → B) → " +
		"set(relative_triple(A)) → " +
		"set(relative_triple(B))",
	Equations: []string{
		"∀T:set(set(A)). " +
			"∀S:set(set(B)). " +
			"∀P:projection_bundle_ops(A). " +
			"∀h:(prod(A, num → complex) → B). " +
			"∀a:set(relative_triple(A)). " +
			"    kc_tubular_pushforward(T, S, P, h, a) = " +
			"    kc_open_extension(S, " +
			"        image(h, projection_total_space(T, P)), " +
			"        kc_pullback(subtopology(S, image(h, projection_total_space(T, P))), " +
			"            inverse_on(projection_total_space(T, P), h), " +
			"            kc_thom_map(T, P, a)))",
	},
})}
