package separable_trace_norm

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SeparableEmbeddingsDef = separableEmbeddingsDefThm{family.Define(registry.DefEntry{
	Name:  "SeparableEmbeddingsDef",
	Key:   "prop_5db78ec403b9ee04",
	Deps:  []registry.EntryLike{},
	Const: "separable_embeddings",
	Type:  "field_ops(A) → field_ops(B) → set(A) → (A → B) → set(A → B)",
	Equations: []string{
		"∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). " +
			"    separable_embeddings(L, O, T, u) = " +
			"    {f:A → B | " +
			"        ring_homomorphism(field_ring(L), field_ring(O), f) ∧ " +
			"        (∀x:A. x ∈ T ⇒ f(x) = u(x)) ∧ " +
			"        (∀x:A. x ∉ L.carrier ⇒ f(x) = O.zero)}",
	},
})}

var TraceBaseMapDef = traceBaseMapDefThm{family.Define(registry.DefEntry{
	Name:  "TraceBaseMapDef",
	Key:   "prop_56d5c10e6cd27593",
	Deps:  []registry.EntryLike{},
	Const: "trace_base_map",
	Type:  "field_ops(A) → field_ops(B) → (A → B) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀E:field_ops(B). ∀u:(A → B). " +
			"    trace_base_map(F, E, u) ⇔ " +
			"    field_on(F) ∧ " +
			"    field_on(E) ∧ " +
			"    ring_homomorphism(field_ring(F), field_ring(E), u) ∧ " +
			"    finite_extension(E, image(u, F.carrier), E.carrier)",
	},
})}

var RelativeTraceDef = relativeTraceDefThm{family.Define(registry.DefEntry{
	Name:  "RelativeTraceDef",
	Key:   "prop_11dcd9f7b60f0a95",
	Deps:  []registry.EntryLike{},
	Const: "relative_trace",
	Type:  "field_ops(A) → field_ops(B) → (A → B) → B → A",
	Equations: []string{
		"∀F:field_ops(A). ∀E:field_ops(B). ∀u:(A → B). ∀x:B. " +
			"    relative_trace(F, E, u, x) = inverse_on(F.carrier, u, field_trace(E, image(u, F.carrier), x))",
	},
})}

var RelativeNormDef = relativeNormDefThm{family.Define(registry.DefEntry{
	Name:  "RelativeNormDef",
	Key:   "prop_5c17de033f292cf6",
	Deps:  []registry.EntryLike{},
	Const: "relative_norm",
	Type:  "field_ops(A) → field_ops(B) → (A → B) → B → A",
	Equations: []string{
		"∀F:field_ops(A). ∀E:field_ops(B). ∀u:(A → B). ∀x:B. " +
			"    relative_norm(F, E, u, x) = " +
			"    inverse_on(F.carrier, u, field_norm(field_ring(E), image(u, F.carrier), x))",
	},
})}
