package radon_representation

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TestLinearDef = testLinearDefThm{family.Define(registry.DefEntry{
	Name:  "TestLinearDef",
	Key:   "prop_478868ac221508c1",
	Deps:  []registry.EntryLike{},
	Const: "test_linear",
	Type:  "set(A → real) → ((A → real) → real) → bool",
	Equations: []string{
		"∀V:set(A → real). ∀L:((A → real) → real). " +
			"    test_linear(V, L) ⇔ " +
			"    ∀f g:(A → real). ∀a:real. f ∈ V ∧ g ∈ V ⇒ L(λx:A. a * f(x) + g(x)) = a * L(f) + L(g)",
	},
})}

var RadonTestsDef = radonTestsDefThm{family.Define(registry.DefEntry{
	Name:  "RadonTestsDef",
	Key:   "prop_35451a28aff9385",
	Deps:  []registry.EntryLike{},
	Const: "radon_tests",
	Type:  "set(set(A)) → set(A → real)",
	Equations: []string{
		"∀T:set(set(A)). " +
			"    radon_tests(T) = " +
			"    {f:A → real | " +
			"        continuous_map(T, real_topology, f) ∧ " +
			"        (∃K:set(A). compact_in(T, K) ∧ (∀x:A. x ∉ K ⇒ f(x) = &0))}",
	},
})}

var RadonOuterDef = radonOuterDefThm{family.Define(registry.DefEntry{
	Name: "RadonOuterDef",
	Key:  "prop_f0564c83ff2d2633",
	Deps: []registry.EntryLike{
		RadonTestsDef,
	},
	Const: "radon_outer",
	Type:  "set(set(A)) → ((A → real) → real) → set(A) → extended_nonneg_real",
	Equations: []string{
		"∀T:set(set(A)). ∀L:((A → real) → real). ∀B:set(A). " +
			"    radon_outer(T, L, B) = " +
			"    extended_inf( " +
			"        {extended_sup({extended_of_real(L(f)):extended_nonneg_real | f:A → real | f ∈ radon_tests(T) ∧ closure(T, {x:A | f(x) ≠ &0}) ⊆ U ∧ (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1)}):extended_nonneg_real | " +
			"            U:set(A) | " +
			"            U ∈ T ∧ B ⊆ U})",
	},
})}

var PositiveRadonDef = positiveRadonDefThm{family.Define(registry.DefEntry{
	Name:  "PositiveRadonDef",
	Key:   "prop_8900aa1573002e3a",
	Deps:  []registry.EntryLike{},
	Const: "positive_radon",
	Type:  "set(set(A)) → (set(A) → extended_nonneg_real) → bool",
	Equations: []string{
		"∀T:set(set(A)). ∀m:(set(A) → extended_nonneg_real). " +
			"    positive_radon(T, m) ⇔ " +
			"    measure_on(⋃T, borel_sets(T), m) ∧ " +
			"    (∀K:set(A). compact_in(T, K) ⇒ m(K) ≠ extended_infinity) ∧ " +
			"    (∀B:set(A). " +
			"        B ∈ borel_sets(T) ⇒ " +
			"        m(B) = extended_inf({m(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ B ⊆ U}) ∧ " +
			"        m(B) = extended_sup({m(K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B}))",
	},
})}
