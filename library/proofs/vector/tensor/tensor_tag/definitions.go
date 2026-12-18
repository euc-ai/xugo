package tensor_tag

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TagCoeffDef = tagCoeffDefThm{family.Define(registry.DefEntry{
	Name:  "TagCoeffDef",
	Key:   "prop_c3e9d8ef5e0ac270",
	Deps:  []registry.EntryLike{},
	Const: "tag_coeff",
	Type:  "complex → num → complex",
	Equations: []string{
		"∀u:complex. ∀j:num. " +
			"    tag_coeff(u, j) = " +
			"    monoid_pow(complex_mul, complex_of_real(&1), u, j) / complex_of_real(&factorial(j))",
	},
})}

var TagSlopeDef = tagSlopeDefThm{family.Define(registry.DefEntry{
	Name:  "TagSlopeDef",
	Key:   "prop_82b1df0ecd90eea8",
	Deps:  []registry.EntryLike{},
	Const: "tag_slope",
	Type:  "field_ops(complex) → set(complex) → num → num → ((num → num) → complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀s:num. ∀Z:((num → num) → complex). " +
			"    tag_slope(K, v, p, s, Z) ⇔ " +
			"    ∀a:(num → num). " +
			"        Z(a) ≠ complex_of_real(&0) ⇒ " +
			"        Z(a) ∈ K.carrier ∧ &a(s) * (&p - &1) * log(&p) / &p ^ 2 ≤ -nf_log_abs(K, v, Z(a))",
	},
})}

var TagPlaceDef = tagPlaceDefThm{family.Define(registry.DefEntry{
	Name:  "TagPlaceDef",
	Key:   "prop_68808dc81a0a23de",
	Deps:  []registry.EntryLike{},
	Const: "tag_place",
	Type:  "field_ops(complex) → set(complex) → num → complex → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀u:complex. " +
			"    tag_place(K, v, p, u) ⇔ " +
			"    nf_host(K) ∧ " +
			"    nat_prime(p) ∧ " +
			"    v ∈ nf_above(K, p) ∧ " +
			"    u ∈ K.carrier ∧ " +
			"    monoid_pow(complex_mul, complex_of_real(&1), u, p - 1) = -complex_of_real(&p)",
	},
})}

var TagPhaseDef = tagPhaseDefThm{family.Define(registry.DefEntry{
	Name: "TagPhaseDef",
	Key:  "prop_eb4dec16e503dbd7",
	Deps: []registry.EntryLike{
		TagCoeffDef,
	},
	Const: "tag_phase",
	Type:  "set(num) → complex → ((num → num) → complex) → (num → num) → complex",
	Equations: []string{
		"∀I:set(num). ∀u:complex. ∀X:((num → num) → complex). ∀a:(num → num). " +
			"    tag_phase(I, u, X, a) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {j:num | j ≤ iterated_op((λi k:num. i + k), I, a)}, " +
			"        λj:num. " +
			"            tag_coeff(u, j) * " +
			"            monoid_pow(formal_series_ring(complex_ring, I).mul, " +
			"                formal_series_ring(complex_ring, I).one, " +
			"                X, " +
			"                j, " +
			"                a))",
	},
})}
