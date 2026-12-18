package local_field_extension

import (
	"github.com/euc-ai/xugo/library/registry"
)

var AdicLiftDef = adicLiftDefThm{family.Define(registry.DefEntry{
	Name:  "AdicLiftDef",
	Key:   "prop_cef62afb7defbc22",
	Const: "adic_lift",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"(complex → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_lift(F, E, P, W) = " +
			"    εu:(complex → complex). " +
			"        ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), u) ∧ " +
			"        (∀x:complex. x ∈ F.carrier ⇒ u(adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"            adic_order(E, W, u(x)) = int_of_num(nf_rel_e(F, E, P, W)) * adic_order(F, P, x))",
	},
})}

var AdicTraceDef = adicTraceDefThm{family.Define(registry.DefEntry{
	Name:  "AdicTraceDef",
	Key:   "prop_232c93337339226b",
	Deps:  []registry.EntryLike{AdicLiftDef},
	Const: "adic_trace",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"complex → " +
		"complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). ∀x:complex. " +
			"    adic_trace(F, E, P, W, x) = " +
			"    relative_trace(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W), x)",
	},
})}

var AdicNormDef = adicNormDefThm{family.Define(registry.DefEntry{
	Name:  "AdicNormDef",
	Key:   "prop_4536cf453b4beba7",
	Deps:  []registry.EntryLike{AdicLiftDef},
	Const: "adic_norm",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"complex → " +
		"complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). ∀x:complex. " +
			"    adic_norm(F, E, P, W, x) = " +
			"    relative_norm(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W), x)",
	},
})}

var AdicBaseDef = adicBaseDefThm{family.Define(registry.DefEntry{
	Name:  "AdicBaseDef",
	Key:   "prop_564ef6dd7cf7345b",
	Deps:  []registry.EntryLike{AdicLiftDef},
	Const: "adic_base",
	Type:  "field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_base(F, E, P, W) = image(adic_lift(F, E, P, W), adic_field(F, P).carrier)",
	},
})}

var AdicGroupDef = adicGroupDefThm{family.Define(registry.DefEntry{
	Name:  "AdicGroupDef",
	Key:   "prop_11e228ef9b12e9f0",
	Deps:  []registry.EntryLike{AdicBaseDef},
	Const: "adic_group",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"group_ops(permutation(complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). ∀P:set(complex). ∀W:set(complex). " +
			"    adic_group(F, E, P, W) = " +
			"    galois_group(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier)",
	},
})}

// AdicResidueBasisDef — u₀, …, u_{f−1} lift a basis of the residue field at W
// over the residue field at P: they lie in 𝒪_W, every element of 𝒪_W is a
// combination Σ λ(dᵢ)·uᵢ with coefficients in 𝒪_P modulo 𝔪_W, and such a
// combination lies in 𝔪_W only when every coefficient lies in 𝔪_P.
var AdicResidueBasisDef = adicResidueBasisDefThm{family.Define(registry.DefEntry{
	Name:  "AdicResidueBasisDef",
	Key:   "prop_af607c44cb8f1fc7",
	Deps:  []registry.EntryLike{AdicLiftDef},
	Const: "adic_residue_basis",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"(num → complex) → " +
		"bool",
	Equations: []string{
		"∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). " +
			"    adic_residue_basis(F, E, P, W, u) ⇔ " +
			"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)) ∧ " +
			"    (∀z:complex. " +
			"        z ∈ adic_ideal(E, W, 0) ⇒ " +
			"        ∃d:(num → complex). " +
			"            (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
			"            adic_field(E, W).sub(z, " +
			"                module_sum(adic_field(E, W).add, " +
			"                    adic_field(E, W).zero, " +
			"                    {i:num | i < nf_rel_f(F, E, P, W)}, " +
			"                    λi:num. " +
			"                        adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), " +
			"                            adic_map(E, W, u(i))))) ∈ " +
			"            adic_ideal(E, W, 1)) ∧ " +
			"    (∀d:(num → complex). " +
			"        (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
			"        module_sum(adic_field(E, W).add, " +
			"            adic_field(E, W).zero, " +
			"            {i:num | i < nf_rel_f(F, E, P, W)}, " +
			"            λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))) ∈ " +
			"        adic_ideal(E, W, 1) ⇒ " +
			"        ∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 1))",
	},
})}

// AdicDigitSeriesDef — the element of the completion at W with digits c: the
// sum over j < e of πʲ times the combination Σ_{i<f} λ(c(i, j))·uᵢ.
var AdicDigitSeriesDef = adicDigitSeriesDefThm{family.Define(registry.DefEntry{
	Name:  "AdicDigitSeriesDef",
	Key:   "prop_dc7db1bfb3a48b4e",
	Deps:  []registry.EntryLike{AdicLiftDef},
	Const: "adic_digit_series",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(complex) → " +
		"set(complex) → " +
		"(num → complex) → " +
		"complex → " +
		"(num → num → complex) → " +
		"complex",
	Equations: []string{
		"∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c:(num → num → complex). " +
			"    adic_digit_series(F, E, P, W, u, π, c) = " +
			"    module_sum(adic_field(E, W).add, " +
			"        adic_field(E, W).zero, " +
			"        {j:num | j < nf_rel_e(F, E, P, W)}, " +
			"        λj:num. " +
			"            adic_field(E, W).mul(module_sum(adic_field(E, W).add, " +
			"                    adic_field(E, W).zero, " +
			"                    {i:num | i < nf_rel_f(F, E, P, W)}, " +
			"                    λi:num. " +
			"                        adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), " +
			"                            adic_map(E, W, u(i)))), " +
			"                monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)))",
	},
})}
